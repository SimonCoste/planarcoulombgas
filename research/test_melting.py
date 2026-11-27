"""Commensurate-torus tests for melting.tex. Run with Python, NumPy, SciPy and a C++17 compiler."""
import argparse
import ctypes
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from scipy.optimize import minimize
from scipy.spatial import Delaunay

height = np.sqrt(3) / 2
spacing = 1 / np.sqrt(height)
basis = spacing * np.array([[1., 0.], [.5, height]])
steps = np.array([basis[0], basis[1], basis[1]-basis[0],
                  -basis[0], -basis[1], basis[0]-basis[1]])
temporary = tempfile.TemporaryDirectory()
library = Path(temporary.name) / 'green.so'
subprocess.run(['c++', '-std=c++17', '-O3', '-shared', '-fPIC',
                str(Path(__file__).with_name('melting_kernel.cpp')), '-o', str(library)], check=True)
kernel = ctypes.CDLL(str(library))
array = np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
kernel.total.argtypes = [ctypes.c_int, array, ctypes.c_double, array]
kernel.total.restype = ctypes.c_double
kernel.curvature.argtypes = [ctypes.c_int, array, ctypes.c_double, array]
kernel.curvature.restype = None


def lattice(n):
    return (np.indices((n, n)).reshape(2, -1).T - n//2) @ basis


def total(x, n):
    x = np.ascontiguousarray(x)
    grad = np.empty_like(x)
    return kernel.total(len(x), x, n*spacing, grad), grad


def phonon(n):
    x = np.indices((n, n)).reshape(2, -1).T @ basis
    h = np.zeros((n*n, 3))
    kernel.curvature(len(x)-1, x[1:], n*spacing, h[1:])
    fourier = np.fft.fft2(h.reshape(n, n, 3), axes=(0, 1)).real
    xx, xy, yy = (fourier[0, 0] - fourier).T
    transverse = (xx+yy-np.hypot(xx-yy, 2*xy))/2
    k = 2*np.pi*np.indices((n, n))/n
    symbol = 4*(np.sin(k[0]/2)**2 + np.sin(k[1]/2)**2 + np.sin((k[0]-k[1])/2)**2)
    ratio = np.divide(transverse, symbol, out=np.full_like(symbol, np.inf), where=symbol>0)
    shear = transverse[1, 0] / (2*np.pi*spacing/n)**2
    print('phonon', n, 'min ratio', ratio.min(), 'index', np.unravel_index(ratio.argmin(),ratio.shape),
          'first-mode shear', shear, 'trace error', np.max(abs((xx+yy)[symbol>0]-2*np.pi)), flush=True)


def prepare(n, r):
    x = lattice(n)
    center = np.array([.23, .42*height])*spacing
    cores = center + np.array([[-r/2, 0], [r/2, 0]])*spacing
    # Periodic edge-dislocation dipole: the cut and neighborhoods of the
    # cores are untouched by a smooth taper to zero near the cell boundary.
    z = x[:, 0] + 1j*x[:, 1]
    c = cores[:, 0] + 1j*cores[:, 1]
    frac = (x-center) @ np.linalg.inv(n*basis)
    taper = np.clip((.5-np.max(abs(frac),axis=1))/.15,0,1)
    slip = np.angle((z-c[0])/(z-c[1]))/(2*np.pi)
    trial = x.copy()
    trial[:,0] += spacing*slip*taper**2*(3-2*taper)
    dist = np.linalg.norm(x[:,None]-cores,axis=2).min(axis=1)/spacing
    return x, trial, cores, dist


def topology(x, cores, n, audit=False):
    # Periodic Delaunay stars. The triangles with centroids in each marked
    # disk form a patch; interior oriented edges cancel in its Burgers sum.
    shifts = np.indices((3,3)).reshape(2,-1).T-1
    tiled = (x[None]+(shifts @ (n*basis))[:,None]).reshape(-1,2)
    triangles = tiled[Delaunay(tiled).simplices]
    centers = triangles.mean(axis=1)
    edge = np.roll(triangles,-1,axis=1)-triangles
    orientation = np.sign(edge[:,0,0]*edge[:,1,1]-edge[:,0,1]*edge[:,1,0])
    labels = np.argmax(edge @ steps.T, axis=2)
    # All reference steps have the same length.
    charges = np.sum(steps[labels], axis=1)*orientation[:,None]
    distances = np.linalg.norm(centers[:,None]-cores,axis=2)
    sums = [np.rint(charges[distances[:,j]<1.38*spacing].sum(axis=0)
                    @ np.linalg.inv(basis)).astype(int).tolist() for j in range(2)]
    if audit:
        r = np.linalg.norm(cores[1]-cores[0])
        nearest = distances.min(axis=1)
        annuli = (nearest >= 1.38*spacing) & (nearest < r/2)
        extra = np.sum(annuli & (np.linalg.norm(charges,axis=1) > .5*spacing))
        return sums, int(extra)
    return sums


def relax(seed, fixed, n):
    def objective(flat):
        x = seed.copy()
        x[~fixed] = flat.reshape(-1,2)
        val, grad = total(x,n)
        return val, grad[~fixed].ravel()
    res = minimize(objective, seed[~fixed].ravel(), method='L-BFGS-B', jac=True,
                   options={'gtol':2e-7,'ftol':1e-15,'maxiter':500,'maxcor':18,'maxls':60})
    if not res.success:
        raise RuntimeError(res.message)
    x = seed.copy()
    x[~fixed] = res.x.reshape(-1,2)
    return x, np.max(abs(res.jac))


def defect(n,r):
    x, trial, cores, d = prepare(n,r)
    e0, _ = total(x,n)
    pin = d<1.25
    for name, mask in [('local',pin|(d>2.75)), ('mobile',pin)]:
        state, err = relax(trial,mask,n)
        print('defect',n,r,name,'excess',total(state,n)[0]-e0,'max force',err,
              'burgers',topology(state,cores,n),'pins',pin.sum(),flush=True)


def thermal(n, r, beta, sweeps, bins, run_seed, endpoints=False, nodes=9, mobile_only=False):
    """Bidirectional thermodynamic integration of the work done by marked pins."""
    integers = np.ctypeslib.ndpointer(dtype=np.int32, flags='C_CONTIGUOUS')
    kernel.setup.argtypes = [ctypes.c_int]
    kernel.setup(bins)
    kernel.sample.argtypes = [ctypes.c_int,array,integers,ctypes.c_int,ctypes.c_double,
                              ctypes.c_double,ctypes.c_int,ctypes.c_uint,ctypes.c_double]
    kernel.work.argtypes = [ctypes.c_int,array,array,integers,ctypes.c_int,ctypes.c_double]
    kernel.work.restype = ctypes.c_double
    lattice_x, trial, cores, d = prepare(n,r)
    shift = np.ascontiguousarray(trial-lattice_x)
    pin = np.flatnonzero(d<1.25).astype(np.int32)
    rng = np.random.default_rng(run_seed)
    for mode in (['mobile'] if mobile_only else ['mobile','fixed exterior']):
        fixed = d<1.25
        if mode=='fixed exterior':
            fixed |= d>2.75
        free = np.flatnonzero(~fixed).astype(np.int32)
        end = lattice_x.copy()
        end[pin] = trial[pin]
        end[~fixed] = trial[~fixed]
        ground, force = relax(end,fixed,n)
        if endpoints:
            if mode != 'mobile':
                continue
            for s in [0,1]:
                for replica in range(2):
                    x = (ground if s else lattice_x).copy()
                    obs=[]
                    for batch in range(2*sweeps//20):
                        kernel.sample(n*n,x,free,len(free),n*spacing,beta,20,
                                      int(rng.integers(2**32)),.19*spacing*np.sqrt(140/beta))
                        if batch>=sweeps//20:
                            obs.append(topology(x,cores,n,audit=True))
                    print(json.dumps(dict(n=n,r=r,s=s,replica=replica,observations=obs,
                                     sweeps=sweeps,bins=bins,beta=beta,seed=run_seed)),flush=True)
            continue
        for reverse in [False,True]:
            x = ground.copy() if reverse else lattice_x.copy()
            means=[]; accept=0; attempts=0; sectors={}
            path=np.linspace(0,1,nodes)
            for s in (path[::-1] if reverse else path):
                x[pin]=lattice_x[pin]+s*shift[pin]
                batches=[]
                counts=[]
                for batch in range(2*sweeps//10):
                    accept+=kernel.sample(n*n,x,free,len(free),n*spacing,beta,10,
                                          int(rng.integers(2**32)),.19*spacing*np.sqrt(140/beta))
                    attempts+=10*len(free)
                    if batch<sweeps//10:
                        continue
                    batches.append(kernel.work(n*n,x,shift,pin,len(pin),n*spacing))
                    if s in (0.,1.) and batch%3==0:
                        counts.append(topology(x,cores,n))
                means.append(np.mean(batches))
                if counts:
                    sectors[str(int(s))]=counts
            if reverse:
                means.reverse()
            from scipy.integrate import simpson
            result=dict(n=n,r=r,beta=beta,mode=mode,reverse=reverse,work=means,
                        F=simpson(means,x=path),coarse=simpson(means[::2],x=path[::2]),
                        acceptance=accept/attempts,endpoint_charges=sectors,sweeps=sweeps,
                        bins=bins,seed=run_seed,nodes=nodes)
            print(json.dumps(result),flush=True)


def block_moments(x, n):
    from scipy.spatial import cKDTree
    frac = (x @ np.linalg.inv(n*basis)) % 1
    x = frac @ (n*basis)
    offsets = (np.indices((3,3)).reshape(2,-1).T-1) @ (n*basis)
    tiled = (x[None]+offsets[:,None]).reshape(-1,2)
    tree = cKDTree(tiled)
    neighbor_lists = tree.query_ball_point(x,1.24*spacing)
    owner = np.repeat(np.arange(len(x)),list(map(len,neighbor_lists)))
    vec = tiled[np.concatenate(neighbor_lists)]-x[owner]
    w = np.maximum(0,1-abs(np.linalg.norm(vec,axis=1)/spacing-1)/.24)
    phase = 6*np.arctan2(vec[:,1],vec[:,0])
    den = np.bincount(owner,weights=w,minlength=len(x))
    num = (np.bincount(owner,weights=w*np.cos(phase),minlength=len(x))+
           1j*np.bincount(owner,weights=w*np.sin(phase),minlength=len(x)))
    grid = np.indices((2*n,2*n)).reshape(2,-1).T @ (basis/2)
    near = tree.query_ball_point(grid,1.45*spacing)
    owner = np.repeat(np.arange(len(grid)),list(map(len,near)))
    ids = np.concatenate(near).astype(int)
    distance = np.linalg.norm(tiled[ids]-grid[owner],axis=1)/spacing
    v = np.clip((1.45-distance)/.45,0,1)
    ids %= n*n
    def average(weights):
        return np.bincount(owner,weights=v*weights[ids],minlength=len(grid))
    field=(average(num.real)+1j*average(num.imag))/np.maximum(1,average(den))
    values=[]
    for parts in (4,2,1):
        width=2*n//parts
        blocks=field.reshape(parts,width,parts,width).mean(axis=(1,3))
        values.append(float(np.mean(abs(blocks)**2)))
    return values


def blocks(n, beta, sweeps, bins, seed):
    kernel.setup.argtypes=[ctypes.c_int]
    kernel.setup(bins)
    integers=np.ctypeslib.ndpointer(dtype=np.int32,flags='C_CONTIGUOUS')
    kernel.sample.argtypes=[ctypes.c_int,array,integers,ctypes.c_int,ctypes.c_double,
                            ctypes.c_double,ctypes.c_int,ctypes.c_uint,ctypes.c_double]
    rng=np.random.default_rng(seed)
    ids=np.arange(n*n,dtype=np.int32)
    for start in ('lattice','uniform'):
        x = lattice(n) if start=='lattice' else rng.random((n*n,2)) @ (n*basis)
        before=block_moments(x,n)
        obs=[]
        for batch in range(2*sweeps//20):
            kernel.sample(n*n,x,ids,len(ids),n*spacing,beta,20,int(rng.integers(2**32)),
                          .19*spacing*np.sqrt(140/beta))
            if batch>=sweeps//20:
                obs.append(block_moments(x,n))
        print(json.dumps(dict(n=n,beta=beta,start=start,initial=before,observations=obs,
                              sweeps=sweeps,bins=bins,seed=seed)),flush=True)


def check_lookup(n,bins,seed):
    kernel.setup.argtypes=[ctypes.c_int]
    kernel.setup(bins)
    kernel.lookup_error.argtypes=[ctypes.c_int,array,ctypes.c_double]
    kernel.lookup_error.restype=ctypes.c_double
    xy=(np.random.default_rng(seed).random((100000,2))-.5) @ (n*basis)
    print('max sampled pair-potential error',
          kernel.lookup_error(len(xy),xy,n*spacing),flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('test', choices=['phonon','defect','thermal','endpoints','blocks','lookup'])
    parser.add_argument('n', type=int)
    parser.add_argument('r',type=int,nargs='?')
    parser.add_argument('--beta',type=float,default=140.)
    parser.add_argument('--sweeps',type=int,default=240)
    parser.add_argument('--bins',type=int,default=960)
    parser.add_argument('--seed',type=int,default=4403)
    parser.add_argument('--nodes',type=int,default=9)
    parser.add_argument('--mobile-only',action='store_true')
    args=parser.parse_args()
    if args.n < 2 or args.beta <= 0 or args.bins < 16:
        parser.error('Require n >= 2, beta > 0 and at least 16 lookup bins.')
    if args.test in ('defect','thermal','endpoints') and (args.r is None or not 2 < args.r <= args.n/2):
        parser.error('Choose a separation 2 < r <= n/2 for the two marked cores.')
    if args.test=='blocks' and args.n%2:
        parser.error('Four child blocks require an even n.')
    if args.sweeps < 20 or args.sweeps%20 or args.nodes<5 or args.nodes%4!=1:
        parser.error('Use sweeps divisible by 20 and 4j+1 quadrature nodes.')
    if args.test=='lookup':
        check_lookup(args.n,args.bins,args.seed)
    elif args.test=='phonon':
        phonon(args.n)
    elif args.test=='blocks':
        blocks(args.n,args.beta,args.sweeps,args.bins,args.seed)
    elif args.test in ('thermal','endpoints'):
        thermal(args.n,args.r,args.beta,args.sweeps,args.bins,args.seed,args.test=='endpoints',args.nodes,args.mobile_only)
    else:
        defect(args.n,args.r)
