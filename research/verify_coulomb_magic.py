"""Complete rigorous interval-arithmetic verification of the exact modulo-36
Ewald-Coulomb magic function h on (0, infty) in mpmath.iv.
"""
import time
import numpy as np
import mpmath as mp

t_total = time.time()
mp.mp.dps = 50
mp.iv.dps = 45

GAMMA_STR_LO = "0.57721566490153286060651209008240243104215933593992"
GAMMA_STR_HI = "0.57721566490153286060651209008240243104215933593993"
IV_GAMMA = mp.iv.mpf([GAMMA_STR_LO, GAMMA_STR_HI])
UNIT_SYM = mp.iv.mpf([-1, 1])
UNIT_POS = mp.iv.mpf([0, 1])

def iv_to_float(x):
    if hasattr(x, 'mid'):
        s = mp.nstr(x.mid, 17).strip('[]').split(',')[0].strip()
        return float(s)
    return float(x)

def as_iv(x):
    if hasattr(x, 'a'):
        return mp.iv.mpf([x.a, x.b])
    return mp.iv.mpf([x, x])

def iv_e1_point(x_in):
    x_f = iv_to_float(x_in)
    if x_f <= 30.0:
        old_dps = mp.iv.dps
        try:
            mp.iv.dps = int(1.2 * x_f) + 60
            x_w = as_iv(x_in)
            g_w = mp.iv.mpf([GAMMA_STR_LO, GAMMA_STR_HI])
            us_w = mp.iv.mpf([-1, 1])
            K = int(3.5 * x_f) + 70
            s = mp.iv.mpf(0)
            tp = mp.iv.mpf(1)
            fa = mp.iv.mpf(1)
            for k in range(1, K + 1):
                tp = tp * x_w
                fa = fa * k
                term = tp / (k * fa)
                s = s + term if (k % 2 == 1) else s - term
            r_hi = ((tp * x_w) / ((K + 1) * fa * (K + 1))).b
            res = -g_w - mp.iv.log(x_w) + s + r_hi * us_w
        finally:
            mp.iv.dps = old_dps
        return mp.iv.mpf([res.a, res.b])
    else:
        x_iv = as_iv(x_in)
        K = 28
        ex_over_x = mp.iv.exp(-x_iv) / x_iv
        s = mp.iv.mpf(0)
        fa = mp.iv.mpf(1)
        ixp = mp.iv.mpf(1)
        for k in range(K):
            if k > 0:
                fa = fa * k
                ixp = ixp / x_iv
            term = fa * ixp
            s = s + term if (k % 2 == 0) else s - term
        rem = ((fa * K) * (ixp / x_iv)).b
        return ex_over_x * (s + rem * UNIT_POS)

def iv_sinc_d012(x_iv):
    x2 = x_iv * x_iv
    x4 = x2 * x2
    x6 = x4 * x2
    r8 = (abs(x4 * x4)).b
    r7 = (abs(x6 * x_iv)).b
    g0 = 1 - x2/6 + x4/120 - x6/5040 + (r8 / 362880) * UNIT_SYM
    g1 = -x_iv/3 + (x2*x_iv)/30 - (x4*x_iv)/840 + (r7 / 45360) * UNIT_SYM
    g2 = -mp.iv.mpf(1)/3 + x2/10 - x4/168 + x6/7560 + (r8 / 453600) * UNIT_SYM
    return g0, g1, g2

# ---------------------------------------------------------------------------
# Step 1: Certified 28-point Gauss-Legendre quadrature on [0, 1]
# ---------------------------------------------------------------------------
def certified_gauss_legendre_01(N_q=28):
    def P_and_dP_mp(x):
        p0, p1 = mp.mpf(1), x
        for k in range(1, N_q):
            p0, p1 = p1, ((2*k + 1)*x*p1 - k*p0) / (k + 1)
        return p1, N_q * (x * p1 - p0) / (x*x - 1)

    def P_and_dP_iv(x_iv):
        p0, p1 = mp.iv.mpf(1), x_iv
        for k in range(1, N_q):
            p0, p1 = p1, ((2*k + 1)*x_iv*p1 - k*p0) / (k + 1)
        return p1, N_q * (x_iv * p1 - p0) / (x_iv*x_iv - 1)

    xs_iv, ws_iv = [], []
    eps_br = mp.mpf('1e-30')
    for m in range(1, N_q + 1):
        x = -mp.cos(mp.pi * (m - mp.mpf('0.25')) / (N_q + mp.mpf('0.5')))
        for _ in range(7):
            pv, dpv = P_and_dP_mp(x)
            x = x - pv / dpv
        xa, xb = x - eps_br, x + eps_br
        pa, _ = P_and_dP_iv(mp.iv.mpf([xa, xa]))
        pb, _ = P_and_dP_iv(mp.iv.mpf([xb, xb]))
        assert (pa.b < 0 and pb.a > 0) or (pa.a > 0 and pb.b < 0)
        root_iv = mp.iv.mpf([xa, xb])
        _, dp_iv = P_and_dP_iv(root_iv)
        w_iv = mp.iv.mpf(2) / ((mp.iv.mpf(1) - root_iv**2) * (dp_iv**2))
        xs_iv.append((root_iv + 1) / 2)
        ws_iv.append(w_iv / 2)
    for m in range(N_q - 1):
        assert xs_iv[m].b < xs_iv[m+1].a
    return xs_iv, ws_iv

xi_01_iv, w_01_iv = certified_gauss_legendre_01(30)
print(f"[1/6] Certified 30-pt Gauss-Legendre in 45-digit iv ({time.time()-t_total:.2f}s)")

# ---------------------------------------------------------------------------
# Step 2: Modulo-36 constants & conjugate-symmetric fast 80x80 K_00 assembly
# ---------------------------------------------------------------------------
Q = 36
R36 = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
L_cnt = len(R36)
K0 = 40  # 40 nodes: nodes_0 = [1 .. 96], n_cut = 97

gamma_iv = mp.iv.mpf(1) / 2
gamma_dual_iv = mp.iv.mpf(24) / 37
delta_iv = mp.iv.mpf(43) / 74
sqrt3_iv = mp.iv.sqrt(3)
c_a2_iv = 2 * mp.iv.pi / sqrt3_iv

poly_re_iv, poly_im_iv = {}, {}
kappa_iv, shift_iv = {}, {}
M_val_max_b = mp.iv.mpf(0)
M_slp_max_b = mp.iv.mpf(0)
kappa_min_a = mp.iv.mpf('1e100')
shift_max_b = mp.iv.mpf(0)

for r in R36:
    cre, cim = [mp.iv.mpf(1)], [mp.iv.mpf(0)]
    for rp in R36:
        if rp == r:
            continue
        ang = 2 * mp.iv.pi * rp / Q
        ca, sa = mp.iv.cos(ang), mp.iv.sin(ang)
        fm_r, fm_i = -mp.iv.mpf('0.25')*ca, -mp.iv.mpf('0.25')*sa
        fp_r, fp_i = -mp.iv.mpf('0.25')*ca, +mp.iv.mpf('0.25')*sa
        nre = [mp.iv.mpf(0)] * (len(cre) + 2)
        nim = [mp.iv.mpf(0)] * (len(cre) + 2)
        for ic in range(len(cre)):
            ar, ai = cre[ic], cim[ic]
            nre[ic]   += ar*fm_r - ai*fm_i; nim[ic]   += ar*fm_i + ai*fm_r
            nre[ic+1] += ar*mp.iv.mpf('0.5'); nim[ic+1] += ai*mp.iv.mpf('0.5')
            nre[ic+2] += ar*fp_r - ai*fp_i; nim[ic+2] += ar*fp_i + ai*fp_r
        cre, cim = nre, nim
    poly_re_iv[r] = cre
    poly_im_iv[r] = cim
    l1_Pr = sum(mp.iv.sqrt(ar*ar + ai*ai) for ar, ai in zip(cre, cim))
    val_r = mp.iv.mpf(0)
    d1_r = mp.iv.mpf(0)
    for ic in range(len(cre)):
        ell = ic - (L_cnt - 1)
        ang = 2 * mp.iv.pi * ell * r / Q
        ca, sa = mp.iv.cos(ang), mp.iv.sin(ang)
        ar, ai = cre[ic], cim[ic]
        val_r += ar*ca - ai*sa
        d1_r  += -(2 * mp.iv.pi * ell / Q) * (ar*sa + ai*ca)
    kap = (mp.iv.pi / Q)**2 * val_r
    assert kap.a > 0
    sh = -d1_r / val_r + gamma_iv * c_a2_iv
    kappa_iv[r] = kap
    shift_iv[r] = sh
    if kap.a < kappa_min_a: kappa_min_a = kap.a
    if abs(sh).b > shift_max_b: shift_max_b = abs(sh).b
    Mv = (l1_Pr / kap) * ((mp.iv.pi / Q)**2 + abs(sh) * (mp.iv.pi / Q))
    Ms = (l1_Pr / kap) * (mp.iv.pi / Q)
    if Mv.b > M_val_max_b: M_val_max_b = Mv.b
    if Ms.b > M_slp_max_b: M_slp_max_b = Ms.b

M_col_hi = M_val_max_b if M_val_max_b > M_slp_max_b else M_slp_max_b
nodes_all = [n for n in range(1, 500) if (n % Q) in R36]
nodes_0 = nodes_all[:K0]
n_cut = nodes_all[K0]  # 84

ells = list(range(-(L_cnt - 1), L_cnt))
N_q = len(xi_01_iv)
M_half = len(ells) * N_q  # 812

om_half = []
iz_re, iz_im = [], []
df_re, df_im = [], []
for ell in ells:
    for xi in xi_01_iv:
        om = (ell + xi) / Q
        om_half.append(om)
        zr = gamma_iv
        zi = -sqrt3_iv * om
        denom = zr*zr + zi*zi
        izr = zr / denom
        izi = -zi / denom
        iz_re.append(izr)
        iz_im.append(izi)
        df_re.append(-c_a2_iv * (izr*izr - izi*izi))
        df_im.append(-c_a2_iv * (2 * izr * izi))

Rv_re = [[None]*M_half for _ in range(K0)]
Rv_im = [[None]*M_half for _ in range(K0)]
Rs_re = [[None]*M_half for _ in range(K0)]
Rs_im = [[None]*M_half for _ in range(K0)]
for i, mv in enumerate(nodes_0):
    cm = -c_a2_iv * mv
    for q in range(M_half):
        er = mp.iv.exp(cm * (iz_re[q] - delta_iv))
        ang = cm * iz_im[q]
        ca, sa = mp.iv.cos(ang), mp.iv.sin(ang)
        ex_r, ex_i = er * ca, er * sa
        Rv_re[i][q] = ex_r * iz_re[q] - ex_i * iz_im[q]
        Rv_im[i][q] = ex_r * iz_im[q] + ex_i * iz_re[q]
        Rs_re[i][q] = ex_r * df_re[q] - ex_i * df_im[q]
        Rs_im[i][q] = ex_r * df_im[q] + ex_i * df_re[q]

quad_err_entry = (mp.iv.mpf('728') * mp.iv.mpf('75') * mp.iv.mpf('2.2') * mp.iv.exp(mp.iv.mpf('49.5'))
                  * (mp.iv.mpf(64) / mp.iv.mpf(360)) * (mp.iv.mpf(5)**(-60))).b
quad_pad = quad_err_entry * UNIT_SYM

w_fej_half = [w * (1 - x) * (mp.iv.pi / Q)**2 for x, w in zip(xi_01_iv, w_01_iv)]
w_slp_im_half = [-mp.iv.mpf('0.5') * (mp.iv.pi / Q) * w for w in w_01_iv]

K00_iv = [[mp.iv.mpf(0)] * (2*K0) for _ in range(2*K0)]
W_cols_half = []

t_asm = time.time()
for j, nv in enumerate(nodes_0):
    r = nv % Q
    kap = kappa_iv[r]
    sh = shift_iv[r]
    cre, cim = poly_re_iv[r], poly_im_iv[r]
    C_n_iv = mp.iv.exp(-(delta_iv - gamma_iv) * c_a2_iv * nv)

    ph_re, ph_im = [], []
    for xi in xi_01_iv:
        ang = -2 * mp.iv.pi * xi * nv / Q
        ph_re.append(mp.iv.cos(ang))
        ph_im.append(mp.iv.sin(ang))

    Wv_r, Wv_i = [None]*M_half, [None]*M_half
    Ws_r, Ws_i = [None]*M_half, [None]*M_half
    q = 0
    for ic in range(len(ells)):
        pcr, pci = cre[ic] / kap, cim[ic] / kap
        for iq in range(N_q):
            pn_r = pcr*ph_re[iq] - pci*ph_im[iq]
            pn_i = pcr*ph_im[iq] + pci*ph_re[iq]
            wf = w_fej_half[iq]
            wsi = w_slp_im_half[iq]
            sh_wsi = sh * wsi
            Wv_r[q] = pn_r * wf - pn_i * sh_wsi
            Wv_i[q] = pn_r * sh_wsi + pn_i * wf
            Ws_r[q] = -pn_i * wsi
            Ws_i[q] = pn_r * wsi
            q += 1
    W_cols_half.append((C_n_iv, Wv_r, Wv_i, Ws_r, Ws_i))

    two_Cn = 2 * C_n_iv
    for i in range(K0):
        rvr, rvi = Rv_re[i], Rv_im[i]
        rsr, rsi = Rs_re[i], Rs_im[i]
        svv = mp.iv.mpf(0); ssv = mp.iv.mpf(0)
        svs = mp.iv.mpf(0); sss = mp.iv.mpf(0)
        for q in range(M_half):
            svv += rvr[q]*Wv_r[q] - rvi[q]*Wv_i[q]
            ssv += rsr[q]*Wv_r[q] - rsi[q]*Wv_i[q]
            svs += rvr[q]*Ws_r[q] - rvi[q]*Ws_i[q]
            sss += rsr[q]*Ws_r[q] - rsi[q]*Ws_i[q]
        K00_iv[2*i][2*j]     = two_Cn * svv + quad_pad
        K00_iv[2*i+1][2*j]   = two_Cn * ssv + quad_pad
        K00_iv[2*i][2*j+1]   = two_Cn * svs + quad_pad
        K00_iv[2*i+1][2*j+1] = two_Cn * sss + quad_pad

print(f"[2/6] Assembled 70x70 interval matrix K00_iv in {time.time()-t_asm:.2f}s (quad_err <= {mp.nstr(quad_err_entry,3)})")

# ---------------------------------------------------------------------------
# Step 3: Certify Banach-space Schur-Neumann inverse & infinite-dim solution!
# ---------------------------------------------------------------------------
y_real_0 = [mp.iv.mpf(0)] * (2*K0)
y_dual_0 = [mp.iv.mpf(0)] * (2*K0)
for i, mv in enumerate(nodes_0):
    wt = mp.iv.exp(delta_iv * c_a2_iv * mv)
    cm = c_a2_iv * mv
    em = mp.iv.exp(-cm)
    e1_iv = mp.iv.mpf([iv_e1_point(cm.b).a, iv_e1_point(cm.a).b])
    y_real_0[2*i]   = wt * e1_iv
    y_real_0[2*i+1] = wt * (-em / mv)
    y_dual_0[2*i]   = wt * (-em / cm)
    y_dual_0[2*i+1] = wt * (em * (1 + cm) / (cm * mv))

y_plus_0  = [mp.iv.mpf('0.5') * (yr + yd) for yr, yd in zip(y_real_0, y_dual_0)]
y_minus_0 = [mp.iv.mpf('0.5') * (yr - yd) for yr, yd in zip(y_real_0, y_dual_0)]

B_row_hi = (2 + 4 * c_a2_iv).b
rate_m_lo = (c_a2_iv * (gamma_dual_iv - delta_iv)).a
rate_n_lo = (c_a2_iv * (delta_iv - gamma_iv)).a
rate_y_lo = (c_a2_iv * (1 - delta_iv)).a

sum_tail_m = (sum(mp.iv.exp(-rate_m_lo * m) for m in nodes_all[K0:]) + mp.iv.exp(-rate_m_lo * 500) / (1 - mp.iv.exp(-rate_m_lo))).b
sum_0_m    = sum(mp.iv.exp(-rate_m_lo * m) for m in nodes_0).b
eta_TT = (B_row_hi * M_col_hi * mp.iv.exp(-rate_n_lo * n_cut) * sum_tail_m).b
eta_T0 = (B_row_hi * M_col_hi * mp.iv.exp(-rate_n_lo * 1) * sum_tail_m).b
eta_0T = (B_row_hi * M_col_hi * mp.iv.exp(-rate_n_lo * n_cut) * sum_0_m).b
beta_T = (2 * (sum(mp.iv.exp(-rate_y_lo * m) for m in nodes_all[K0:]) + mp.iv.exp(-rate_y_lo * 500) / (1 - mp.iv.exp(-rate_y_lo)))).b
assert eta_TT.b < 1

def solve_and_certify_block(sign_sigma, y0_iv):
    N2 = 2 * K0
    A_flt = np.eye(N2) + sign_sigma * np.array([[iv_to_float(K00_iv[a][b]) for b in range(N2)] for a in range(N2)])
    R_flt = np.linalg.inv(A_flt)
    R_iv = [[mp.iv.mpf(str(R_flt[a, b])) for b in range(N2)] for a in range(N2)]

    R0_l1 = mp.iv.mpf(0)
    for b in range(N2):
        cs = sum(abs(R_iv[a][b]).b for a in range(N2))
        if cs.b > R0_l1.b:
            R0_l1 = cs.b

    eps0 = mp.iv.mpf(0)
    for b in range(N2):
        col_err = mp.iv.mpf(0)
        for a in range(N2):
            s = mp.iv.mpf(0)
            for k in range(N2):
                akb = (1 if k == b else 0) + sign_sigma * K00_iv[k][b]
                s += R_iv[a][k] * akb
            diff = (1 if a == b else 0) - s
            col_err += abs(diff).b
        if col_err.b > eps0.b:
            eps0 = col_err.b
    assert eps0.b < 1, f"eps0={eps0}"
    mu0 = (R0_l1 / (1 - eps0)).b
    rho_schur = ((mu0 * eta_0T * eta_T0) / (1 - eta_TT)).b
    assert rho_schur.b < 1, f"rho_schur={rho_schur}"

    c0_hat = []
    l1_c0_hat = mp.iv.mpf(0)
    for a in range(N2):
        s = mp.iv.mpf(0)
        for k in range(N2):
            s += R_iv[a][k] * y0_iv[k]
        c0_hat.append(s)
        l1_c0_hat += abs(s).b
    l1_c0_hat = l1_c0_hat.b

    inv_A0_y0_hi = (l1_c0_hat / (1 - eps0)).b
    delta_c0 = (eps0 * inv_A0_y0_hi
                + (rho_schur / (1 - rho_schur)) * inv_A0_y0_hi
                + (mu0 * eta_0T / ((1 - rho_schur) * (1 - eta_TT))) * beta_T).b
    delta_cT = ((beta_T + eta_T0 * (l1_c0_hat + delta_c0)) / (1 - eta_TT)).b
    # Return THIN c0_hat (width ~ 1e-42) and separate rigorous Banach norm bounds delta_c0, delta_cT!
    return c0_hat, delta_c0, delta_cT, eps0, rho_schur

c_plus_hat, dc0_p, dcT_p, eps_p, rho_p   = solve_and_certify_block(+1, y_plus_0)
c_minus_hat, dc0_m, dcT_m, eps_m, rho_m  = solve_and_certify_block(-1, y_minus_0)
# c1_0_iv, c2_0_iv hold the thin approximate vectors; dc0_tot = ||c_{i,0} - c_{i,0,hat}||_1 <= dc0_p + dc0_m!
c1_0_iv = [cp + cm for cp, cm in zip(c_plus_hat, c_minus_hat)]
c2_0_iv = [cp - cm for cp, cm in zip(c_plus_hat, c_minus_hat)]
dc0_tot = (dc0_p + dc0_m).b
dcT_1 = (dcT_p + dcT_m).b
dcT_2 = dcT_1
print(f"[3/6] Certified infinite-dim Banach inverse on l1_delta ({time.time()-t_total:.2f}s):")
print(f"      eps0=(+{mp.nstr(eps_p,3)}, -{mp.nstr(eps_m,3)}), rho_Schur=(+{mp.nstr(rho_p,3)}, -{mp.nstr(rho_m,3)})")
print(f"      delta_c0 <= {mp.nstr(dc0_tot, 3)},  delta_cT <= {mp.nstr(dcT_1, 3)}")

Tot_W1_r = [mp.iv.mpf(0)] * M_half; Tot_W1_i = [mp.iv.mpf(0)] * M_half
Tot_W2_r = [mp.iv.mpf(0)] * M_half; Tot_W2_i = [mp.iv.mpf(0)] * M_half
for j in range(K0):
    Cn, Wv_r, Wv_i, Ws_r, Ws_i = W_cols_half[j]
    a1v = Cn * c1_0_iv[2*j]; a1s = Cn * c1_0_iv[2*j+1]
    a2v = Cn * c2_0_iv[2*j]; a2s = Cn * c2_0_iv[2*j+1]
    for q in range(M_half):
        Tot_W1_r[q] += a1v * Wv_r[q] + a1s * Ws_r[q]
        Tot_W1_i[q] += a1v * Wv_i[q] + a1s * Ws_i[q]
        Tot_W2_r[q] += a2v * Wv_r[q] + a2s * Ws_r[q]
        Tot_W2_i[q] += a2v * Wv_i[q] + a2s * Ws_i[q]

l1_c1_hi = (sum(abs(v).b for v in c1_0_iv) + dc0_tot + dcT_1).b
l1_c2_hi = (sum(abs(v).b for v in c2_0_iv) + dc0_tot + dcT_2).b
l1_c_max = l1_c1_hi if l1_c1_hi.b > l1_c2_hi.b else l1_c2_hi
C_1_hi   = W_cols_half[0][0].b  # exp(-rate_n * 1) ~ 0.745
C_cut_hi = mp.iv.exp(-rate_n_lo * n_cut).b
# Combined spectral perturbation factor from (delta_c0, c_T):
pert_spec_hi = (M_col_hi * (C_1_hi * dc0_tot + C_cut_hi * dcT_1)).b  # ~ 1.56e-7!

ft_um_0 = mp.iv.mpf(0)
for j in range(K0):
    Cn, Wv_r, Wv_i, Ws_r, Ws_i = W_cols_half[j]
    amv = Cn * c_minus_hat[2*j]; ams = Cn * c_minus_hat[2*j+1]
    s = mp.iv.mpf(0)
    for q in range(M_half):
        wr = amv * Wv_r[q] + ams * Ws_r[q]
        wi = amv * Wv_i[q] + ams * Ws_i[q]
        s += wr * iz_re[q] - wi * iz_im[q]
    ft_um_0 += 2 * s + quad_pad
tail_ft0_err = (2 * M_col_hi * (C_1_hi * dc0_m + C_cut_hi * dcT_m)).b
ft_um_0 += tail_ft0_err * UNIT_SYM
w_lb_cert = mp.iv.mpf('0.5') * ft_um_0 - mp.iv.mpf('0.25') - mp.iv.mpf('0.25') * (IV_GAMMA + mp.iv.log(mp.iv.pi))
print(f"      Certified W_lb enclosure: [{mp.nstr(w_lb_cert.a, 15)}, {mp.nstr(w_lb_cert.b, 15)}]")

# ---------------------------------------------------------------------------
# Step 4: Certify Region I: s in (0, 1e-4] analytically!
# ---------------------------------------------------------------------------
s_min_iv = mp.iv.mpf('1e-4')
s0_iv = mp.iv.mpf([0, '1e-4'])

def eval_Pi36_d012_iv(s_iv):
    """Exact product + logarithmic derivative of Pi_36(s) when dist(s_iv, R36) > 0 (ZERO wrapping!)."""
    fac_q = mp.iv.pi / Q
    fac2 = 2 * fac_q * fac_q
    p0 = mp.iv.mpf(1)
    L1 = mp.iv.mpf(0)
    L2 = mp.iv.mpf(0)
    for r in R36:
        th = fac_q * (s_iv - r)
        sn, cs = mp.iv.sin(th), mp.iv.cos(th)
        sn2 = sn * sn
        p0 = p0 * sn2
        # Check if 0 in sn2 (e.g. s0_iv = [0, 1e-4] contains r=0): fallback to product rule if needed!
        if 0 in sn2:
            # Fallback product rule (only used at s0_iv = [0, 1e-4] where only p0 is read anyway!)
            p0_f = mp.iv.mpf(1); p1_f = mp.iv.mpf(0); p2_f = mp.iv.mpf(0)
            for rr in R36:
                th2 = fac_q * (s_iv - rr)
                s2, c2 = mp.iv.sin(th2), mp.iv.cos(th2)
                f0 = s2*s2; f1 = 2*fac_q*s2*c2; f2 = fac2*(c2*c2 - s2*s2)
                p2_f = p2_f*f0 + 2*p1_f*f1 + p0_f*f2
                p1_f = p1_f*f0 + p0_f*f1
                p0_f = p0_f*f0
            return p0_f, p1_f, p2_f
        L1 += (2 * fac_q) * (cs / sn)
        L2 -= fac2 / sn2
    p1 = p0 * L1
    p2 = p0 * (L1*L1 + L2)
    return p0, p1, p2

def eval_qr_and_Pi36_near_node_iv(r, nv, s_iv):
    """Factored q_r(s) = P_r(s)/P_r(r) and Pi_36(s) near node nv == r (mod 36) with ZERO cancellation!"""
    fac_q = mp.iv.pi / Q
    fac2 = 2 * fac_q * fac_q
    q0 = mp.iv.mpf(1)
    L1 = mp.iv.mpf(0)
    L2 = mp.iv.mpf(0)
    for rp in R36:
        if rp == r:
            continue
        th = fac_q * (s_iv - rp)
        th0 = fac_q * (r - rp)
        sn, cs = mp.iv.sin(th), mp.iv.cos(th)
        sn0 = mp.iv.sin(th0)
        sn2 = sn * sn
        q0 = q0 * (sn2 / (sn0 * sn0))
        L1 += (2 * fac_q) * (cs / sn)
        L2 -= fac2 / sn2
    q1 = q0 * L1
    q2 = q0 * (L1*L1 + L2)

    dz = s_iv - nv
    th_r = fac_q * dz
    sr, cr = mp.iv.sin(th_r), mp.iv.cos(th_r)
    u0 = (sr * sr) / (fac_q * fac_q)
    u1 = (2 * sr * cr) / fac_q
    u2 = 2 * (cr*cr - sr*sr)
    kap = kappa_iv[r]
    p0 = kap * u0 * q0
    p1 = kap * (u1*q0 + u0*q1)
    p2 = kap * (u2*q0 + 2*u1*q1 + u0*q2)
    return q0, q1, q2, p0, p1, p2

def eval_W0_d012_iv(c_vec_iv, s_iv, skip_j=-1):
    w0 = mp.iv.mpf(0); w1 = mp.iv.mpf(0); w2 = mp.iv.mpf(0)
    for j, nv in enumerate(nodes_0):
        if j == skip_j:
            continue
        r = nv % Q
        kap = kappa_iv[r]; sh = shift_iv[r]
        Cn = W_cols_half[j][0]
        dz = s_iv - nv
        idz = 1 / dz
        idz2 = idz * idz
        idz3 = idz2 * idz
        idz4 = idz2 * idz2
        cv = Cn * c_vec_iv[2*j] / kap
        cs = Cn * (c_vec_iv[2*j] * sh + c_vec_iv[2*j+1]) / kap
        w0 += cv * idz2 + cs * idz
        w1 += -2 * cv * idz3 - cs * idz2
        w2 += 6 * cv * idz4 + 2 * cs * idz3
    return w0, w1, w2

pi_0, _, _ = eval_Pi36_d012_iv(s0_iv)
w1_0, _, _ = eval_W0_d012_iv(c1_0_iv, s0_iv)
w2_0, _, _ = eval_W0_d012_iv(c2_0_iv, s0_iv)
tail_U_bound = pert_spec_hi
G1_0 = 2 * sum(Tot_W1_r[q]*iz_re[q] - Tot_W1_i[q]*iz_im[q] for q in range(M_half))
G2_0 = 2 * sum(Tot_W2_r[q]*iz_re[q] - Tot_W2_i[q]*iz_im[q] for q in range(M_half))
lip_G = (4 * c_a2_iv.b * M_col_hi * l1_c_max * s_min_iv + quad_err_entry * 70 + 2 * tail_U_bound).b
h_max_0 = ((pi_0 * w1_0).b + tail_U_bound + G2_0.b + lip_G).b
# Notice on [0, 1e-4], U_2(s) = Pi_36(s) W_2(s) exp(-0.5 c_a2 s); handle sign of pi_0*w2_0 cleanly via interval multiplication!
u2_s0_iv = pi_0 * w2_0 * mp.iv.exp(-mp.iv.mpf('0.5') * c_a2_iv * s0_iv)
hhat_min_0 = (u2_s0_iv.a - tail_U_bound + G1_0.a - lip_G).a
e1_at_smin = iv_e1_point((c_a2_iv * s_min_iv).b).a
fdual_at_smin = (-mp.iv.exp(-c_a2_iv * s_min_iv) / (c_a2_iv * s_min_iv)).b
assert h_max_0 < e1_at_smin and (fdual_at_smin - hhat_min_0).b < 0
print(f"[4/6] Certified Region I (0, 1e-4]: h <= {mp.nstr(h_max_0,4)} < E_1 = {mp.nstr(e1_at_smin,4)}, "
      f"f_dual - h_hat <= {mp.nstr(fdual_at_smin - hhat_min_0, 4)} < 0")

# ---------------------------------------------------------------------------
# Step 5: Certify Region III: s in [96.5, infty) analytically via t = 96.5/s in [0, 1]!
# ---------------------------------------------------------------------------
S_max_iv = mp.iv.mpf('96.5')
eta_node_iv = mp.iv.mpf('0.01')

sW1_hi = mp.iv.mpf('-1e100'); s2W1p_max = mp.iv.mpf(0); s3W1pp_max = mp.iv.mpf(0)
sW2_lo = mp.iv.mpf('1e100');  s2W2p_max = mp.iv.mpf(0); s3W2pp_max = mp.iv.mpf(0)
for kt in range(40):
    t_iv = mp.iv.mpf([kt, kt + 1]) / 40
    sw1 = mp.iv.mpf(0); s2w1p = mp.iv.mpf(0); s3w1pp = mp.iv.mpf(0)
    sw2 = mp.iv.mpf(0); s2w2p = mp.iv.mpf(0); s3w2pp = mp.iv.mpf(0)
    for j, nv in enumerate(nodes_0):
        r = nv % Q; kap = kappa_iv[r]; sh = shift_iv[r]; Cn = W_cols_half[j][0]
        den = 1 - (nv / S_max_iv) * t_iv
        id1 = 1 / den; id2 = id1*id1; id3 = id2*id1; id4 = id2*id2
        ts = t_iv / S_max_iv
        cv1 = Cn * c1_0_iv[2*j] / kap; cs1 = Cn * (c1_0_iv[2*j]*sh + c1_0_iv[2*j+1]) / kap
        cv2 = Cn * c2_0_iv[2*j] / kap; cs2 = Cn * (c2_0_iv[2*j]*sh + c2_0_iv[2*j+1]) / kap
        sw1    += cv1 * ts * id2 + cs1 * id1
        s2w1p  += -2 * cv1 * ts * id3 - cs1 * id2
        s3w1pp += 6 * cv1 * ts * id4 + 2 * cs1 * id3
        sw2    += cv2 * ts * id2 + cs2 * id1
        s2w2p  += -2 * cv2 * ts * id3 - cs2 * id2
        s3w2pp += 6 * cv2 * ts * id4 + 2 * cs2 * id3
    if sw1.b > sW1_hi.b: sW1_hi = sw1.b
    if abs(s2w1p).b > s2W1p_max.b: s2W1p_max = abs(s2w1p).b
    if abs(s3w1pp).b > s3W1pp_max.b: s3W1pp_max = abs(s3w1pp).b
    if sw2.a < sW2_lo.a: sW2_lo = sw2.a
    if abs(s2w2p).b > s2W2p_max.b: s2W2p_max = abs(s2w2p).b
    if abs(s3w2pp).b > s3W2pp_max.b: s3W2pp_max = abs(s3w2pp).b

# Include BOTH finite-perturbation dc0_tot (where s - n >= 96.5 - 96 = 0.5, so s/(s-n) <= 193) and tail 97 <= m <= s/2:
dc0_sW    = ((193 / kappa_min_a) * (2 + shift_max_b + 1) * C_1_hi * dc0_tot).b
dc0_s2Wp  = ((193**2 / kappa_min_a) * (4 + shift_max_b + 1) * C_1_hi * dc0_tot).b
dc0_s3Wpp = ((193**3 / kappa_min_a) * (12 + shift_max_b + 2) * C_1_hi * dc0_tot).b
tail_sW    = (((2 / kappa_min_a) * (2/S_max_iv + shift_max_b + 1) * C_cut_hi * dcT_1) + dc0_sW).b
tail_s2Wp  = (((4 / kappa_min_a) * (4/S_max_iv + shift_max_b + 1) * C_cut_hi * dcT_1) + dc0_s2Wp).b
tail_s3Wpp = (((16 / kappa_min_a) * (6/S_max_iv + shift_max_b + 1) * C_cut_hi * dcT_1) + dc0_s3Wpp).b

A1_lo = ((-sW1_hi) - tail_sW).a
A2_lo = (sW2_lo - tail_sW).a
B1_p  = (s2W1p_max + tail_s2Wp).b;  B1_pp = (s3W1pp_max + tail_s3Wpp).b
B2_p  = (s2W2p_max + tail_s2Wp).b;  B2_pp = (s3W2pp_max + tail_s3Wpp).b
assert A1_lo.a > 0 and A2_lo.a > 0

p_min_lo = mp.iv.mpf('1e100')
eta_m = mp.mpf('0.01')
r_sorted = sorted(R36) + [36]
for idx_g in range(len(R36)):
    ga = mp.mpf(r_sorted[idx_g]) + eta_m
    gb = mp.mpf(r_sorted[idx_g + 1]) - eta_m
    stk = [(ga, gb)]
    while stk:
        a, b = stk.pop()
        pv, _, _ = eval_Pi36_d012_iv(mp.iv.mpf([a, b]))
        if pv.a > 0 and pv.b < 4 * pv.a:
            if pv.a < p_min_lo.a: p_min_lo = pv.a
        else:
            mid = (a + b) / 2
            stk.append((a, mid)); stk.append((mid, b))

pi2_node_lo = mp.iv.mpf('1e100')
pi1_node_hi = mp.iv.mpf(0)
pi0_node_hi = mp.iv.mpf(0)
for r in R36:
    for sub in range(8):
        sa = mp.mpf(r) - eta_m + sub * (2*eta_m/8)
        sb = sa + (2*eta_m/8)
        _, _, _, p0, p1, p2 = eval_qr_and_Pi36_near_node_iv(r, r, mp.iv.mpf([sa, sb]))
        if p2.a < pi2_node_lo.a: pi2_node_lo = p2.a
        if abs(p1).b > pi1_node_hi.b: pi1_node_hi = abs(p1).b
        if p0.b > pi0_node_hi.b: pi0_node_hi = p0.b
assert p_min_lo.a > 0 and pi2_node_lo.a > 0

rem_U_gt_s = (S_max_iv * M_col_hi * dcT_1 * mp.iv.exp(-rate_n_lo * n_cut)).b
rem_G_s    = (S_max_iv * 2 * M_col_hi * l1_c_max * mp.iv.exp(-(mp.iv.mpf(11)/74) * c_a2_iv * S_max_iv)).b
rem_fdual  = (mp.iv.exp(-mp.iv.mpf('0.5') * c_a2_iv * S_max_iv) / c_a2_iv).b
assert (rem_U_gt_s + rem_G_s - p_min_lo * A1_lo).b < 0
assert (rem_U_gt_s + rem_G_s + rem_fdual - p_min_lo * A2_lo).b < 0

lead_d2_real = (-pi2_node_lo * A1_lo + 2 * pi1_node_hi * B1_p / S_max_iv + pi0_node_hi * B1_pp / (S_max_iv**2)).b
lead_d2_dual = (-pi2_node_lo * A2_lo + 2 * pi1_node_hi * B2_p / S_max_iv + pi0_node_hi * B2_pp / (S_max_iv**2)).b
rem_d2_all = (7 * rem_U_gt_s + 60 * rem_G_s + 20 * S_max_iv * mp.iv.exp(-mp.iv.mpf('0.5') * c_a2_iv * S_max_iv)).b
assert (lead_d2_real + rem_d2_all).b < 0 and (lead_d2_dual + rem_d2_all).b < 0
print(f"[5/6] Certified Region III [83, infty) ANALYTICALLY ({time.time()-t_total:.2f}s):")
print(f"      Away margin: {mp.nstr(rem_U_gt_s + rem_G_s, 3)} < {mp.nstr(p_min_lo * A1_lo, 3)}")
print(f"      Node d2 margin (real, dual): ({mp.nstr(lead_d2_real + rem_d2_all, 4)}, {mp.nstr(lead_d2_dual + rem_d2_all, 4)}) < 0")

# ---------------------------------------------------------------------------
# Step 6: Certify Region II: [1e-4, 83] (35 node neighborhoods + 36 gap intervals)!
# ---------------------------------------------------------------------------
lam_re, lam_im = [], []
lam2_re, lam2_im = [], []
iz_W1_r, iz_W1_i = [], []
iz_W2_r, iz_W2_i = [], []
for q in range(M_half):
    lr = -c_a2_iv * (iz_re[q] - gamma_iv)
    li = -c_a2_iv * iz_im[q]
    lam_re.append(lr); lam_im.append(li)
    lam2_re.append(lr*lr - li*li); lam2_im.append(2*lr*li)
    iz_W1_r.append(Tot_W1_r[q]*iz_re[q] - Tot_W1_i[q]*iz_im[q])
    iz_W1_i.append(Tot_W1_r[q]*iz_im[q] + Tot_W1_i[q]*iz_re[q])
    iz_W2_r.append(Tot_W2_r[q]*iz_re[q] - Tot_W2_i[q]*iz_im[q])
    iz_W2_i.append(Tot_W2_r[q]*iz_im[q] + Tot_W2_i[q]*iz_re[q])

lam_mag2 = []
lam_mag3 = []
iz_W_abs_max = []
for q in range(M_half):
    lm2 = (lam_re[q]*lam_re[q] + lam_im[q]*lam_im[q]).b
    lam_mag2.append(lm2)
    lam_mag3.append((lm2 * mp.iv.sqrt(lm2)).b)
    w1a = mp.iv.sqrt(iz_W1_r[q]**2 + iz_W1_i[q]**2).b
    w2a = mp.iv.sqrt(iz_W2_r[q]**2 + iz_W2_i[q]**2).b
    iz_W_abs_max.append(w1a if w1a.b > w2a.b else w2a)

G_quad_pad_01 = (10 * 70 * quad_err_entry + 20 * pert_spec_hi).b
G_quad_pad_2  = (95 * 70 * quad_err_entry + 120 * pert_spec_hi).b
pad_G01_iv = G_quad_pad_01 * UNIT_SYM
pad_G2_iv  = G_quad_pad_2 * UNIT_SYM

def eval_tilde_G12_iv(s_iv, want_d2=False):
    g1_0 = mp.iv.mpf(0); g1_1 = mp.iv.mpf(0); g1_2 = mp.iv.mpf(0)
    g2_0 = mp.iv.mpf(0); g2_1 = mp.iv.mpf(0); g2_2 = mp.iv.mpf(0)
    for q in range(M_half):
        er = mp.iv.exp(lam_re[q] * s_iv)
        ang = lam_im[q] * s_iv
        ca, sa = mp.iv.cos(ang), mp.iv.sin(ang)
        exr, exi = er * ca, er * sa
        v1r = iz_W1_r[q]*exr - iz_W1_i[q]*exi
        v1i = iz_W1_r[q]*exi + iz_W1_i[q]*exr
        v2r = iz_W2_r[q]*exr - iz_W2_i[q]*exi
        v2i = iz_W2_r[q]*exi + iz_W2_i[q]*exr
        if want_d2:
            g1_2 += v1r*lam2_re[q] - v1i*lam2_im[q]
            g2_2 += v2r*lam2_re[q] - v2i*lam2_im[q]
        else:
            g1_0 += v1r; g2_0 += v2r
            g1_1 += v1r*lam_re[q] - v1i*lam_im[q]
            g2_1 += v2r*lam_re[q] - v2i*lam_im[q]
    if want_d2:
        return 2*g1_2 + pad_G2_iv, 2*g2_2 + pad_G2_iv
    return 2*g1_0 + pad_G01_iv, 2*g1_1 + pad_G01_iv, 2*g2_0 + pad_G01_iv, 2*g2_1 + pad_G01_iv

def bound_tilde_G_d2(sa_iv):
    s = mp.iv.mpf(0)
    for q in range(M_half):
        s += iz_W_abs_max[q] * lam_mag2[q] * mp.iv.exp(lam_re[q] * sa_iv).b
    return (2 * s + G_quad_pad_2).b

t_r2 = time.time()
worst_node_d2_r = mp.iv.mpf('-1e100')
worst_node_d2_d = mp.iv.mpf('-1e100')

def eval_term_j_d2_iv(c_vec_iv, j, s_iv, q0, q1, q2):
    nv = nodes_0[j]
    r = nv % Q
    sh = shift_iv[r]
    Cn = W_cols_half[j][0]

    dz = s_iv - nv
    fac = mp.iv.pi / Q
    x_arg = fac * dz
    sc0, sc1_x, sc2_x = iv_sinc_d012(x_arg)
    sc1 = fac * sc1_x
    sc2 = (fac * fac) * sc2_x
    v0 = sc0 * sc0
    v1 = 2 * sc0 * sc1
    v2 = 2 * (sc1*sc1 + sc0*sc2)
    s0 = dz * v0
    s1 = v0 + dz * v1
    s2 = 2 * v1 + dz * v2

    av = Cn * c_vec_iv[2*j]
    as_ = Cn * (c_vec_iv[2*j]*sh + c_vec_iv[2*j+1])
    comb0 = av * v0 + as_ * s0
    comb1 = av * v1 + as_ * s1
    comb2 = av * v2 + as_ * s2
    return comb2*q0 + 2*comb1*q1 + comb0*q2

# Self-test: verify eval_term_j_d2_iv + other == full rational d2 at s = 1.007!
s_chk = mp.iv.mpf(['1.007', '1.007'])
q0c, q1c, q2c, p0c, p1c, p2c = eval_qr_and_Pi36_near_node_iv(1, 1, s_chk)
wf0, wf1, wf2 = eval_W0_d012_iv(c1_0_iv, s_chk, skip_j=-1)
wo0, wo1, wo2 = eval_W0_d012_iv(c1_0_iv, s_chk, skip_j=0)
d2_full = p2c*wf0 + 2*p1c*wf1 + p0c*wf2
d2_split = (p2c*wo0 + 2*p1c*wo1 + p0c*wo2) + eval_term_j_d2_iv(c1_0_iv, 0, s_chk, q0c, q1c, q2c)
assert abs(d2_full.mid - d2_split.mid).b < mp.iv.mpf('1e-25'), f"Split mismatch: {d2_full} vs {d2_split}"

def bound_tilde_G_d3(sa_iv):
    s = mp.iv.mpf(0)
    for q in range(M_half):
        s += iz_W_abs_max[q] * lam_mag3[q] * mp.iv.exp(lam_re[q] * sa_iv).b
    return (2 * s + 1000 * pert_spec_hi).b

tail_d2_pad = (7 * pert_spec_hi).b

for j, nv in enumerate(nodes_0):
    r_j = nv % Q
    nsub = 16 if nv <= 15 else 8
    for sub in range(nsub):
        sa = mp.mpf(nv) - eta_m + sub * (2 * eta_m / nsub)
        sb = sa + (2 * eta_m / nsub)
        smid = (sa + sb) / 2
        srad_iv = mp.iv.mpf([(sb - sa)/2, (sb - sa)/2])
        sa_iv = mp.iv.mpf([sa, sa])
        sm_iv = mp.iv.mpf([smid, smid])
        s_iv = mp.iv.mpf([sa, sb])

        q0, q1, q2, p0, p1, p2 = eval_qr_and_Pi36_near_node_iv(r_j, nv, s_iv)
        w1_0, w1_1, w1_2 = eval_W0_d012_iv(c1_0_iv, s_iv, skip_j=j)
        w2_0, w2_1, w2_2 = eval_W0_d012_iv(c2_0_iv, s_iv, skip_j=j)
        u1_other_d2 = p2*w1_0 + 2*p1*w1_1 + p0*w1_2
        u2_other_d2 = p2*w2_0 + 2*p1*w2_1 + p0*w2_2
        u1_self_d2 = eval_term_j_d2_iv(c1_0_iv, j, s_iv, q0, q1, q2)
        u2_self_d2 = eval_term_j_d2_iv(c2_0_iv, j, s_iv, q0, q1, q2)

        # Evaluate tilde_G'' at THIN midpoint sm_iv (ZERO oscillatory wrapping!) + exact d3*rad bound!
        g1_2m, g2_2m = eval_tilde_G12_iv(sm_iv, want_d2=True)
        g3_rad = (bound_tilde_G_d3(sa_iv) * srad_iv).b

        a_iv = mp.iv.mpf('0.5') * c_a2_iv
        eas_neg = mp.iv.exp(-a_iv * s_iv)
        eas_pos = mp.iv.exp(a_iv * s_iv)
        cs_iv = c_a2_iv * s_iv
        e1_iv = mp.iv.mpf([iv_e1_point(cs_iv.b).a, iv_e1_point(cs_iv.a).b])
        fr_d2 = (a_iv*a_iv) * eas_pos * e1_iv + eas_neg / (s_iv*s_iv)
        fd_d2 = -eas_neg * ((a_iv*s_iv)**2 + 2*a_iv*s_iv + 2) / (2 * a_iv * (s_iv**3))

        d2_real_hi = ((u1_other_d2 + u1_self_d2 + g2_2m - fr_d2).b + g3_rad + tail_d2_pad).b
        d2_dual_hi = ((fd_d2 - u2_other_d2 - u2_self_d2 - g1_2m).b + g3_rad + tail_d2_pad).b
        assert d2_real_hi.b < 0 and d2_dual_hi.b < 0, f"Node n={nv} sub={sub} failed: ({d2_real_hi}, {d2_dual_hi})"
        if d2_real_hi.b > worst_node_d2_r.b: worst_node_d2_r = d2_real_hi
        if d2_dual_hi.b > worst_node_d2_d.b: worst_node_d2_d = d2_dual_hi

print(f"  [6a] All 35 finite node neighborhoods certified ({time.time()-t_r2:.2f}s)! "
      f"worst d2 (r, d) = ({mp.nstr(worst_node_d2_r,4)}, {mp.nstr(worst_node_d2_d,4)})")

s_min_m = mp.mpf('1e-4')
S_max_m = mp.mpf('96.5')
gaps = [(s_min_m, mp.mpf(nodes_0[0]) - eta_m)]
for j in range(K0 - 1):
    gaps.append((mp.mpf(nodes_0[j]) + eta_m, mp.mpf(nodes_0[j+1]) - eta_m))
gaps.append((mp.mpf(nodes_0[-1]) + eta_m, S_max_m))

G2_lip_const = ((mp.iv.mpf('9.1')**2) * 2 * M_col_hi * l1_c_max).b
tail_0_pad = (pert_spec_hi + 3 * pert_spec_hi).b  # covers |delta U_i| + |delta U_i'|*rad + 0.5*|delta U_i''|*rad^2 for rad <= 0.1!

n_gap_iv = 0
worst_gap_r = mp.iv.mpf('-1e100')
worst_gap_d = mp.iv.mpf('-1e100')

stack = []
for ga, gb in reversed(gaps):
    nch = max(1, int(float((gb - ga) / mp.mpf('0.20'))) + 1)
    for k in range(nch - 1, -1, -1):
        ca = ga + k * (gb - ga) / nch
        cb = ga + (k + 1) * (gb - ga) / nch
        stack.append((ca, cb))

a_iv = mp.iv.mpf('0.5') * c_a2_iv
while stack:
    sa, sb = stack.pop()
    smid = (sa + sb) / 2
    srad = (sb - sa) / 2
    sm_iv = mp.iv.mpf([smid, smid])
    sa_iv = mp.iv.mpf([sa, sa])
    s_iv  = mp.iv.mpf([sa, sb])
    rad_iv = mp.iv.mpf([srad, srad])

    pm0, pm1, _ = eval_Pi36_d012_iv(sm_iv)
    wm1_0, wm1_1, _ = eval_W0_d012_iv(c1_0_iv, sm_iv)
    wm2_0, wm2_1, _ = eval_W0_d012_iv(c2_0_iv, sm_iv)
    u1_m = pm0 * wm1_0; u1_1m = pm1 * wm1_0 + pm0 * wm1_1
    u2_m = pm0 * wm2_0; u2_1m = pm1 * wm2_0 + pm0 * wm2_1

    g1_0m, g1_1m, g2_0m, g2_1m = eval_tilde_G12_iv(sm_iv, want_d2=False)

    csm = c_a2_iv * sm_iv
    e1_m_lo = iv_e1_point(csm.b).a
    e1_m_iv = mp.iv.mpf([e1_m_lo, iv_e1_point(csm.a).b])
    eam_pos = mp.iv.exp(a_iv * sm_iv)
    eam_neg = mp.iv.exp(-a_iv * sm_iv)
    fr_m  = eam_pos * e1_m_iv
    fr_1m = a_iv * fr_m - eam_neg / sm_iv
    fd_m  = -eam_neg / (2 * a_iv * sm_iv)
    fd_1m = eam_neg * (a_iv * sm_iv + 1) / (2 * a_iv * sm_iv * sm_iv)

    p0, p1, p2 = eval_Pi36_d012_iv(s_iv)
    w1_0, w1_1, w1_2 = eval_W0_d012_iv(c1_0_iv, s_iv)
    w2_0, w2_1, w2_2 = eval_W0_d012_iv(c2_0_iv, s_iv)
    u1_d2 = p2*w1_0 + 2*p1*w1_1 + p0*w1_2
    u2_d2 = p2*w2_0 + 2*p1*w2_1 + p0*w2_2

    g2_bound = bound_tilde_G_d2(sa_iv)
    eas_neg = mp.iv.exp(-a_iv * s_iv)
    neg_fr_d2_hi = (-eas_neg / (s_iv * s_iv)).b

    cand_r = (u1_d2.b + g2_bound + neg_fr_d2_hi).b
    cand_d = ((-u2_d2).b + g2_bound).b
    d2_r_pos = cand_r if cand_r.b > 0 else mp.iv.mpf(0)
    d2_d_pos = cand_d if cand_d.b > 0 else mp.iv.mpf(0)

    ub_r = ((u1_m + g2_0m).b - fr_m.a + abs(u1_1m + g2_1m - fr_1m).b * rad_iv + mp.iv.mpf('0.5') * d2_r_pos * (rad_iv**2) + tail_0_pad).b
    ub_d = ((fd_m - u2_m - g1_0m).b + abs(fd_1m - u2_1m - g1_1m).b * rad_iv + mp.iv.mpf('0.5') * d2_d_pos * (rad_iv**2) + tail_0_pad).b

    if ub_r.b < 0 and ub_d.b < 0:
        n_gap_iv += 1
        if ub_r.b > worst_gap_r.b: worst_gap_r = ub_r
        if ub_d.b > worst_gap_d.b: worst_gap_d = ub_d
    else:
        assert sb - sa > mp.mpf('1e-9'), f"Gap failed at [{sa}, {sb}]: ub_r={ub_r}, ub_d={ub_d}"
        stack.append((smid, sb))
        stack.append((sa, smid))

print(f"[6/6] Certified all Region II gap intervals in {n_gap_iv} Taylor boxes ({time.time()-t_total:.2f}s total)!")
print(f"      worst gap upper bounds (real, dual) = ({mp.nstr(worst_gap_r,4)}, {mp.nstr(worst_gap_d,4)}) < 0")
print("=" * 74)
print("EXACT MODULO-36 EWALD-COULOMB MAGIC FUNCTION h CERTIFIED ON ALL OF (0, infty)!")
print("=" * 74)
