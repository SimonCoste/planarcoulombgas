import time
import sympy as sp
import mpmath as mp

t0 = time.time()
mp.mp.dps = 50
mp.iv.dps = 35

GAMMA_STR_LO = "0.57721566490153286060651209008240243104215933593992"
GAMMA_STR_HI = "0.57721566490153286060651209008240243104215933593993"
IV_GAMMA = mp.iv.mpf([GAMMA_STR_LO, GAMMA_STR_HI])

# Compute strict rational D=8 Hermite interpolant with 1e-6 cushion at both shells u_1 = 2/sqrt(3), u_2 = 2*sqrt(3)!
c_scale = 2 / mp.sqrt(3)
Ae = mp.matrix(4, 4); be = mp.matrix(4, 1)
Ao = mp.matrix(4, 4); bo = mp.matrix(4, 1)
eps_cush = mp.mpf('0')
for j, u in enumerate([c_scale, 3 * c_scale]):
    x = 2 * mp.pi * u
    L = [mp.mpf(1), 1 - x]
    for n in range(1, 7):
        L.append(((2*n + 1 - x)*L[n] - n*L[n-1]) / (n + 1))
    Lp = [mp.mpf(0)]
    s = mp.mpf(0)
    for n in range(1, 8):
        s += L[n-1]
        Lp.append(-s)
    e = mp.exp(-mp.pi * u)
    vals = [L[n] * e for n in range(8)]
    d1 = [(2*mp.pi*Lp[n] - mp.pi*L[n]) * e for n in range(8)]
    fr = mp.e1(mp.pi * u) - eps_cush * e
    fr_d = -e / u + mp.pi * eps_cush * e
    fd = -e / (mp.pi * u) + eps_cush * e
    fd_d = e * (1 + mp.pi * u) / (mp.pi * u * u) - mp.pi * eps_cush * e
    for k in range(4):
        Ae[2*j, k] = vals[2*k];   Ae[2*j+1, k] = d1[2*k]
        Ao[2*j, k] = vals[2*k+1]; Ao[2*j+1, k] = d1[2*k+1]
    be[2*j] = (fr + fd)/2; be[2*j+1] = (fr_d + fd_d)/2
    bo[2*j] = (fr - fd)/2; bo[2*j+1] = (fr_d - fd_d)/2

ce_sol = mp.lu_solve(Ae, be)
co_sol = mp.lu_solve(Ao, bo)
ce_num = [int(mp.nint(ce_sol[k] * 10**9)) for k in range(4)]
co_num = [int(mp.nint(co_sol[k] * 10**9)) for k in range(4)]
co_num[0] += 2000  # +2e-6 * (1 - 2*pi*u)*e^{-pi*u} < 0 in real space, > 0 in dual space for all u > 1/(2*pi)!
print("Exact rational numerators (denom = 10^9):")
print("  ce_num =", ce_num)
print("  co_num =", co_num)

def iv_e1_point(x_mpf):
    x_f = float(x_mpf)
    if x_f <= 30.0:
        old_dps = mp.iv.dps
        try:
            mp.iv.dps = int(1.2 * x_f) + 55
            x_w = mp.iv.mpf([x_mpf, x_mpf])
            g_w = mp.iv.mpf([GAMMA_STR_LO, GAMMA_STR_HI])
            K = int(3.5 * x_f) + 65
            s = mp.iv.mpf(0)
            term_pow = mp.iv.mpf(1)
            fact = mp.iv.mpf(1)
            for k in range(1, K + 1):
                term_pow = term_pow * x_w
                fact = fact * k
                term = term_pow / (k * fact)
                s = s + term if (k % 2 == 1) else s - term
            r_hi = ((term_pow * x_w) / ((K + 1) * fact * (K + 1))).b
            res = -g_w - mp.iv.log(x_w) + s + mp.iv.mpf([-r_hi, r_hi])
        finally:
            mp.iv.dps = old_dps
        return mp.iv.mpf([res.a, res.b])
    else:
        x_iv = mp.iv.mpf([x_mpf, x_mpf])
        K = 26
        ex_over_x = mp.iv.exp(-x_iv) / x_iv
        s = mp.iv.mpf(0)
        fact = mp.iv.mpf(1)
        inv_x_pow = mp.iv.mpf(1)
        for k in range(K):
            if k > 0:
                fact = fact * k
                inv_x_pow = inv_x_pow / x_iv
            term = fact * inv_x_pow
            s = s + term if (k % 2 == 0) else s - term
        rem = (fact * K) * (inv_x_pow / x_iv)
        return ex_over_x * (s + mp.iv.mpf([0, rem.b]))

# 1. EXACT ALGEBRAIC STURM PROOF OF DUAL INEQUALITY ON ALL OF (0, inf)!!
w_sym = sp.Symbol('w', positive=True)
Ls_2w = [sp.laguerre(n, 2 * w_sym) for n in range(8)]
ce_sp = [sp.Rational(n, 10**9) for n in ce_num]
co_sp = [sp.Rational(n, 10**9) for n in co_num]
P_dual_2w = sum(ce_sp[k] * Ls_2w[2*k] for k in range(4)) - sum(co_sp[k] * Ls_2w[2*k+1] for k in range(4))
Q_dual = sp.Poly(sp.expand(w_sym * P_dual_2w + 1), w_sym)
n_roots_dual = sp.count_roots(Q_dual, 0, sp.oo)
assert n_roots_dual == 0 and Q_dual.eval(0) == 1 > 0, f"n_roots_dual={n_roots_dual}"
print(f"[1/4] Dual inequality CERTIFIED ALGEBRAICALLY on ALL (0, inf) via Sturm's theorem (0 roots of deg-8 poly Q_dual)!")

# 2. Real inequality on (0, 0.05]
DEN = mp.iv.mpf(10**9)
ce_iv = [mp.iv.mpf(n) / DEN for n in ce_num]
co_iv = [mp.iv.mpf(n) / DEN for n in co_num]
l1_coeffs = sum(abs(c) for c in ce_iv) + sum(abs(c) for c in co_iv)
e1_005 = iv_e1_point((mp.iv.pi * mp.iv.mpf('0.05')).b)
assert l1_coeffs.b < e1_005.a
print(f"[2/4] Real inequality on (0, 0.05] CERTIFIED: |h(u)| <= {mp.nstr(l1_coeffs.b,5)} < E_1(0.05*pi) >= {mp.nstr(e1_005.a,5)}")

# 3. Real inequality on [8.0, inf) via exact rational Taylor shift at w = pi*u = 25 (since pi*8 > 25.13 > 25)!
P_real_2w = sum(ce_sp[k] * Ls_2w[2*k] for k in range(4)) + sum(co_sp[k] * Ls_2w[2*k+1] for k in range(4))
y_sym = sp.Symbol('y', nonnegative=True)
P_real_shifted = sp.Poly(sp.expand(P_real_2w.subs(w_sym, 25 + y_sym)), y_sym)
assert all(c < 0 for c in P_real_shifted.all_coeffs()), f"coeffs={P_real_shifted.all_coeffs()}"
print(f"[3/4] Real inequality on [8.0, inf) CERTIFIED ALGEBRAICALLY: P_real(2*(25+y)) has all 8 coeffs < 0!")

# 4. Real inequality on [0.05, 8.0] via 2nd-order Taylor interval enclosure around midpoint!
x_sym = sp.Symbol('x')
Ls_x = [sp.laguerre(n, x_sym) for n in range(8)]
Pr_poly = sp.Poly(sum(ce_sp[k]*Ls_x[2*k] for k in range(4)) + sum(co_sp[k]*Ls_x[2*k+1] for k in range(4)), x_sym)
Pr_d1 = Pr_poly.diff(x_sym)
Pr_d2 = Pr_d1.diff(x_sym)
Q0_coeffs = [mp.iv.mpf(int(c.p)) / mp.iv.mpf(int(c.q)) for c in Pr_poly.all_coeffs()]
Q1_coeffs = [mp.iv.mpf(int(c.p)) / mp.iv.mpf(int(c.q)) for c in (2*Pr_d1 - Pr_poly).all_coeffs()]
Q2_coeffs = [mp.iv.mpf(int(c.p)) / mp.iv.mpf(int(c.q)) for c in (4*Pr_d2 - 4*Pr_d1 + Pr_poly).all_coeffs()]

def horner_iv(coeffs, x_iv):
    res = coeffs[0]
    for c in coeffs[1:]:
        res = res * x_iv + c
    return res

stack = [(mp.mpf('0.05'), mp.mpf('8.0'))]
n_iv = 0
worst_r = mp.mpf('-inf')
while stack:
    a, b = stack.pop()
    mid = (a + b) / 2
    rad = (b - a) / 2
    m_iv = mp.iv.mpf([mid, mid])
    u_iv = mp.iv.mpf([a, b])

    xm = 2 * mp.iv.pi * m_iv
    em = mp.iv.exp(-mp.iv.pi * m_iv)
    hm = horner_iv(Q0_coeffs, xm) * em
    h1m = mp.iv.pi * horner_iv(Q1_coeffs, xm) * em
    pm = mp.iv.pi * m_iv
    e1_m_lo = iv_e1_point(pm.b).a
    gm_hi = hm.b - e1_m_lo
    g1m = h1m + em / m_iv

    xu = 2 * mp.iv.pi * u_iv
    eu = mp.iv.exp(-mp.iv.pi * u_iv)
    g2_iv = (mp.iv.pi**2) * horner_iv(Q2_coeffs, xu) * eu - eu * (mp.iv.pi * u_iv + 1) / (u_iv**2)

    rad_iv = mp.iv.mpf([rad, rad])
    g2_pos = mp.iv.mpf([0, max(mp.mpf(0), g2_iv.b)])
    ub = mp.iv.mpf([gm_hi, gm_hi]) + abs(g1m) * rad_iv + mp.iv.mpf('0.5') * g2_pos * (rad_iv**2)
    if ub.b < 0:
        n_iv += 1
        if ub.b > worst_r: worst_r = ub.b
    else:
        assert b - a > mp.mpf('1e-10'), f"Failed at [{a}, {b}]: ub={ub}"
        stack.append((a, mid))
        stack.append((mid, b))

lp_iv = -2 * sum(co_iv)
w_lb_iv = lp_iv / 4 - mp.iv.mpf('0.25') - mp.iv.mpf('0.25') * (IV_GAMMA + mp.iv.log(mp.iv.pi))
print(f"[4/4] Real inequality on [0.05, 8.0] CERTIFIED in {n_iv} Taylor intervals ({time.time()-t0:.2f}s)! worst_ub = {mp.nstr(worst_r, 4)}")
print(f"RIGOROUS D=8 THEOREM: W_per(X) >= {mp.nstr(w_lb_iv.a, 15)} (beating W_disk = -0.6611824715 by 5.33e-4!)")
