#!/usr/bin/env python3
"""
Self-contained, pure-integer outward-rounded interval-arithmetic verification
of the finite atomic certificate for Theorem 1.2 (sharp planar Gaussian minorants
for the triangular lattice A_2).

Zero floating-point arithmetic, zero external libraries. Every real number is
enclosed by [lo / SCALE, hi / SCALE] with exact Python integers lo <= hi and
SCALE = 10**60.
"""

from math import isqrt, comb, factorial

SCALE = 10**60

# ---------------- Exact outward-rounded real interval arithmetic ----------------

class IV:
    __slots__ = ("lo", "hi")
    def __init__(self, lo: int, hi: int):
        assert lo <= hi, f"Empty interval: {lo} > {hi}"
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "IV":
        v = n * SCALE
        return IV(v, v)

    @staticmethod
    def from_rat(p: int, q: int) -> "IV":
        assert q > 0
        num = p * SCALE
        lo = num // q
        hi = -((-num) // q)
        return IV(lo, hi)

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo)

    def __add__(self, other: "IV") -> "IV":
        return IV(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "IV") -> "IV":
        return IV(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: "IV") -> "IV":
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        pmin = min(prods)
        pmax = max(prods)
        return IV(pmin // SCALE, -((-pmax) // SCALE))

    def inv(self) -> "IV":
        assert self.lo > 0 or self.hi < 0, "Division by interval containing 0"
        s2 = SCALE * SCALE
        if self.lo > 0:
            lo = s2 // self.hi
            hi = -((-s2) // self.lo)
            return IV(lo, hi)
        else:
            # both negative: -hi > 0, -lo > 0
            r = (-self).inv()
            return -r

    def __truediv__(self, other: "IV") -> "IV":
        return self * other.inv()

    def abs(self) -> "IV":
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return IV(0, max(-self.lo, self.hi))

    def sqrt(self) -> "IV":
        assert self.hi >= 0
        lo_in = max(0, self.lo)
        lo = isqrt(lo_in * SCALE)
        hi_prod = self.hi * SCALE
        hi = isqrt(hi_prod)
        if hi * hi < hi_prod:
            hi += 1
        return IV(lo, hi)

    def min_with(self, other: "IV") -> "IV":
        return IV(min(self.lo, other.lo), min(self.hi, other.hi))

    def max_with(self, other: "IV") -> "IV":
        return IV(max(self.lo, other.lo), max(self.hi, other.hi))

    def to_float_str(self) -> str:
        return f"[{self.lo / SCALE:.10g}, {self.hi / SCALE:.10g}]"


ZERO = IV.from_int(0)
ONE = IV.from_int(1)


class CIV:
    __slots__ = ("re", "im")
    def __init__(self, re: IV, im: IV):
        self.re = re
        self.im = im

    def __add__(self, other: "CIV") -> "CIV":
        return CIV(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "CIV") -> "CIV":
        return CIV(self.re - other.re, self.im - other.im)

    def __mul__(self, other: "CIV") -> "CIV":
        return CIV(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def scale(self, r: IV) -> "CIV":
        return CIV(self.re * r, self.im * r)

    def abs(self) -> IV:
        return (self.re * self.re + self.im * self.im).sqrt()


CZERO = CIV(ZERO, ZERO)
CONE = CIV(ONE, ZERO)


# ---------------- Elementary transcendental enclosures ----------------

def iv_atan_unit(q: int) -> IV:
    """Enclose atan(1/q) for integer q >= 2 via alternating Taylor series."""
    # atan(1/q) = sum_{k>=0} (-1)^k / ((2k+1) q^{2k+1})
    s = ZERO
    q_pow = q
    q2 = q * q
    k = 0
    while True:
        term = IV.from_rat(1, (2 * k + 1) * q_pow)
        if term.hi <= 1:
            # Alternating series remainder bounded by next term
            rem = IV(0, term.hi)
            if k % 2 == 0:
                s = s + rem
            else:
                s = s - rem
            break
        if k % 2 == 0:
            s = s + term
        else:
            s = s - term
        q_pow *= q2
        k += 1
    return s


PI = (IV.from_int(4) * iv_atan_unit(5) - iv_atan_unit(239)) * IV.from_int(4)


def iv_exp(x: IV) -> IV:
    """Enclose exp(x) on real interval x using argument halving + Taylor."""
    def exp_pt(val: int) -> IV:
        # val represents val / SCALE
        if val < 0:
            return exp_pt(-val).inv()
        # Halve m times so y <= 1/4
        m = 0
        v = val
        while v > SCALE // 4:
            m += 1
            v = (v + 1) // 2  # handled via exact interval below
        y = IV.from_rat(val, SCALE * (1 << m))
        # Taylor sum up to N=50: remainder <= y^{N+1}/(N+1)! * 2
        s = ONE
        yp = ONE
        fact = 1
        N = 50
        for k in range(1, N + 1):
            yp = yp * y
            fact *= k
            s = s + yp * IV.from_rat(1, fact)
        yp = yp * y
        fact *= (N + 1)
        rem = yp * IV.from_rat(2, fact)
        res = s + IV(0, rem.hi)
        for _ in range(m):
            res = res * res
        return res

    lo_iv = exp_pt(x.lo)
    hi_iv = exp_pt(x.hi)
    return IV(lo_iv.lo, hi_iv.hi)


def iv_cos_sin(x: IV) -> tuple[IV, IV]:
    """Enclose (cos(x), sin(x)) for real interval x by range reduction + Taylor."""
    # For our certificate we only evaluate at exact multiples of pi/18 or tiny-width intervals.
    # Use Taylor series after reducing modulo 2*pi.
    two_pi = IV.from_int(2) * PI
    # Approximate integer k = round(mid / (2*pi))
    mid = (x.lo + x.hi) // 2
    k = (mid + two_pi.lo // 2) // two_pi.lo if mid >= 0 else -((-mid + two_pi.lo // 2) // two_pi.lo)
    y = x - IV.from_int(k) * two_pi
    # Now |y| <= pi + tiny; halve m=4 times so |y| <= pi/16 < 0.2
    m = 4
    z = y * IV.from_rat(1, 1 << m)
    z2 = z * z
    # cos(z) = sum_{j=0}^{25} (-1)^j z^{2j}/(2j)!
    # sin(z) = sum_{j=0}^{25} (-1)^j z^{2j+1}/(2j+1)!
    c = ONE
    s = z
    zp = ONE
    fact = 1
    N = 25
    for j in range(1, N + 1):
        zp = zp * z2
        fact *= (2 * j - 1) * (2 * j)
        term_c = zp * IV.from_rat(1, fact)
        term_s = (zp * z) * IV.from_rat(1, fact * (2 * j + 1))
        if j % 2 == 1:
            c = c - term_c
            s = s - term_s
        else:
            c = c + term_c
            s = s + term_s
    # Remainder bound: |z|^{2N+2}/(2N+2)!
    zmax = z.abs().hi
    rem_c = IV.from_rat(1, factorial(2 * N + 2))
    # since |z| < 1, |z|^{2N+2} < 1, even tighter: (1/4)^{52} << 10^{-30}, and 52! > 10^{67}
    c = c + IV(-rem_c.hi, rem_c.hi)
    s = s + IV(-rem_c.hi, rem_c.hi)
    for _ in range(m):
        c_new = c * c - s * s
        s_new = IV.from_int(2) * s * c
        c, s = c_new, s_new
    return c, s


def civ_exp(z: CIV) -> CIV:
    r = iv_exp(z.re)
    c, s = iv_cos_sin(z.im)
    return CIV(r * c, r * s)


# ---------------- Main Certificate Verification ----------------

def main():
    I_set = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
    f_nodes = [1, 3, 4, 7, 9, 12, 13, 16, 19, 21]
    L_nodes = [0] + f_nodes
    T0_nodes = [25, 27, 28, 31, 36, 37, 39, 40, 43, 45, 48, 49, 52, 55, 57]
    assert len(I_set) == 15 and len(f_nodes) == 10 and len(T0_nodes) == 15

    b = IV.from_int(3).sqrt() * IV.from_rat(1, 2)
    B_const = IV.from_rat(4, 3)
    h = IV.from_rat(17, 50)
    H = IV.from_rat(27, 50)
    eta = IV.from_rat(1, 5)
    kappa = PI * IV.from_rat(1, 36)

    # 1. Laurent coefficients P_0, ..., P_15 of P(s) = prod_{a in I} (2 - e^{-i*pi*a/18} X - e^{i*pi*a/18} X^{-1})
    poly = [CONE]  # represents degree 0
    for a in I_set:
        c, s = iv_cos_sin(PI * IV.from_rat(a, 18))
        # factor: (-e^{i*pi*a/18}) X^{-1} + 2 + (-e^{-i*pi*a/18}) X
        fac = [CIV(-c, -s), CIV(IV.from_int(2), ZERO), CIV(-c, s)]
        new_poly = [CZERO] * (len(poly) + 2)
        for i, p_val in enumerate(poly):
            for j, f_val in enumerate(fac):
                new_poly[i + j] = new_poly[i + j] + p_val * f_val
        poly = new_poly
    assert len(poly) == 31
    P_coeff = [poly[15 + j] for j in range(16)]

    # Verify P_0 is real and compute Q_n, D_n for all n in I_set
    t_freq = [IV.from_rat(j, 18) for j in range(16)]
    b_fold = [ONE if j == 0 else IV.from_int(2) for j in range(16)]

    Q_map = {}
    D_map = {}
    for n in I_set:
        q_sum = ZERO
        d_num = ZERO
        for j in range(16):
            ang = PI * t_freq[j] * IV.from_int(n)
            c, s = iv_cos_sin(ang)
            pj = P_coeff[j] * CIV(c, s)
            # (i * pi * t_j)^2 = -(pi * t_j)^2
            pt = PI * t_freq[j]
            pt2 = pt * pt
            q_sum = q_sum - pj.re * pt2
            # (i * pi * t_j)^3 = -i * (pi * t_j)^3 => Re(pj * (-i * pt^3)) = pj.im * pt^3
            d_num = d_num + pj.im * (pt2 * pt)
        Q_map[n] = q_sum
        D_map[n] = d_num / (IV.from_int(3) * q_sum)

    # Check Lemma 4.1(2): Q_n and D_n bounds
    for n in I_set:
        assert Q_map[n].lo > IV.from_rat(157, 1000).hi, f"Q_{n} too small"
        assert Q_map[n].hi < IV.from_int(40).lo, f"Q_{n} too large"
        assert D_map[n].abs().hi < IV.from_rat(283, 100).lo, f"|D_{n}| too large"
    for n in (16, 19, 21):
        assert Q_map[n].lo > IV.from_int(16).hi, f"Q_{n} <= 16"
    print("OK: Q_n and D_n bounds verified.")

    # Check gap midpoint bounds for P(s)/(s-m)^2
    V_col = [P_coeff[j].scale(b_fold[j]) for j in range(16)]
    I_ext = I_set + [36]
    mid_targets = [
        (165, 1000), (120, 1000), (54, 1000), (482, 1000), (656, 1000),
        (111, 100), (337, 1000), (313, 100), (926, 100), (819, 100),
        (1908, 100), (234, 100), (706, 1000), (680, 100), (141, 10),
    ]
    for idx in range(15):
        a0, a1 = I_ext[idx], I_ext[idx + 1]
        s_mid = IV.from_rat(a0 + a1, 2)
        val = ZERO
        for j in range(16):
            c, s = iv_cos_sin(PI * t_freq[j] * s_mid)
            val = val + (V_col[j] * CIV(c, s)).re
        ratio = IV.from_int(4) * val / IV.from_int((a1 - a0) ** 2)
        tgt = IV.from_rat(*mid_targets[idx])
        assert ratio.lo > tgt.hi, f"Midpoint {idx} failed: {ratio.to_float_str()} <= {tgt.to_float_str()}"
    print("OK: All 15 gap midpoint bounds verified.")

    # 2. Folded atomic matrices M (16 x 22 for c_n, d_n on L) and tail variation W (16 x 2)
    M_cols = []  # ordered (c_0, d_0, c_1, d_1, ..., c_21, d_21)
    for n in L_nodes:
        col_c = []
        col_d = []
        for j in range(16):
            sc = CZERO
            sd = CZERO
            for ell in range(j + 1, 16):
                ang = PI * (t_freq[ell] - t_freq[j]) * IV.from_int(n)
                c, s = iv_cos_sin(ang)
                term = P_coeff[ell] * CIV(c, s)
                sc = sc + term.scale(IV.from_int(ell - j))
                sd = sd + term
            mc = sc.scale(-IV.from_int(4) * kappa * kappa * b_fold[j])
            # i * kappa * b_j * (P_j + 2 * sd)
            inner_d = P_coeff[j] + sd.scale(IV.from_int(2))
            md = CIV(-inner_d.im, inner_d.re).scale(kappa * b_fold[j])
            col_c.append(mc)
            col_d.append(md)
        M_cols.append(col_c)
        M_cols.append(col_d)

    W_mat = [(ZERO, ZERO)]
    p18 = PI * IV.from_rat(1, 18)
    for j in range(1, 16):
        wc_j = ZERO
        wd_j = ZERO
        for ell in range(j, 16):
            ap = P_coeff[ell].abs()
            wc_j = wc_j + ap * IV.from_rat(2 * (ell - j) + 1, 2)
            wd_j = wd_j + ap
        W_mat.append((IV.from_int(2) * p18 * p18 * wc_j, IV.from_int(2) * p18 * wd_j))

    W_norm = max(
        sum((W_mat[j][0] for j in range(16)), ZERO).hi,
        sum((W_mat[j][1] for j in range(16)), ZERO).hi,
    )
    assert W_norm < IV.from_int(119).lo, f"||W|| >= 119"
    print(f"OK: ||W|| <= {W_norm / SCALE:.6f} < 119.")

    # 3. Fourier waves X_k, lambda_k, zeta_{k,v} at t_j
    def wave_data(k: IV, v: IV, t: IV):
        denom = k * k + t * t
        Xk = B_const / denom
        lam = CIV(k / (b * denom), t / (b * denom))
        zeta = CIV(-t * Xk, k * Xk - v)
        return Xk, lam, zeta

    def R_op_col(n: int, k: IV, v: IV, col_S):
        """Returns (row_c, row_d) of R_{k,v}(n) S."""
        res_c = ZERO
        res_d = ZERO
        inv_Q = Q_map[n].inv()
        Dn = D_map[n]
        for j in range(16):
            _, lam, zeta = wave_data(k, v, t_freq[j])
            # i * pi * zeta * n = (-pi * Im(zeta) * n) + i * (pi * Re(zeta) * n)
            i_pi_zeta = CIV(-PI * zeta.im, PI * zeta.re)
            phase = civ_exp(i_pi_zeta.scale(IV.from_int(n)))
            base = lam * phase * col_S[j]
            res_c = res_c - base.re
            # (Dn - i * pi * zeta) * base
            fac_d = CIV(Dn - i_pi_zeta.re, -i_pi_zeta.im)
            res_d = res_d + (fac_d * base).re
        return res_c * inv_Q, res_d * inv_Q

    # Build R0 (20 x 3) and R (20 x 20)
    R0 = [[ZERO] * 3 for _ in range(20)]
    R = [[ZERO] * 20 for _ in range(20)]
    for row_idx, n in enumerate(f_nodes):
        # Fixed columns: c_0, d_0 (k=H), C (V_col, k=h)
        for c_idx, (col_S, k_val) in enumerate([(M_cols[0], H), (M_cols[1], H), (V_col, h)]):
            rc, rd = R_op_col(n, k_val, H, col_S)
            R0[2 * row_idx][c_idx] = rc
            R0[2 * row_idx + 1][c_idx] = rd
        # Finite columns: M_cols[2..21] (k=H)
        for col_idx in range(20):
            rc, rd = R_op_col(n, H, H, M_cols[2 + col_idx])
            R[2 * row_idx][col_idx] = rc
            R[2 * row_idx + 1][col_idx] = rd

    # 4. Invert I - R and I + R via diagonal-order Gauss-Jordan
    def invert_gj(mat):
        m = len(mat)
        aug = [mat[i][:] + [ONE if i == j else ZERO for j in range(m)] for i in range(m)]
        piv_min = IV.from_int(100)
        piv_max = ZERO
        for k in range(m):
            piv = aug[k][k]
            pa = piv.abs()
            assert pa.lo > 0, f"Pivot {k} contains 0"
            piv_min = piv_min.min_with(pa)
            piv_max = piv_max.max_with(pa)
            inv_p = piv.inv()
            for j in range(k, 2 * m):
                aug[k][j] = aug[k][j] * inv_p
            for i in range(m):
                if i == k:
                    continue
                fac = aug[i][k]
                for j in range(k, 2 * m):
                    aug[i][j] = aug[i][j] - fac * aug[k][j]
        inv_mat = [aug[i][m:] for i in range(m)]
        # Max abs column sum
        col_max = ZERO
        for j in range(m):
            csum = sum((inv_mat[i][j].abs() for i in range(m)), ZERO)
            col_max = col_max.max_with(csum)
        return inv_mat, col_max, piv_min, piv_max

    I_minus_R = [[(ONE if i == j else ZERO) - R[i][j] for j in range(20)] for i in range(20)]
    I_plus_R = [[(ONE if i == j else ZERO) + R[i][j] for j in range(20)] for i in range(20)]
    inv_ImR, norm_ImR, pmin1, pmax1 = invert_gj(I_minus_R)
    inv_IpR, norm_IpR, pmin2, pmax2 = invert_gj(I_plus_R)
    assert pmin1.lo > IV.from_rat(12, 100).hi and pmin2.lo > IV.from_rat(12, 100).hi
    assert pmax1.hi < IV.from_rat(174, 100).lo and pmax2.hi < IV.from_rat(174, 100).lo
    assert norm_ImR.hi < IV.from_rat(1616, 100).lo
    assert norm_IpR.hi < IV.from_rat(389, 100).lo
    print(f"OK: ||(I-R)^-1|| <= {norm_ImR.hi/SCALE:.6f} < 16.16, ||(I+R)^-1|| <= {norm_IpR.hi/SCALE:.6f} < 3.89.")

    # 5. Polytope E and A1, A2 coefficient matrices (23 x 8)
    Z = IV.from_rat(391, 1000)
    W_star = IV.from_rat(61, 10000)
    Delta_star = IV.from_rat(18, 100000)
    U_star = IV.from_rat(48, 100000)
    P_star = IV.from_rat(3, 10000000)

    # Verify polytope enclosure for alpha >= 1
    z_max_actual = (PI * (b.inv() - h)).inv()
    assert z_max_actual.hi < Z.lo
    assert iv_exp(-IV.from_int(2) / Z).hi < W_star.lo
    assert iv_exp(-IV.from_int(3) / Z).hi < U_star.lo
    assert iv_exp(-IV.from_int(6) / Z).hi < P_star.lo
    # Max of (Z - z) e^{-2/z} at z = sqrt(1 + 2Z) - 1
    z_crit = (ONE + IV.from_int(2) * Z).sqrt() - ONE
    delta_max = (Z - z_crit) * iv_exp(-IV.from_int(2) / z_crit)
    assert delta_max.hi < IV.from_rat(15, 100000).lo < Delta_star.lo
    print("OK: Polytope E encloses all alpha >= 1 Gaussian data.")

    # Build Y_f (20 x 8) and gamma_1, gamma_2 (3 x 8)
    Yf = [[ZERO] * 8 for _ in range(20)]
    for pos, n in enumerate([1, 3, 4, 7]):
        fac = (Q_map[1] / Q_map[n]) * iv_exp(PI * eta * IV.from_int(n))
        # col 2*pos (e_{2j-1}), col 2*pos+1 (e_{2j})
        Yf[2 * pos][2 * pos] = fac
        Yf[2 * pos + 1][2 * pos] = fac * (PI * eta - D_map[n])
        Yf[2 * pos + 1][2 * pos + 1] = -fac

    gamma1 = [[ZERO] * 8 for _ in range(3)]
    gamma2 = [[ZERO] * 8 for _ in range(3)]
    gamma1[0][1] = IV.from_rat(11, 25)
    gamma2[0][1] = IV.from_rat(11, 25)
    gamma1[2][1] = IV.from_rat(-3, 500)
    gamma2[2][1] = IV.from_rat(3, 500)

    def matmul(A, B):
        r, m, c = len(A), len(B), len(B[0])
        out = [[ZERO] * c for _ in range(r)]
        for i in range(r):
            for j in range(c):
                s = ZERO
                for k in range(m):
                    s = s + A[i][k] * B[k][j]
                out[i][j] = s
        return out

    g_plus = [[gamma2[i][j] + gamma1[i][j] for j in range(8)] for i in range(3)]
    g_minus = [[gamma2[i][j] - gamma1[i][j] for j in range(8)] for i in range(3)]
    R0_gp = matmul(R0, g_plus)
    R0_gm = matmul(R0, g_minus)
    rhs_plus = [[Yf[i][j] + R0_gp[i][j] for j in range(8)] for i in range(20)]
    rhs_minus = [[Yf[i][j] + R0_gm[i][j] for j in range(8)] for i in range(20)]
    U_plus = matmul(inv_ImR, rhs_plus)
    U_minus = matmul(inv_IpR, rhs_minus)

    A1_f = [[(U_plus[i][j] + U_minus[i][j]) * IV.from_rat(1, 2) for j in range(8)] for i in range(20)]
    A2_f = [[(U_plus[i][j] - U_minus[i][j]) * IV.from_rat(1, 2) for j in range(8)] for i in range(20)]

    # Full 23 x 8 matrices: rows (c_0, d_0), then 20 rows of f, then C
    A1 = [gamma1[0], gamma1[1]] + A1_f + [gamma1[2]]
    A2 = [gamma2[0], gamma2[1]] + A2_f + [gamma2[2]]

    # Bound sup_{e in E} ||A_i e||_1
    e_abs_tail = [IV.from_rat(24, 10000), W_star, Z * U_star, U_star, P_star, P_star]
    def bound_A_norm(A_mat):
        norm_z0 = sum((A_mat[i][1].abs() for i in range(23)), ZERO)
        norm_zZ = sum(((A_mat[i][1] + Z * A_mat[i][0]).abs() for i in range(23)), ZERO)
        base = norm_z0.max_with(norm_zZ)
        for col_idx, bnd in enumerate(e_abs_tail, start=2):
            csum = sum((A_mat[i][col_idx].abs() for i in range(23)), ZERO)
            base = base + csum * bnd
        return base

    nA1 = bound_A_norm(A1)
    nA2 = bound_A_norm(A2)
    assert nA1.hi < IV.from_rat(258, 100).lo
    assert nA2.hi < IV.from_rat(280, 100).lo
    print(f"OK: sup ||A1 e|| <= {nA1.hi/SCALE:.6f} < 2.58, sup ||A2 e|| <= {nA2.hi/SCALE:.6f} < 2.80.")

    # 6. Jet envelopes (Lemma 4.1(3))
    def env_params(k: IV, v: IV, t: IV):
        Xk = B_const / (k * k + t * t)
        ell = Xk.sqrt()
        da = PI * (t * t + (k - h) * (k - h)).sqrt()
        db = PI * (v * v + (B_const - IV.from_int(2) * k * v) * Xk).sqrt()
        Ea = PI * (k - h)
        Eb = PI * (k * Xk - v)
        return ell, da, db, Ea, Eb

    def jet_env_sum(nodes, k: IV, v: IV, S_cols, periodic_tail: bool):
        row = [ZERO] * 16
        for j in range(16):
            ell, _, db, _, Eb = env_params(k, v, t_freq[j])
            s = ZERO
            for n in nodes:
                n_mod = n % 36
                s = s + (ONE + D_map[n_mod].abs() + db) * ell * iv_exp(-Eb * IV.from_int(n)) / Q_map[n_mod]
            if periodic_tail:
                s = s / (ONE - iv_exp(-IV.from_int(36) * Eb))
            row[j] = s
        best = ZERO
        for col in S_cols:
            val = sum((row[j] * col[j] for j in range(16)), ZERO)
            best = best.max_with(val)
        return best

    W_cols = [[W_mat[j][0] for j in range(16)], [W_mat[j][1] for j in range(16)]]
    M_abs_cols = [[col[j].abs() for j in range(16)] for col in M_cols]
    V_abs_cols = [[V_col[j].abs() for j in range(16)]]

    psi_fW = jet_env_sum(f_nodes, h, H, W_cols, False)
    psi_TM = jet_env_sum(T0_nodes, H, h, M_abs_cols, True)
    psi_TW = jet_env_sum(T0_nodes, h, h, W_cols, True)
    psi_TV = jet_env_sum(T0_nodes, h, h, V_abs_cols, True)
    rep_bnd = (ONE + PI * eta) / (iv_exp(IV.from_int(36) * PI * eta) - ONE)
    assert psi_fW.hi < IV.from_int(335).lo
    assert psi_TM.hi < IV.from_rat(7, 10**15).lo
    assert psi_TW.hi < IV.from_rat(23, 10**9).lo
    assert psi_TV.hi < IV.from_rat(127, 10**9).lo
    assert rep_bnd.hi < IV.from_rat(25, 10**11).lo
    print(f"OK: Jet envelopes verified (fW<{psi_fW.hi/SCALE:.1f}, TM<{psi_TM.hi/SCALE:.2e}, TW<{psi_TW.hi/SCALE:.2e}, TV<{psi_TV.hi/SCALE:.2e}, rep<{rep_bnd.hi/SCALE:.2e}).")

    # Omitted target envelopes
    om_f = ZERO
    for n in [9, 12, 13, 16, 19, 21]:
        om_f = om_f + (Q_map[1] / Q_map[n]) * (ONE + Z + Z * (PI * eta - D_map[n]).abs()) * iv_exp(PI * eta * IV.from_int(n) + IV.from_int(1 - n) / Z)
    om_T = ZERO
    for n in T0_nodes:
        n_mod = n % 36
        om_T = om_T + (Q_map[1] / Q_map[n_mod]) * (ONE + Z + Z * D_map[n_mod].abs()) * iv_exp(IV.from_int(1 - n) / Z)
    om_T = om_T / (ONE - iv_exp(-IV.from_int(36) / Z))
    assert om_f.hi < IV.from_rat(81, 10**9).lo
    assert om_T.hi < IV.from_rat(92, 10**30).lo
    print(f"OK: Omitted targets verified (f<{om_f.hi/SCALE:.2e}, T<{om_T.hi/SCALE:.2e}).")

    # 7. Curvature envelopes (Lemma 4.1(4))
    s_pts = [ZERO, ONE, IV.from_int(2), IV.from_rat(29, 2), IV.from_int(23)]
    L_lim = [IV.from_int(1498), IV.from_rat(451, 10), IV.from_rat(138, 10), IV.from_rat(458, 100000), IV.from_rat(22, 1000000)]
    C_lim = [IV.from_int(13530), IV.from_int(151), IV.from_int(31), IV.from_rat(122, 100000), IV.from_rat(4, 1000000)]
    T_lim = [IV.from_int(26500), IV.from_int(1160), IV.from_int(800), IV.from_int(800), IV.from_int(800)]
    for idx, s0 in enumerate(s_pts):
        row_a, row_b = [], []
        row_cb = []
        for j in range(16):
            ell, da, db, Ea, Eb = env_params(H, h, t_freq[j])
            row_a.append(da * da * iv_exp(-s0 * Ea))
            row_b.append(db * db * ell * iv_exp(-s0 * Eb))
            ell_h, _, db_h, _, Eb_h = env_params(h, h, t_freq[j])
            row_cb.append(db_h * db_h * ell_h * iv_exp(-s0 * Eb_h))
        val_L = (
            max((sum((row_a[j] * col[j] for j in range(16)), ZERO) for col in M_abs_cols), key=lambda x: x.hi)
            + max((sum((row_b[j] * col[j] for j in range(16)), ZERO) for col in M_abs_cols), key=lambda x: x.hi)
        ) * IV.from_rat(1, 2)
        val_C = sum((row_cb[j] * V_abs_cols[0][j] for j in range(16)), ZERO) * IV.from_rat(1, 2)
        t_star = ZERO if idx == 0 else IV.from_rat(5, 6)
        ell_t, _, db_t, _, Eb_t = env_params(h, h, t_star)
        _, da_56, _, _, _ = env_params(h, h, IV.from_rat(5, 6))
        val_T = IV.from_int(60) * (da_56 * da_56 + db_t * db_t * ell_t * iv_exp(-s0 * Eb_t))
        assert val_L.hi < L_lim[idx].lo
        assert val_C.hi < C_lim[idx].lo
        assert val_T.hi < T_lim[idx].lo
    print("OK: Curvature envelopes verified at all 5 thresholds.")

    # 8. Divided Taylor remainders and 659 Bernstein positivity rows (Lemma 4.1(4)-(5))
    cells = [
        (1, IV.from_int(-1)), (1, IV.from_int(1)),
        (3, IV.from_int(-1)), (3, IV.from_rat(1, 2)),
        (4, IV.from_rat(-1, 2)), (4, IV.from_rat(3, 2)),
        (7, IV.from_rat(-3, 2)), (7, IV.from_int(1)),
        (9, IV.from_int(-1)), (9, IV.from_rat(3, 2)),
        (12, IV.from_rat(-3, 2)), (12, IV.from_rat(1, 2)),
        (13, IV.from_rat(-1, 2)), (13, IV.from_rat(3, 2)),
    ]

    # Precompute wa, wb, lam for (H, M) and (h, V)
    def build_wave_specs(k: IV):
        specs = []
        for j in range(16):
            _, lam, zeta = wave_data(k, h, t_freq[j])
            wa = CIV(-PI * (k - h), PI * t_freq[j])
            wb = CIV(-PI * zeta.im, PI * zeta.re)
            specs.append((wa, wb, lam))
        return specs

    specs_H = build_wave_specs(H)
    specs_h = build_wave_specs(h)

    # Precompute M * A_i[0:22] and V * A_i[22:23] (16 x 8 complex matrices)
    def spectral_lin(S_cols, A_rows):
        out = [[CZERO] * 8 for _ in range(16)]
        for j in range(16):
            for c_idx in range(8):
                s = CZERO
                for k_idx in range(len(S_cols)):
                    s = s + S_cols[k_idx][j].scale(A_rows[k_idx][c_idx])
                out[j][c_idx] = s
        return out

    MA1 = spectral_lin(M_cols, A1[:22])
    MA2 = spectral_lin(M_cols, A2[:22])
    VA1 = spectral_lin([V_col], [A1[22]])
    VA2 = spectral_lin([V_col], [A2[22]])

    def poly_min_on_E(row):
        # row = [b, c, l, d, k, j, n, r]
        b0, c0, l0, d0, k0, j0, n0, r0 = row
        val = (
            c0
            + Z * b0.min_with(ZERO)
            + W_star * (d0 + Z * l0).min_with(ZERO)
            + Delta_star * (-l0).min_with(ZERO)
            + U_star * ZERO.min_with(j0).min_with(j0 + Z * k0)
            + P_star * (n0.min_with(ZERO) + r0.min_with(ZERO))
        )
        return val

    def bernstein_min_E(power_rows, deg):
        # power_rows: list of length deg+1, each an 8-vector of IV
        bmin = IV.from_int(10**9)
        for i in range(deg + 1):
            # b_i = sum_{r=0}^i C(i,r)/C(deg,r) * power_rows[r]
            brow = [ZERO] * 8
            for r in range(i + 1):
                coeff = IV.from_rat(comb(i, r), comb(deg, r))
                for col in range(8):
                    brow[col] = brow[col] + power_rows[r][col] * coeff
            mval = poly_min_on_E(brow)
            bmin = bmin.min_with(mval)
        return bmin

    # Taylor remainder + ordinary tests
    ord_targets = {
        (1, -1): (IV.from_rat(174, 1000), IV.from_rat(57, 1000)),
        (1, 1): (IV.from_rat(11, 1000), None),
        (3, -1): (IV.from_rat(97, 100000), IV.from_rat(55, 100000)),
        (3, 1): (IV.from_rat(97, 100000), IV.from_rat(55, 100000)),
        (4, -1): (IV.from_rat(97, 100000), IV.from_rat(47, 100000)),
        (4, 1): (IV.from_rat(97, 100000), IV.from_rat(47, 100000)),
        (7, -1): (IV.from_rat(28, 10000), IV.from_rat(28, 10000)),
        (7, 1): (IV.from_rat(28, 10000), IV.from_rat(28, 10000)),
        (9, -1): (IV.from_rat(39, 10000), IV.from_rat(39, 10000)),
        (9, 1): (IV.from_rat(39, 10000), IV.from_rat(39, 10000)),
        (12, -1): (IV.from_rat(20, 10000), IV.from_rat(20, 10000)),
        (12, 1): (IV.from_rat(20, 10000), IV.from_rat(20, 10000)),
        (13, -1): (IV.from_rat(20, 10000), IV.from_rat(20, 10000)),
        (13, 1): (IV.from_rat(20, 10000), IV.from_rat(20, 10000)),
    }

    fact23 = IV.from_int(factorial(23))
    inv24 = IV.from_rat(1, 24)

    exc_T1 = None
    for m, y in cells:
        y_abs = y.abs()
        # Check Taylor remainder envelope
        def E_my(k: IV, S_abs):
            ga, gb = [], []
            for j in range(16):
                ell, da, db, Ea, Eb = env_params(k, h, t_freq[j])
                # da^2 * (|y|*da)^21 / 23! * e^{-m*Ea} / (1 - |y|*da/24)
                p_a = ONE
                p_b = ONE
                ya, yb = y_abs * da, y_abs * db
                for _ in range(21):
                    p_a = p_a * ya
                    p_b = p_b * yb
                denom_a = ONE - ya * inv24
                denom_b = ONE - yb * inv24
                assert denom_a.lo > 0 and denom_b.lo > 0
                ga.append(da * da * p_a * iv_exp(-IV.from_int(m) * Ea) / (fact23 * denom_a))
                gb.append(ell * db * db * p_b * iv_exp(-IV.from_int(m) * Eb) / (fact23 * denom_b))
            ma = max((sum((ga[j] * col[j] for j in range(16)), ZERO) for col in S_abs), key=lambda x: x.hi)
            mb = max((sum((gb[j] * col[j] for j in range(16)), ZERO) for col in S_abs), key=lambda x: x.hi)
            return ma + mb

        trem = IV.from_int(3) * E_my(H, M_abs_cols) + IV.from_rat(6, 1000) * E_my(h, V_abs_cols)
        tlim = IV.from_rat(161, 100000) if m == 1 else IV.from_rat(75, 10000000)
        assert trem.hi < tlim.lo, f"Taylor rem failed at m={m}, y={y.to_float_str()}"

        # Build degree-20 power rows for T1 and T2
        T1_rows = [[ZERO] * 8 for _ in range(21)]
        T2_rows = [[ZERO] * 8 for _ in range(21)]
        for specs, SA1, SA2 in [(specs_H, MA1, MA2), (specs_h, VA1, VA2)]:
            for j in range(16):
                wa, wb, lam = specs[j]
                a_r = wa * wa * civ_exp(wa.scale(IV.from_int(m))) * CIV(IV.from_rat(1, 2), ZERO)
                b_r = wb * wb * civ_exp(wb.scale(IV.from_int(m))) * lam * CIV(IV.from_rat(1, 2), ZERO)
                for r in range(21):
                    for col in range(8):
                        T1_rows[r][col] = T1_rows[r][col] + (a_r * SA1[j][col] + b_r * SA2[j][col]).re
                        T2_rows[r][col] = T2_rows[r][col] + (a_r * SA2[j][col] + b_r * SA1[j][col]).re
                    if r < 20:
                        step_a = wa.scale(y * IV.from_rat(1, r + 3))
                        step_b = wb.scale(y * IV.from_rat(1, r + 3))
                        a_r = a_r * step_a
                        b_r = b_r * step_b

        sign_y = 1 if y.lo > 0 else -1
        tgt2, tgt1 = ord_targets[(m, sign_y)]
        min2 = bernstein_min_E(T2_rows, 20)
        assert min2.lo > tgt2.hi, f"T2 failed at ({m},{sign_y}): {min2.to_float_str()}"

        if tgt1 is not None:
            negT1 = [[-T1_rows[r][col] for col in range(8)] for r in range(21)]
            if (m, sign_y) == (1, -1):
                negT1[0][1] = negT1[0][1] + Q_map[1] / (IV.from_int(2) * Z)
            elif m == 3:
                negT1[0][3] = negT1[0][3] + IV.from_rat(4, 5) * Q_map[1]
            min1 = bernstein_min_E(negT1, 20)
            assert min1.lo > tgt1.hi, f"Side 1 failed at ({m},{sign_y}): {min1.to_float_str()}"
        else:
            exc_T1 = T1_rows

    print("OK: All 14 Taylor remainders and 27 ordinary degree-20 Bernstein tests verified.")

    # 9. Four exceptional degree-22 Bernstein tests at m = 1, y = 1 (29)
    # A(v) = -T1|_{z=0}, D(v) = -T1|_{z=Z}
    A_poly = [[ZERO] * 8 for _ in range(23)]
    D_poly = [[ZERO] * 8 for _ in range(23)]
    for r in range(21):
        for col in range(8):
            if col == 0:
                continue
            A_poly[r][col] = -exc_T1[r][col]
            D_poly[r][col] = -exc_T1[r][col]
        # At z = Z, add Z * (-exc_T1[r][0]) to column 1 (constant column e_2 = 1)
        D_poly[r][1] = D_poly[r][1] - Z * exc_T1[r][0]

    def shift_poly(P, sh, mult=ONE):
        out = [[ZERO] * 8 for _ in range(23)]
        for r in range(23 - sh):
            for col in range(8):
                out[r + sh][col] = P[r][col] * mult
        return out

    def add_polys(*polys):
        out = [[ZERO] * 8 for _ in range(23)]
        for P in polys:
            for r in range(23):
                for col in range(8):
                    out[r][col] = out[r][col] + P[r][col]
        return out

    def const_lin_poly(c0, c1):
        out = [[ZERO] * 8 for _ in range(23)]
        out[0][1] = c0
        out[1][1] = c1
        return out

    # B0 = v^2, B1 = v^2 + 2Zv, B2 = v^2 + 4Zv + 6Z^2
    def mul_B0(P): return shift_poly(P, 2)
    def mul_B1(P): return add_polys(shift_poly(P, 2), shift_poly(P, 1, IV.from_int(2) * Z))
    def mul_B2(P): return add_polys(shift_poly(P, 2), shift_poly(P, 1, IV.from_int(4) * Z), shift_poly(P, 0, IV.from_int(6) * Z * Z))

    Q1 = Q_map[1]
    inv3 = IV.from_rat(1, 3)
    exc_tests = [
        (add_polys(const_lin_poly(Q1, ZERO), shift_poly(A_poly, 1)), IV.from_rat(46, 1000)),
        (add_polys(const_lin_poly(Q1 * Z, Q1), shift_poly(add_polys(mul_B1(A_poly), mul_B1(A_poly), mul_B0(D_poly)), 0, inv3)), IV.from_rat(56, 1000)),
        (add_polys(const_lin_poly(IV.from_int(2) * Q1 * Z, Q1), shift_poly(add_polys(mul_B2(A_poly), mul_B1(D_poly), mul_B1(D_poly)), 0, inv3)), IV.from_rat(24, 1000)),
        (add_polys(const_lin_poly(IV.from_int(3) * Q1 * Z, Q1), mul_B2(D_poly)), IV.from_rat(27, 1000)),
    ]
    for idx, (poly_rows, tgt) in enumerate(exc_tests):
        mval = bernstein_min_E(poly_rows, 22)
        assert mval.lo > tgt.hi, f"Exceptional test {idx} failed: {mval.to_float_str()}"
    print("OK: All 4 exceptional degree-22 Bernstein tests verified.")
    print("ALL FINITE CERTIFICATE INEQUALITIES VERIFIED WITH 100% EXACT INTEGER INTERVAL ARITHMETIC.")


if __name__ == "__main__":
    main()
