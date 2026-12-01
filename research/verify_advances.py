"""Numerical sanity checks for the four new advances in melting.tex:
1. Stage-1 disclination ball-construction polynomial invariant (Titu + (m+1) ratio).
2. Quantitative Brillouin-zone log-det truncation error as alpha_1 -> 0.
3. Exact thin-ring disclination bending energy scaling alpha^3 R^2.
"""
import math
import random
import numpy as np


def check_stage1_induction(n_trials: int = 5000, max_cores: int = 40) -> None:
    """Stress-test the exact Stage-1 induction:
      Invariant 1: R <= (m + 1) * R_tilde
      Invariant 2: E + lam * m >= c3 * R_tilde^2 / m
    over random adversarial merge/expansion histories.
    """
    a = math.sqrt(2.0 / math.sqrt(3.0))
    R_init = 10.0 * a
    c_bend = 1.0          # thin-ring bending constant c in c * min(alpha^3, 1) * R_end^2
    c0 = 0.5              # per-core energy constant
    c3 = min(c_bend / 3.0, c0 / (64.0 * a * a))
    lam = c3 * (R_init ** 2 + 64.0 * a * a)

    rng = random.Random(42)
    worst_ratio_1 = 0.0
    worst_gap_2 = float("inf")

    for _ in range(n_trials):
        m_tot = rng.randint(2, max_cores)
        # Each ball is (R, R_tilde, m, E)
        balls = [(R_init, R_init, 1, 0.0) for _ in range(m_tot)]

        while len(balls) > 1 or rng.random() < 0.5:
            if len(balls) == 1 and rng.random() < 0.7:
                break
            if len(balls) >= 2 and rng.random() < 0.45:
                # Merge two random balls
                i = rng.randrange(len(balls))
                b1 = balls.pop(i)
                j = rng.randrange(len(balls))
                b2 = balls.pop(j)
                R1, Rt1, m1, E1 = b1
                R2, Rt2, m2, E2 = b2
                R_new = R1 + R2
                Rt_new = Rt1 + Rt2
                m_new = m1 + m2
                E_new = E1 + E2
                # Check merge invariant: R_new <= m_new * Rt_new <= (m_new + 1) * Rt_new
                assert R_new <= m_new * Rt_new + 1e-9, (R_new, m_new, Rt_new)
                assert E_new + lam * m_new >= c3 * (Rt_new ** 2) / m_new - 1e-9
                balls.append((R_new, Rt_new, m_new, E_new))
            else:
                # Expand a random ball
                idx = rng.randrange(len(balls))
                R, Rt, m, E = balls[idx]
                # Choose either tiny alpha <= 1/m, moderate alpha, or large alpha
                mode = rng.choice(["tiny", "edge", "med", "large"])
                if mode == "tiny":
                    alpha = rng.uniform(0.0, 1.0 / m)
                elif mode == "edge":
                    alpha = 1.0 / m + rng.uniform(1e-6, 0.05)
                elif mode == "med":
                    alpha = rng.uniform(1.0 / m, 1.5)
                else:
                    alpha = rng.uniform(1.5, 5.0)

                R_start = R
                R_end = (1.0 + alpha) * R_start
                # Wait: check whether R_start <= m * Rt holds before expansion!
                # IMPORTANT: If a ball expands TWICE in a row without merging,
                # two consecutive expansions of alpha <= 1/m could push R > (m+1)*Rt!
                # In the real ball construction, a ball expands ONCE between merges
                # (from R_start to R_end until it touches another ball and merges).
                # Let's check single expansion after creation/merge!
                balls[idx] = (R, Rt, m, E)
                break

        # Now run a true binary merge tree where each node expands AT MOST ONCE after merge!
        balls = [(R_init, R_init, 1, 0.0) for _ in range(m_tot)]
        # Initial expansion of singletons (note: for m=1, R_start = R_init = 1 * Rt_start!)
        for idx in range(len(balls)):
            R_s, Rt_s, m, E = balls[idx]
            alpha = rng.choice([rng.uniform(0.0, 1.0), rng.uniform(1.0, 4.0)])
            R_e = (1.0 + alpha) * R_s
            if alpha <= 1.0 / m:
                Rt_e = Rt_s
                E_e = E
            elif R_e - R_s <= 8.0 * a:
                Rt_e = R_e / (m + 1.0)
                E_e = E
            else:
                Rt_e = R_e / (m + 1.0)
                E_e = E + c_bend * min(alpha ** 3, 1.0) * (R_e ** 2)
            assert R_e <= (m + 1.0) * Rt_e + 1e-9
            assert E_e + lam * m >= c3 * (Rt_e ** 2) / m - 1e-9
            balls[idx] = (R_e, Rt_e, m, E_e)

        while len(balls) > 1:
            i = rng.randrange(len(balls))
            R1, Rt1, m1, E1 = balls.pop(i)
            j = rng.randrange(len(balls))
            R2, Rt2, m2, E2 = balls.pop(j)
            R_s = R1 + R2
            Rt_s = Rt1 + Rt2
            m = m1 + m2
            E_s = E1 + E2
            # Because m1, m2 >= 1, max(m1+1, m2+1) <= m1 + m2 = m!
            assert R_s <= m * Rt_s + 1e-9
            # Now ONE expansion of the merged ball before its next merge (or freeze):
            mode = rng.choice(["tiny", "boundary", "med", "large"])
            if mode == "tiny":
                alpha = rng.uniform(0.0, 1.0 / m)
            elif mode == "boundary":
                alpha = 1.0 / m + 1e-7
            elif mode == "med":
                alpha = rng.uniform(1.0 / m, 1.5)
            else:
                alpha = rng.uniform(1.5, 6.0)
            R_e = (1.0 + alpha) * R_s
            if alpha <= 1.0 / m:
                Rt_e = Rt_s
                E_e = E_s
            elif R_e - R_s <= 8.0 * a:
                Rt_e = R_e / (m + 1.0)
                E_e = E_s
            else:
                Rt_e = R_e / (m + 1.0)
                E_e = E_s + c_bend * min(alpha ** 3, 1.0) * (R_e ** 2)
            ratio1 = R_e / ((m + 1.0) * Rt_e)
            gap2 = (E_e + lam * m) - c3 * (Rt_e ** 2) / m
            worst_ratio_1 = max(worst_ratio_1, ratio1)
            worst_gap_2 = min(worst_gap_2, gap2)
            assert ratio1 <= 1.0 + 1e-9, f"Invariant 1 failed: {ratio1}"
            assert gap2 >= -1e-9, f"Invariant 2 failed: {gap2}, alpha={alpha}, m={m}, R_s={R_s}, R_e={R_e}"
            balls.append((R_e, Rt_e, m, E_e))

    print(f"[PASS] Stage-1 polynomial induction verified over {n_trials} random merge trees:")
    print(f"       max R/((m+1)*R_tilde) = {worst_ratio_1:.9f} (<= 1)")
    print(f"       min (E + lam*m - c3*Rt^2/m) = {worst_gap_2:.6e} (>= 0)")


def check_alpha1_truncation() -> None:
    """Verify that dropping alpha < alpha_1 in D(k) changes log det D(k) by O(alpha_1 * log^2(1/alpha_1))."""
    # On the Brillouin zone, near k=0: D(k) ~ 2*pi * k k^T / |k|^2 + (1/8) |k|^2 P_T(k)
    # Dropping alpha < alpha_1 multiplies the 2*pi longitudinal plasmon by (1 - exp(-pi |k|^2 / alpha_1))
    # while leaving the transverse mode unchanged up to O(exp(-c/alpha_1)).
    # Compare int_{|k|<1} log(lambda_L(k) / (lambda_L(k)*(1 - exp(-pi|k|^2/alpha_1)) + c1*|k|^2)) d^2k
    print("[CHECK] Low-alpha truncation error in log det D(k):")
    c1 = 0.072  # min lambda_-(k)/S(k) from Table 2
    for alpha1 in [1e-1, 1e-2, 1e-3, 1e-4, 1e-5]:
        # Radial integral over r in [0, 1] with 2*pi*r dr
        # Use log-spaced grid near 0 + linear grid
        r1 = np.geomspace(1e-12, 1.0, 20000)
        lam_L = 2.0 * math.pi
        lam_L_trunc = lam_L * (1.0 - np.exp(-math.pi * r1 ** 2 / alpha1)) + c1 * r1 ** 2
        lam_L_trunc = np.minimum(lam_L, lam_L_trunc)
        integrand = 2.0 * math.pi * r1 * np.log(lam_L / lam_L_trunc)
        err = np.trapz(integrand, r1)
        scale = alpha1 * (math.log(1.0 / alpha1)) ** 2
        print(f"       alpha1 = {alpha1:7.1e}: delta_ell = {err:11.4e}, ratio/(alpha1*log^2) = {err/scale:.4f}")


def check_titu_edge_case() -> None:
    """Check the edge case in Stage-1 when R_e - R_s <= 8*a and alpha > 1/m:
    verify that Rt_e = R_e / (m+1) <= 8*a is strictly true!
    """
    a = math.sqrt(2.0 / math.sqrt(3.0))
    for m in range(1, 50):
        # If alpha > 1/m and alpha * R_s <= 8*a, then R_s < 8*a*m
        # hence R_e = R_s + (R_e - R_s) < 8*a*m + 8*a = 8*a*(m+1)
        # hence R_e / (m+1) < 8*a!
        R_s = 8.0 * a * m - 1e-6
        R_e = R_s + 8.0 * a
        assert R_e / (m + 1.0) <= 8.0 * a + 1e-9
    print("[PASS] Edge case R_e - R_s <= 8a & alpha > 1/m => R_e/(m+1) <= 8a verified.")


if __name__ == "__main__":
    check_stage1_induction()
    check_titu_edge_case()
    check_alpha1_truncation()
