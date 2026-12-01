"""Verify the exact nonlinear plasmon-gauge identity for the 2DOCP crystal:
1. Check exact coefficient of the singular cubic TTL term W_3^sing(v_T, v_T, v_L)
   against pi * int (div v_L) (-Delta)^{-1} det(D v_T) (i.e. 2*pi * int det(D^2 psi) * phi).
2. Check exact cancellation of the delta^4 R^4 spurious plasmon energy under the
   Jacobian-1 triangular gauge shift v_L -> v_L + nabla (-Delta)^{-1} det(D v_T)
   for an exact area-preserving tapered rotation of B_R!
"""
import math
import numpy as np


def check_cubic_ttl_identity() -> None:
    """Compare R_3^sing(v) directly against the nonlinear plasmon cross-term
    on random smooth fields v = nabla^perp psi + nabla phi on a periodic grid.
    """
    N = 32
    L = 2.0 * math.pi
    x = np.linspace(0, L, N, endpoint=False)
    X, Y = np.meshgrid(x, x, indexing="ij")

    rng = np.random.default_rng(123)
    # Build smooth real bandlimited psi and phi (modes |k| <= 4)
    k1d = np.fft.fftfreq(N, d=1.0 / N)  # integer frequencies
    KX, KY = np.meshgrid(k1d, k1d, indexing="ij")
    K2 = KX ** 2 + KY ** 2
    K_complex = KX + 1j * KY

    psi_hat = np.zeros((N, N), dtype=complex)
    phi_hat = np.zeros((N, N), dtype=complex)
    for ix in range(N):
        for iy in range(N):
            if 0 < K2[ix, iy] <= 10:
                psi_hat[ix, iy] = rng.normal() + 1j * rng.normal()
                phi_hat[ix, iy] = rng.normal() + 1j * rng.normal()
    # Enforce real fields: f_hat(-k) = conj(f_hat(k))
    psi = np.fft.ifft2(psi_hat).real
    phi = np.fft.ifft2(phi_hat).real
    psi_hat = np.fft.fft2(psi)
    phi_hat = np.fft.fft2(phi)

    # Complex fields:
    # v_T = nabla^perp psi = (d_y psi, -d_x psi) -> v_T1 + i v_T2 = i ky psi - i*(i kx) psi = (kx + i ky) psi = K * psi_hat
    # v_L = nabla phi = (d_x phi, d_y phi)       -> v_L1 + i v_L2 = i kx phi + i*(i ky) phi = i(kx + i ky) phi = i K * phi_hat
    vT_hat = K_complex * psi_hat
    vL_hat = 1j * K_complex * phi_hat
    v_hat = vT_hat + vL_hat

    v = np.fft.ifft2(v_hat)  # complex field v1 + i v2

    # Compute R_3^sing(v) = -Re sum_x v(x)^2 (K_3^sing * v)(x) / N^2 * L^2
    # Recall F_sing(k) = -(pi/4) * conj(k)^2 / k, and hat{K_3^sing}(k) = -i * F_sing(k) = (i*pi/4) * conj(k)^2 / k
    # Wait: let's check the sign in our formula!
    # For R_3(v) = (1/6) sum_{x != y} Re((v(x)-v(y))^3 / (x-y)^3)
    # Using (v(x)-v(y))^3 / (x-y)^3 -> -sum_x v(x)^2 (K * v)(x) where K(r) = 1/r^3
    # Let's check hat{K}(k) = sum_{r != 0} e^{-i k.r} / r^3 = -i sum sin(k.r)/r^3 = -i F(k).
    # Since F(k) = -(pi/4) conj(k)^2 / k + O(|k|^3),
    # hat{K_sing}(k) = -i * (-(pi/4) conj(k)^2 / k) = +(i*pi/4) conj(k)^2 / k.
    # Let's check R_3(v) = -Re sum_x v(x)^2 (K_sing * v)(x)!
    Ksing_hat = np.zeros((N, N), dtype=complex)
    mask = K2 > 0
    Ksing_hat[mask] = (1j * math.pi / 4.0) * (np.conj(K_complex[mask]) ** 2) / K_complex[mask]

    def R3_sing(field_hat):
        f = np.fft.ifft2(field_hat)
        Kf = np.fft.ifft2(Ksing_hat * field_hat)
        # Integral over [0, 2pi]^2:
        return -np.real(np.mean(f * f * Kf)) * (L ** 2)

    val_TTT = R3_sing(vT_hat)
    val_full = R3_sing(v_hat)
    # Extract TTL part by homogeneity: coefficient of eps^1 in R3_sing(vT + eps * vL)
    eps = 1e-5
    val_TTL = (R3_sing(vT_hat + eps * vL_hat) - R3_sing(vT_hat - eps * vL_hat)) / (2 * eps)

    # Compute exact nonlinear plasmon cross-term:
    # det(D^2 psi) = psi_xx * psi_yy - psi_xy^2
    psi_xx = np.fft.ifft2(-(KX ** 2) * psi_hat).real
    psi_yy = np.fft.ifft2(-(KY ** 2) * psi_hat).real
    psi_xy = np.fft.ifft2(-(KX * KY) * psi_hat).real
    det_D2_psi = psi_xx * psi_yy - psi_xy ** 2

    plasmon_cross = np.mean(det_D2_psi * phi) * (L ** 2)

    # Also check: what is the sign of the quadratic plasmon term in H(A_2 + u)?
    # H(X) = -1/2 sum_{i != j} log|x_i - x_j| + ...
    # Expanding -1/2 log|r + du| = -1/2 Re log(r + du)
    #   = -1/2 log|r| - 1/2 Re(du/r - du^2/(2 r^2) + du^3/(3 r^3) - du^4/(4 r^4) + ...)
    # Summed over ordered pairs (i != j), with 1/2 in front of sum_{i!=j}:
    #   quadratic: +(1/4) Re(du^2/r^2) -> in H_Omega, (1/2) <u, H u> = pi int |v_L|^2 + (1/8) int |nabla v_T|^2 ?
    #   WAIT: check factor of 2 in H(A_2 + u)!
    #   For a longitudinal wave u = nabla phi, density perturbation is delta_rho = -div u - det(Du) = -Delta phi - det(D^2 psi) (check sign!)
    #   Actually Jacobian of x -> x + u(x) is det(I + Du) = 1 + div u + det(Du),
    #   so density is rho(y) = det(I + Du)^{-1} = 1 - div u - det(Du) + (div u)^2 + ...
    #   Electrostatic energy is (1/2) int (-Delta)^{-1} delta_rho * 2*pi * delta_rho = pi int delta_rho (-Delta)^{-1} delta_rho
    #   = pi int (Delta phi + det(D^2 psi)) (-Delta)^{-1} (Delta phi + det(D^2 psi))
    #   = pi int |nabla phi|^2 - 2*pi int det(D^2 psi) * phi + pi int det(D^2 psi) (-Delta)^{-1} det(D^2 psi)!
    #   Check cubic term in H(A_2 + u):
    #   -1/2 * (1/2) sum_{i!=j} Re(+(du)^3 / (3 r^3)) = -(1/12) sum_{i!=j} Re((u_i - u_j)^3 / (x_i - x_j)^3) = -(1/2) R_3(u)!
    #   Wait: let's check the EXACT ratio val_TTL / plasmon_cross!
    print(f"R3_sing(v_T) [should be 0]:       {val_TTT:.3e}")
    print(f"R3_sing TTL part:                 {val_TTL:.10f}")
    print(f"pi * int det(D^2 psi) * phi:      {math.pi * plasmon_cross:.10f}")
    print(f"Ratio TTL / (pi * cross):         {val_TTL / (math.pi * plasmon_cross):.10f}")

    # Also check TLL and LLL parts!
    val_TLL = (R3_sing(vL_hat + eps * vT_hat) - R3_sing(vL_hat - eps * vT_hat)) / (2 * eps)
    val_LLL = R3_sing(vL_hat)

    # Check det(D(v_T + v_L)) = det(D v_T) + (div v_T div v_L - tr(D v_T D v_L)) + det(D v_L)
    # Specifically, what is (div v)^2 * (-Delta)^{-1}(div v) vs det(Du)?
    # Note: in Eulerian coordinates, rho(x + u(x)) = 1 / det(I + Du(x)),
    # AND the electrostatic energy int g(y - y') (rho(y) - 1)(rho(y') - 1) dy dy'
    # written in Lagrangian coordinates y = x + u(x) has an extra term from expanding g(x - x' + u(x) - u(x'))!
    # Wait: the exact formula is:
    # (1/2) int int g(x + u(x) - x' - u(x')) (1 - det(I+Du(x))) ... NO!
    # In Lagrangian coords: sum_i delta_{x_i + u_i} - dx has Fourier transform:
    #   hat{nu}(k) = int (e^{-i k.(x + u(x))} - e^{-i k.x}) dx
    #              = int e^{-i k.x} (-i k.u - (1/2)(k.u)^2 + (i/6)(k.u)^3 + ...) dx!
    # Notice: -i k.u -> -div u; -(1/2)(k.u)^2 -> (1/2) div div (u otimes u)!
    # Let's check (1/2) div div (u otimes u) = (1/2) sum_{a,b} d_a d_b (u_a u_b)!
    # When u = v_T (div v_T = 0):
    #   (1/2) d_a d_b (v_a v_b) = (1/2) d_a (v_b d_b v_a) = (1/2) (d_a v_b)(d_b v_a) = -det(D v_T)!!
    # CHECK THAT: for a traceless 2x2 matrix A = D v_T (tr A = 0):
    #   tr(A^2) = (tr A)^2 - 2 det A = -2 det A => (1/2) tr(A^2) = -det A!!
    # Now check GENERAL u = v_T + v_L!
    #   (1/2) d_a d_b (u_a u_b) is the EXACT second-order density perturbation delta_rho^{(2)}!
    # Let's test if R_3^sing(v) = -2 * pi * int (div v) * (-Delta)^{-1} [(1/2) d_a d_b (v_a v_b)]!
    v1 = v.real
    v2 = v.imag
    div_v = np.fft.ifft2(1j * KX * np.fft.fft2(v1) + 1j * KY * np.fft.fft2(v2)).real
    # (-Delta)^{-1} div_v = -phi! (since div v = Delta phi)
    dd_vv_hat = (
        0.5 * (-KX ** 2) * np.fft.fft2(v1 * v1)
        + (-KX * KY) * np.fft.fft2(v1 * v2)
        + 0.5 * (-KY ** 2) * np.fft.fft2(v2 * v2)
    )
    dd_vv = np.fft.ifft2(dd_vv_hat).real
    exact_eulerian_cubic = np.mean(dd_vv * phi) * (L ** 2)

    print(f"\nFULL R3_sing(v_T + v_L):          {val_full:.10f}")
    print(f"2*pi * int [(1/2)d_a d_b(v_a v_b)] * phi: {2.0 * math.pi * exact_eulerian_cubic:.10f}")
    print(f"Ratio FULL / (2*pi*eulerian):     {val_full / (2.0 * math.pi * exact_eulerian_cubic):.10f}")


def check_area_preserving_rotation_cancellation() -> None:
    """Verify Remark 9.6(2) and its cancellation under the Jacobian-1 plasmon-gauge shift:
    Take an exact area-preserving tapered rotation of a disk B_R by angle delta:
      Phi(r e^{i theta}) = r e^{i (theta + delta * chi(r))}
    so u(x) = Phi(x) - x has det(I + Du) == 1 identically!
    Check that:
      - Linearized div u = 2(cos(delta*chi) - 1) ~ -delta^2 chi^2  (O(delta^2)!)
      - Linearized plasmon energy pi * ||nabla (-Delta)^{-1} div u||^2 ~ delta^4 R^4
      - Exact nonlinear density div u + det(Du) == 0 IDENTICALLY!
      - Under the Jacobian-1 shift u_L_tilde = u_L + nabla (-Delta)^{-1} det(D u_T),
        the O(delta^4 R^4) artifact cancels to O(delta^6 R^4) (or 0 to leading order in delta)!
    """
    N = 128
    L = 100.0
    xs = np.linspace(-L / 2, L / 2, N, endpoint=False)
    X, Y = np.meshgrid(xs, xs, indexing="ij")
    dx = L / N
    r = np.hypot(X, Y)
    theta = np.arctan2(Y, X)

    R = 15.0
    delta = 0.05
    # Smooth radial taper chi(r) = 1 for r <= R, 0 for r >= 2R
    t = np.clip((r - R) / R, 0.0, 1.0)
    chi = 1.0 - (3 * t ** 2 - 2 * t ** 3)  # C^1 smoothstep

    ang = delta * chi
    u1 = r * np.cos(theta + ang) - X
    u2 = r * np.sin(theta + ang) - Y

    k1d = 2.0 * math.pi * np.fft.fftfreq(N, d=dx)
    KX, KY = np.meshgrid(k1d, k1d, indexing="ij")
    K2 = KX ** 2 + KY ** 2
    mask = K2 > 0

    u1_hat = np.fft.fft2(u1)
    u2_hat = np.fft.fft2(u2)

    # Helmholtz split u = u_T + u_L
    div_hat = 1j * KX * u1_hat + 1j * KY * u2_hat
    curl_hat = 1j * KX * u2_hat - 1j * KY * u1_hat

    uL1_hat = np.zeros_like(u1_hat)
    uL2_hat = np.zeros_like(u2_hat)
    uL1_hat[mask] = (-1j * KX[mask] / K2[mask]) * div_hat[mask]
    uL2_hat[mask] = (-1j * KY[mask] / K2[mask]) * div_hat[mask]
    uT1_hat = u1_hat - uL1_hat
    uT2_hat = u2_hat - uL2_hat

    # Linearized plasmon energy pi * ||u_L||_2^2
    E_plasmon_lin = math.pi * np.sum(np.abs(uL1_hat) ** 2 + np.abs(uL2_hat) ** 2) * (dx ** 2) / (N ** 2)

    # Compute det(D u_T)
    uT1_x = np.fft.ifft2(1j * KX * uT1_hat).real
    uT1_y = np.fft.ifft2(1j * KY * uT1_hat).real
    uT2_x = np.fft.ifft2(1j * KX * uT2_hat).real
    uT2_y = np.fft.ifft2(1j * KY * uT2_hat).real
    det_DuT = uT1_x * uT2_y - uT1_y * uT2_x

    # Shifted plasmon variable: div(uL_tilde) = div(u_L) + det(D u_T)
    div_tilde_hat = div_hat + np.fft.fft2(det_DuT)
    uLt1_hat = np.zeros_like(u1_hat)
    uLt2_hat = np.zeros_like(u2_hat)
    uLt1_hat[mask] = (-1j * KX[mask] / K2[mask]) * div_tilde_hat[mask]
    uLt2_hat[mask] = (-1j * KY[mask] / K2[mask]) * div_tilde_hat[mask]
    E_plasmon_gauge = math.pi * np.sum(np.abs(uLt1_hat) ** 2 + np.abs(uLt2_hat) ** 2) * (dx ** 2) / (N ** 2)

    print(f"\n[CHECK] Tapered area-preserving rotation (R={R}, delta={delta}):")
    print(f"  Linearized plasmon energy pi||u_L||^2:        {E_plasmon_lin:.6e}")
    print(f"  Gauge-shifted plasmon energy pi||u_L~||^2:    {E_plasmon_gauge:.6e}")
    print(f"  Suppression ratio (should be O(delta^4)):     {E_plasmon_gauge / E_plasmon_lin:.6e}")


if __name__ == "__main__":
    check_cubic_ttl_identity()
    check_area_preserving_rotation_cancellation()
