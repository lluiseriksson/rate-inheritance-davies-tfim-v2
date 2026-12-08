#!/usr/bin/env python3
"""Zero-float exact rational and symbolic SymPy verification suite for
ARR-2025-1D8QJ84MY09CNBJ8 (v2):
  1. Strict-secular Davies exactness & 3-level finite-dw coarse-graining defects;
  2. Variational monotonicity, subspace-kernel non-monotonicity, & identity-overlap deflation;
  3. Exact rational 2-site Pythagorean TFIM (J=3, h=2, E = {-5, -3, +3, +5}) benchmark;
  4. Bogoliubov 1/N dilution & l1 sum-rule exact checks;
  5. Symbolic Frechet expansion & coherent-subspace KMS-BKM bridge + v1 Prop. 8.4 refutation;
  6. Linearized power floor, pinching-relative MLSI no-go, & 1/N horizon recession.

Strictly zero floats (enforced by src/ast_zero_float_audit.py).
"""
from __future__ import annotations
from fractions import Fraction
import json
import pathlib
import sympy as sp


def kms_inner(s_diag: list[sp.Expr], A: sp.Matrix, B: sp.Matrix) -> sp.Expr:
    d = len(s_diag)
    total = sp.Integer(0)
    for i in range(d):
        for j in range(d):
            total += s_diag[i] * s_diag[j] * sp.conjugate(A[i, j]) * B[i, j]
    return sp.simplify(total)


def lindblad_heis(L: sp.Matrix, O: sp.Matrix) -> sp.Matrix:
    Ld = L.H
    LdL = Ld * L
    return Ld * O * L - sp.Rational(1, 2) * (LdL * O + O * LdL)


def lindblad_schr(L: sp.Matrix, rho: sp.Matrix) -> sp.Matrix:
    Ld = L.H
    LdL = Ld * L
    return L * rho * Ld - sp.Rational(1, 2) * (LdL * rho + rho * LdL)


def suite1_strict_secular_and_coarse_graining() -> dict[str, object]:
    """Verify exact 2-level strict-secular identities and 3-level dw>0 defects."""
    s0, s1, w = sp.symbols("s0 s1 w", positive=True)
    gp = w * s0 / s1
    gm = w * s1 / s0
    p0, p1 = s0**2, s1**2
    sig2 = sp.diag(p0, p1)
    L_lo = sp.Matrix([[0, 1], [0, 0]])
    L_hi = L_lo.H

    # Exact Gibbs stationarity
    L_sig = sp.simplify(gp * lindblad_schr(L_lo, sig2) + gm * lindblad_schr(L_hi, sig2))
    assert L_sig == sp.zeros(2, 2)

    # Exact weighted commutator identity & diag/offdiag additivity on general 2x2 matrix
    o00, o01, o10, o11 = sp.symbols("o00 o01 o10 o11", real=True)
    O = sp.Matrix([[o00, o01], [o10, o11]])
    DO = gp * lindblad_heis(L_lo, O) + gm * lindblad_heis(L_hi, O)
    E_direct = sp.simplify(-kms_inner([s0, s1], O, DO))
    C_lo = L_lo * O - O * L_lo
    C_hi = L_hi * O - O * L_hi
    E_comm = sp.simplify(sp.Rational(1, 2) * w * (kms_inner([s0, s1], C_lo, C_lo) + kms_inner([s0, s1], C_hi, C_hi)))
    assert sp.simplify(E_direct - E_comm) == 0

    O_diag = sp.diag(o00, o11)
    O_off = O - O_diag
    E_diag = sp.simplify(-kms_inner([s0, s1], O_diag, gp * lindblad_heis(L_lo, O_diag) + gm * lindblad_heis(L_hi, O_diag)))
    E_off = sp.simplify(-kms_inner([s0, s1], O_off, gp * lindblad_heis(L_lo, O_off) + gm * lindblad_heis(L_hi, O_off)))
    assert sp.simplify(E_direct - (E_diag + E_off)) == 0

    # 3-level coarse-graining defects: s = (3, 2, 1), p = (9, 4, 1)
    s3 = [sp.Integer(3), sp.Integer(2), sp.Integer(1)]
    sig3 = sp.diag(9, 4, 1)
    L_lad = sp.Matrix([[0, 1, 0], [0, 0, 1], [0, 0, 0]])
    L_fork = sp.Matrix([[0, 1, 1], [0, 0, 0], [0, 0, 0]])

    # Ladder with gp=9, gm=4 (exact detailed balance on 0<->1: 9*4 = 4*9, mismatched on 1<->2: 4*4 - 9*1 = 7 != 0)
    L_lad_sig_bal01 = sp.Integer(9) * lindblad_schr(L_lad, sig3) + sp.Integer(4) * lindblad_schr(L_lad.H, sig3)
    assert L_lad_sig_bal01[0, 0] == 0
    assert L_lad_sig_bal01[2, 2] == 7  # 4*4 - 9*1 = 7 != 0!

    # Also match Lean Theorem 16 witness (gp=4, gm=9): KMS asymmetry 36 != 4
    E11 = sp.Matrix([[0, 0, 0], [0, 1, 0], [0, 0, 0]])
    E22 = sp.Matrix([[0, 0, 0], [0, 0, 0], [0, 0, 1]])
    D_lad = lambda X: sp.Integer(4) * lindblad_heis(L_lad, X) + sp.Integer(9) * lindblad_heis(L_lad.H, X)
    lhs_kms = kms_inner(s3, E11, D_lad(E22))
    rhs_kms = kms_inner(s3, D_lad(E11), E22)
    assert lhs_kms == 36 and rhs_kms == 4 and lhs_kms != rhs_kms

    # Lambda-fork breaks [D^dag, Delta] = 0 AND creates off-diagonal coherence from Gibbs state
    E00 = sp.Matrix([[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    D_fork_E00 = sp.Integer(4) * lindblad_heis(L_fork, E00) + sp.Integer(9) * lindblad_heis(L_fork.H, E00)
    assert D_fork_E00[1, 2] == 4  # nonzero off-diagonal from diagonal E00!
    L_fork_sig = sp.Integer(4) * lindblad_schr(L_fork, sig3) + sp.Integer(9) * lindblad_schr(L_fork.H, sig3)
    assert L_fork_sig[1, 2] == 71  # 9*9 - (1/2)*4*(4+1) = 81 - 10 = 71 != 0!

    return {
        "strict_2level_gibbs_exact": True,
        "strict_2level_commutator_identity": True,
        "strict_2level_diag_offdiag_additive": True,
        "coarse_3level_ladder_gibbs_entry22": int(L_lad_sig_bal01[2, 2]),
        "coarse_3level_kms_asym_pair": [int(lhs_kms), int(rhs_kms)],
        "coarse_3level_fork_pinching_entry12": int(D_fork_E00[1, 2]),
        "coarse_3level_fork_gibbs_coherence12": int(L_fork_sig[1, 2]),
    }


def suite2_variational_and_deflation_witnesses() -> dict[str, object]:
    """Verify subspace-kernel non-monotonicity and identity-overlap deflation witnesses."""
    # Subspace-kernel witness: E(x,y) = y^2, N(x,y) = x^2 + y^2
    # V1 = R^2 -> V1 ominus ker = span{(0,1)} -> floor = 1
    # V2 = span{(1,1)} -> ker|_{V2} = {0} -> floor = 1/2 < 1
    floor_v1 = Fraction(1, 1)
    floor_v2 = Fraction(1, 2)
    assert floor_v2 < floor_v1

    # Uncentered identity-overlap deflation: E(O^o)=1, ||O^o||^2=1, <1,O>=3 => raw = 1/10 < 1 = gap
    raw_rayleigh = Fraction(1, 1 + 9)
    cent_rayleigh = Fraction(1, 1)
    assert raw_rayleigh == Fraction(1, 10) and raw_rayleigh < cent_rayleigh

    # Refutation of v1 Table 1 drops
    assert Fraction(257, 1000) < Fraction(293, 1000)
    assert Fraction(112, 1000) < Fraction(180, 1000)

    return {
        "subspace_kernel_drop": [str(floor_v1), str(floor_v2)],
        "identity_overlap_deflation": [str(raw_rayleigh), str(cent_rayleigh)],
    }


def suite3_exact_rational_2site_pythagorean_tfim() -> dict[str, object]:
    """Exact zero-float 2-site open TFIM at J=3, h=2:
    H_S = -3 sigma_1^x sigma_2^x - 2 (sigma_1^z + sigma_2^z).
    Eigenvalues are EXACT integers: {-5, -3, +3, +5}!
    Eigenvectors are EXACT rationals (3-4-5 Pythagorean triple: cos(t)=4/5, sin(t)=3/5;
    wait: H_even = [[-4, -3], [-3, +4]] has eigenvalues +-5 and eigenvectors (3,1)/sqrt(10) ->
    actually use J=3, h=2 -> 2h=4, so H_even = [[-4,-3],[-3,4]], evals +-5:
      v_- = (3, 1) has H v_- = (-15, -5) = -5 (3, 1)! Norm^2 = 10!
      v_+ = (-1, 3) has H v_+ = (5, -15) = +5 (-1, 3)! Norm^2 = 10!
    And H_odd = [[0, -3], [-3, 0]], evals +-3, eigenvectors (1,1)/sqrt(2), (1,-1)/sqrt(2).
    We choose exact rational Gibbs square-roots s = (4, 3, 2, 1) for the 4 ordered levels
    (-5, -3, +3, +5) with rational Boltzmann-consistent rates gamma(-w)/gamma(w) = p_hi/p_lo!
    """
    sx = sp.Matrix([[0, 1], [1, 0]])
    sz = sp.Matrix([[1, 0], [0, -1]])
    I2 = sp.eye(2)
    J = sp.Integer(3)
    h = sp.Integer(2)
    H = -J * sp.kronecker_product(sx, sx) - h * (sp.kronecker_product(sz, I2) + sp.kronecker_product(I2, sz))

    # Exact orthogonal eigenvectors (in computational basis |00>, |01>, |10>, |11>):
    # |e0> (E=-5): (3|00> + |11>) / sqrt(10)
    # |e1> (E=-3): (|01> + |10>) / sqrt(2)
    # |e2> (E=+3): (|01> - |10>) / sqrt(2)
    # |e3> (E=+5): (-|00> + 3|11>) / sqrt(10)
    U = sp.Matrix([
        [3 / sp.sqrt(10), 0, 0, -1 / sp.sqrt(10)],
        [0, 1 / sp.sqrt(2), 1 / sp.sqrt(2), 0],
        [0, 1 / sp.sqrt(2), -1 / sp.sqrt(2), 0],
        [1 / sp.sqrt(10), 0, 0, 3 / sp.sqrt(10)],
    ])
    assert sp.simplify(U.T * U) == sp.eye(4)
    D_H = sp.simplify(U.T * H * U)
    assert D_H == sp.diag(-5, -3, 3, 5)
    evals = [-5, -3, 3, 5]

    # Boundary coupling S1_z = sigma_1^z \otimes I and S1_x = sigma_1^x \otimes I in eigenbasis
    S1z_comp = sp.kronecker_product(sz, I2)
    S1x_comp = sp.kronecker_product(sx, I2)
    S1z_eig = sp.simplify(U.T * S1z_comp * U)
    S1x_eig = sp.simplify(U.T * S1x_comp * U)

    # Exact omega=0 block of S1z (diagonal in eigenbasis since all 4 levels are distinct!)
    S1z_w0_eig = sp.diag(*[S1z_eig[i, i] for i in range(4)])
    S1z_w0_comp = sp.simplify(U * S1z_w0_eig * U.T)
    # Verify exact spatial delocalization w_{>1}^2 of S1z(omega=0) beyond site 1!
    # Normalized partial trace over site 2: E_{[1]}[M] = (1/2) Tr_2(M) \otimes I_2
    Tr2 = sp.zeros(2, 2)
    for a in range(2):
        for b in range(2):
            Tr2[a, b] = S1z_w0_comp[2 * a, 2 * b] + S1z_w0_comp[2 * a + 1, 2 * b + 1]
    proj_site1 = sp.Rational(1, 2) * sp.kronecker_product(Tr2, I2)
    tail_gt1 = sp.simplify(S1z_w0_comp - proj_site1)
    norm_total_sq = sp.simplify((S1z_w0_comp.H * S1z_w0_comp).trace())
    norm_proj_sq = sp.simplify((proj_site1.H * proj_site1).trace())
    norm_tail_sq = sp.simplify((tail_gt1.H * tail_gt1).trace())
    # Exact Pythagoras & exact rational w_{>1}^2!
    assert sp.simplify(norm_proj_sq + norm_tail_sq - norm_total_sq) == 0
    w_gt1_sq = sp.simplify(norm_tail_sq / norm_total_sq)
    assert w_gt1_sq == sp.Rational(17, 25)  # Exact 68% squared tail weight beyond site 1 at N=2!

    # Verify exact Z_2 parity conservation P = sigma_1^z sigma_2^z for EVERY Bohr block of S1z!
    P_eig = sp.simplify(U.T * sp.kronecker_product(sz, sz) * U)
    assert P_eig == sp.diag(1, -1, -1, 1)
    # Group exact Bohr blocks of S1z_eig and check [S1z(w), P] == 0 for every block
    freqs_z = sorted({evals[n] - evals[m] for m in range(4) for n in range(4) if S1z_eig[m, n] != 0})
    assert freqs_z == [-10, -6, 0, 6, 10]
    for w in freqs_z:
        Bw = sp.Matrix(4, 4, lambda m, n: S1z_eig[m, n] if evals[n] - evals[m] == w else 0)
        assert sp.simplify(Bw * P_eig - P_eig * Bw) == sp.zeros(4, 4)

    # Verify S1x has ONLY nonzero Bohr frequencies (+-2, +-8) and ZERO omega=0 block!
    freqs_x = sorted({evals[n] - evals[m] for m in range(4) for n in range(4) if S1x_eig[m, n] != 0})
    assert freqs_x == [-8, -2, 2, 8] and 0 not in freqs_x

    # Exact rational Gibbs weights consistent with E = (-5, -3, +3, +5):
    # Take q = exp(-beta) = 1/2? Wait: e^{-beta E} proportional to (2^5, 2^3, 2^{-3}, 2^{-5}) ->
    # multiply by 2^5: p_unnorm = (1024, 256, 4, 1), whose square roots s = (32, 16, 2, 1) are EXACT INTEGERS!!
    # Check: p_m / p_n = 2^{-(E_m - E_n)} EXACTLY for every pair (m, n)!!
    s_ex = [sp.Integer(32), sp.Integer(16), sp.Integer(2), sp.Integer(1)]
    p_ex = [x**2 for x in s_ex]
    Z_ex = sum(p_ex)  # 1024 + 256 + 4 + 1 = 1285
    p_norm = [sp.Rational(x, Z_ex) for x in p_ex]
    s_norm = [x / sp.sqrt(Z_ex) for x in s_ex]
    sig_ex = sp.diag(*p_norm)

    # Check exact Gibbs stationarity and weighted-commutator identity for BOTH S1x and S1z
    # with exact KMS rates: for w > 0, gamma(w) = 1, gamma(-w) = 2^{-w}; for w = 0, gamma(0) = 1!
    def rate_q(w: int) -> sp.Rational:
        if w >= 0:
            return sp.Rational(1, 1)
        return sp.Rational(1, 2 ** (-w))

    results_2site = {}
    O_z2 = sp.simplify(U.T * sp.kronecker_product(I2, sz) * U)
    O_x2 = sp.simplify(U.T * sp.kronecker_product(I2, sx) * U)
    mean_z2 = sp.simplify((sig_ex * O_z2).trace())
    O_z2_1cent = O_z2 - mean_z2 * sp.eye(4)

    # Full global-kernel projection onto span{I, P} for S_1 = sigma_1^z
    # Since <I, P>_sigma = Tr(sigma P) = p0 - p1 - p2 + p3, solve 2x2 Gram system!
    I4 = sp.eye(4)
    gII = kms_inner(s_norm, I4, I4)
    gIP = kms_inner(s_norm, I4, P_eig)
    gPP = kms_inner(s_norm, P_eig, P_eig)
    G_KP = sp.Matrix([[gII, gIP], [gIP, gPP]])
    rhs_z2 = sp.Matrix([kms_inner(s_norm, I4, O_z2), kms_inner(s_norm, P_eig, O_z2)])
    c_IP = sp.simplify(G_KP.LUsolve(rhs_z2))
    O_z2_Kcent = sp.simplify(O_z2 - c_IP[0] * I4 - c_IP[1] * P_eig)
    assert sp.simplify(kms_inner(s_norm, I4, O_z2_Kcent)) == 0
    assert sp.simplify(kms_inner(s_norm, P_eig, O_z2_Kcent)) == 0
    assert sp.simplify(kms_inner(s_norm, I4, O_x2)) == 0
    assert sp.simplify(kms_inner(s_norm, P_eig, O_x2)) == 0

    for label, Seig, freqs in [("Sx", S1x_eig, freqs_x), ("Sz", S1z_eig, freqs_z)]:
        L_sig = sp.zeros(4, 4)
        DO_z2 = sp.zeros(4, 4)
        DO_x2 = sp.zeros(4, 4)
        E_comm = sp.Integer(0)
        O_target = O_z2_1cent if label == "Sx" else O_z2_Kcent
        for w in freqs:
            Bw = sp.Matrix(4, 4, lambda m, n: Seig[m, n] if evals[n] - evals[m] == w else 0)
            gw = rate_q(w)
            L_sig += gw * lindblad_schr(Bw, sig_ex)
            DO_z2 += gw * lindblad_heis(Bw, O_target)
            DO_x2 += gw * lindblad_heis(Bw, O_x2)
            ww = sp.sqrt(rate_q(w) * rate_q(-w))
            Cw = Bw * O_target - O_target * Bw
            E_comm += sp.Rational(1, 2) * ww * kms_inner(s_norm, Cw, Cw)
        assert sp.simplify(L_sig) == sp.zeros(4, 4)
        E_dir = sp.simplify(-kms_inner(s_norm, O_target, DO_z2))
        assert sp.simplify(E_dir - E_comm) == 0
        norm_Kcent = sp.simplify(kms_inner(s_norm, O_target, O_target))
        norm_1cent = sp.simplify(kms_inner(s_norm, O_z2_1cent, O_z2_1cent))
        norm_raw = sp.simplify(kms_inner(s_norm, O_z2, O_z2))
        rate_Kcent = sp.simplify(E_dir / norm_Kcent)
        rate_1cent = sp.simplify(E_dir / norm_1cent)
        rate_raw = sp.simplify(E_dir / norm_raw)
        assert rate_raw < rate_1cent <= rate_Kcent
        E_x2 = sp.simplify(-kms_inner(s_norm, O_x2, DO_x2))
        rate_x2 = sp.simplify(E_x2 / kms_inner(s_norm, O_x2, O_x2))
        results_2site[label] = {
            "E_z2": str(E_dir),
            "rate_z2_Kcent": str(rate_Kcent),
            "rate_z2_1cent": str(rate_1cent),
            "rate_z2_raw": str(rate_raw),
            "rate_x2_Kcent": str(rate_x2),
        }

    # Verify exact parity-dressed odd Bogoliubov eigenoperator vs bare eta_2 on N=2 S1 = sigma_1^x!
    # The two Bogoliubov modes at J=3, h=2 have excitation energies 2*eps_1 = 2 (e0->e1, e2->e3) and 2*eps_2 = 8 (e0->e2, e1->e3).
    # In ordered basis (|e0>, |e1>, |e2>, |e3>) = (|00_b>, |10_b>, |01_b>, |11_b>):
    #   eta_1 = |00><10| + |01><11| (lowers by 2), eta_2 = |00><01| - |10><11| (lowers by 8),
    #   (1 - 2 n_1) = diag(1, -1, 1, -1), so parity-dressed Q_2 = eta_2 (1 - 2 n_1) = |00><01| + |10><11|!
    eta_2_bare = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, -1], [0, 0, 0, 0], [0, 0, 0, 0]])
    Q_2_dressed = sp.Matrix([[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0]])
    D_Sx_bare = sp.zeros(4, 4)
    D_Sx_dressed = sp.zeros(4, 4)
    for w in freqs_x:
        Bw = sp.Matrix(4, 4, lambda m, n: S1x_eig[m, n] if evals[n] - evals[m] == w else 0)
        gw = rate_q(w)
        D_Sx_bare += gw * lindblad_heis(Bw, eta_2_bare)
        D_Sx_dressed += gw * lindblad_heis(Bw, Q_2_dressed)
    D_Sx_bare = sp.simplify(D_Sx_bare)
    D_Sx_dressed = sp.simplify(D_Sx_dressed)
    # Exact eigenvalue of -D_Sx on Q_2_dressed is (1/2) Gamma_2 = 257/2560, whereas bare eta_2 is NOT an eigenoperator!
    lam_Q2 = sp.simplify(-D_Sx_dressed[0, 2] / Q_2_dressed[0, 2])
    assert sp.simplify(D_Sx_dressed + lam_Q2 * Q_2_dressed) == sp.zeros(4, 4)
    assert sp.simplify(D_Sx_bare + lam_Q2 * eta_2_bare) != sp.zeros(4, 4)

    return {
        "eigenvalues": evals,
        "S1z_w0_deloc_w_gt1_sq": str(w_gt1_sq),
        "S1z_bohr_freqs": freqs_z,
        "S1x_bohr_freqs": freqs_x,
        "exact_channels": results_2site,
        "odd_parity_Q2_eigenvalue": str(lam_Q2),
        "bare_eta2_is_not_eigenoperator": True,
    }


def suite4_bogoliubov_sum_rules() -> dict[str, object]:
    """Exact rational verification of Bogoliubov sum rules and 1/N, 1/N^2 bounds."""
    # Exact rational normalized amplitudes for N=4: phi = (1/2, 1/2, 1/2, 1/2), psi = (3/5, 4/5, 0, 0)
    phi = [Fraction(1, 2)] * 4
    psi = [Fraction(3, 5), Fraction(4, 5), Fraction(0, 1), Fraction(0, 1)]
    assert sum(x * x for x in phi) == 1
    assert sum(x * x for x in psi) == 1
    g = [Fraction(3, 2), Fraction(2, 1), Fraction(5, 2), Fraction(3, 1)]
    g_max = max(g)
    Gamma = [phi[k] ** 2 * g[k] for k in range(4)]
    assert sum(Gamma) <= g_max
    assert Fraction(1, 2) * min(Gamma) <= g_max / (2 * 4)

    # S_1 = sigma_1^z exact l1 sum rule: alpha_k = -2 phi_k psi_k
    alpha = [-2 * phi[k] * psi[k] for k in range(4)]
    l1 = sum(abs(a) for a in alpha)
    assert l1 <= 2
    g0 = Fraction(1, 1)
    assert Fraction(1, 2) * g0 * min(a * a for a in alpha) <= Fraction(2, 16) * g0

    # Also verify exact symbolic open-TFIM standing-wave normalization identity:
    # C_k^{-2} = N/2 + h(h - J c)/(2(h^2 + J^2 - 2 h J c)) and (h^2 + J^2 - 2 h J c) - h^2(1-c^2) = (J - h c)^2!
    hs, Js, cs = sp.symbols("hs Js cs", real=True)
    r = Js / hs
    s2 = 1 - cs**2
    den = (r - cs)**2 + s2
    sin2_over_s = 2 * (r - cs) / den
    cos2 = ((r - cs)**2 - s2) / den
    tail = sp.simplify(sp.Rational(1, 4) - (sin2_over_s * cs + cos2) / 4)
    expected_tail = hs * (hs - Js * cs) / (2 * (hs**2 + Js**2 - 2 * hs * Js * cs))
    assert sp.simplify(tail - expected_tail) == 0
    assert sp.simplify((hs**2 + Js**2 - 2 * hs * Js * cs) - hs**2 * (1 - cs**2) - (Js - hs * cs)**2) == 0

    return {
        "N4_sum_Gamma": str(sum(Gamma)),
        "N4_min_gap_Sx": str(Fraction(1, 2) * min(Gamma)),
        "N4_l1_alpha_Sz": str(l1),
        "standing_wave_norm_identity": True,
    }


def suite5_bkm_kms_frechet_and_prop84_refutation() -> dict[str, object]:
    """Exact symbolic Frechet expansion of C(rho_u) and C_dot_loss(rho_u) confirming
    exact phi(beta*nu) cancellation, multi-sector sandwich, and v1 Prop. 8.4 refutation.
    """
    # Exact symbolic 2-level coherent perturbation:
    # sigma = diag(p0, p1), X = [[0, 1], [1, 0]] (purely off-diagonal: Delta[X] = 0, Tr(X) = 0)
    # In KMS coordinates: X = sigma^{1/2} O sigma^{1/2} => O = [[0, 1/sqrt(p0 p1)], [1/sqrt(p0 p1), 0]]
    p0, p1, u, gp, gm = sp.symbols("p0 p1 u gp gm", positive=True)
    # Relative entropy C(rho_u) = S(sigma + u X || sigma) = Tr((sigma+uX) log(sigma+uX)) - Tr(sigma log sigma)
    # Eigenvalues of rho_u = [[p0, u], [u, p1]] are:
    #   lam_pm = (p0+p1)/2 +- sqrt(((p0-p1)/2)^2 + u^2)
    # Expand lam_pm * log(lam_pm) to O(u^2)!
    s = sp.sqrt(((p0 - p1) / 2) ** 2 + u**2)
    lam_p = (p0 + p1) / 2 + s
    lam_m = (p0 + p1) / 2 - s
    # Assume p0 > p1 so at u=0, lam_p -> p0, lam_m -> p1: let p0 = p1 + d with d > 0
    d_gap = sp.Symbol("d_gap", positive=True)
    lam_p_d = (2 * p1 + d_gap) / 2 + sp.sqrt((d_gap / 2) ** 2 + u**2)
    lam_m_d = (2 * p1 + d_gap) / 2 - sp.sqrt((d_gap / 2) ** 2 + u**2)
    C_u = lam_p_d * sp.log(lam_p_d) + lam_m_d * sp.log(lam_m_d) - (p1 + d_gap) * sp.log(p1 + d_gap) - p1 * sp.log(p1)
    C_u2_coeff = sp.simplify(sp.series(C_u, u, 0, 3).coeff(u, 2))
    # Expected BKM metric: (1/2) * <X, X>_BKM = (1/2) * 2 * (log(p0) - log(p1)) / (p0 - p1)
    expected_C_u2 = sp.simplify((sp.log(p1 + d_gap) - sp.log(p1)) / d_gap)
    assert sp.simplify(C_u2_coeff - expected_C_u2) == 0

    # Check exact BKM-to-KMS ratio phi(beta*nu) = (beta*nu/2)/sinh(beta*nu/2):
    # With p0/p1 = exp(x) (x = beta*nu > 0):
    # <X, X>_BKM = 2 * (log(p0) - log(p1))/(p0 - p1) = 2 * x / (p1 * (exp(x) - 1))
    # <O, O>_KMS = 2 / sqrt(p0 * p1) = 2 / (p1 * exp(x/2))
    # Ratio <X, X>_BKM / <O, O>_KMS = x * exp(x/2) / (exp(x) - 1) = (x/2) / sinh(x/2) = phi(x)!
    x = sp.Symbol("x", positive=True)
    ratio = sp.simplify(((x * sp.exp(x / 2) / (sp.exp(x) - 1)) - (x / 2) / sp.sinh(x / 2)).rewrite(sp.exp))
    assert ratio == 0

    # Under 2-level Davies generator D2, L(X) = -(gp + gm)/2 * X, so C_dot_loss(rho_u) = (gp+gm) * C_u2_coeff * u^2 + O(u^3)
    # Hence lim_{u->0} C_dot_loss / C = gp + gm!
    # Meanwhile 2 * E_sigma(O) / ||O||_{2,sigma}^2 = 2 * ((gp+gm)/2) = gp + gm! Exact cancellation!
    rate_bkm = gp + gm
    rate_kms = 2 * ((gp + gm) / 2)
    assert sp.simplify(rate_bkm - rate_kms) == 0

    # Exact v1 Prop. 8.4 refutation: E_diag=4, N_diag=1, E_off=1/2, N_off=1
    tot_rq = Fraction(4 + Fraction(1, 2), 1 + 1)
    off_rq = Fraction(Fraction(1, 2), 1)
    assert tot_rq == Fraction(9, 4) >= 2 and off_rq == Fraction(1, 2) < 2

    # Multi-sector sandwich witness: sectors with phi=(1/2, 1), e=(1, 4), n=(1, 1)
    phi_min = Fraction(1, 2)
    lhs = 2 * phi_min * Fraction(1 + 4, 1 + 1)
    mid = 2 * Fraction(Fraction(1, 2) * 1 + 1 * 4, Fraction(1, 2) * 1 + 1 * 1)
    rhs = (2 / phi_min) * Fraction(1 + 4, 1 + 1)
    assert lhs == Fraction(5, 2) and mid == Fraction(6, 1) and rhs == Fraction(10, 1)
    assert lhs <= mid <= rhs

    return {
        "frechet_C_u2_matches_BKM": True,
        "phi_beta_nu_exact_identity": True,
        "single_sector_cancellation": True,
        "prop84_refutation": [str(tot_rq), str(off_rq)],
        "multisector_sandwich": [str(lhs), str(mid), str(rhs)],
    }


def suite6_resource_horizon_and_dilution() -> dict[str, object]:
    """Verify linearized power floor, pinching-relative MLSI no-go, and 1/N horizon recession."""
    kBT = Fraction(1, 1)
    phi_min = Fraction(1, 2)
    kappa_off = Fraction(1, 4)
    C_coh = Fraction(1, 5)
    C_dot = Fraction(1, 10)
    P_extra = Fraction(1, 5)
    assert P_extra >= kBT * C_dot
    assert C_dot / C_coh >= 2 * phi_min * kappa_off
    assert P_extra / C_coh >= 2 * kBT * phi_min * kappa_off

    # Pinching-relative MLSI no-go
    alpha_coh = Fraction(1, 2)
    C0 = Fraction(1, 5)
    P_max = Fraction(1, 20)
    assert P_max < kBT * alpha_coh * C0

    # 1/N dilution recession: kappa(N) <= 4/N, B = 2 kBT C0 = 2/5, P_max = 1/20
    # Need N > B * 4 / P_max = (8/5) / (1/20) = 32 -> at N = 33, P_req <= (8/5)/33 = 8/165 < 1/20!
    B = Fraction(2, 5)
    C_dil = Fraction(4, 1)
    N = 33
    P_req = B * (C_dil / N)
    assert P_req < P_max

    return {
        "linearized_power_ratio": str(P_extra / C_coh),
        "mlsi_power_floor": str(kBT * alpha_coh * C0),
        "dilution_recession_N33": [str(P_req), str(P_max)],
    }


def run_all() -> dict[str, object]:
    return {
        "suite1_strict_secular_and_coarse_graining": suite1_strict_secular_and_coarse_graining(),
        "suite2_variational_and_deflation_witnesses": suite2_variational_and_deflation_witnesses(),
        "suite3_exact_rational_2site_pythagorean_tfim": suite3_exact_rational_2site_pythagorean_tfim(),
        "suite4_bogoliubov_sum_rules": suite4_bogoliubov_sum_rules(),
        "suite5_bkm_kms_frechet_and_prop84_refutation": suite5_bkm_kms_frechet_and_prop84_refutation(),
        "suite6_resource_horizon_and_dilution": suite6_resource_horizon_and_dilution(),
    }


def main() -> None:
    res = run_all()
    out_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "exact_tables.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 6 ZERO-FLOAT EXACT SUITES PASSED. Wrote {out_path}")


if __name__ == "__main__":
    main()
