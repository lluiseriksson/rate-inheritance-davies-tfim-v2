#!/usr/bin/env python3
"""Reproducible exact-diagonalization (N=4..6) and exact Bogoliubov (N=4..48)
diagnostics for ARR-2025-1D8QJ84MY09CNBJ8 (v2).
Outputs data/tfim_davies_diagnostics.json.
"""
from __future__ import annotations
import json
import pathlib
from itertools import product
import numpy as np
from scipy.linalg import eigh, svd, null_space
from scipy.sparse import csr_matrix


def gamma_ohmic(w: float, beta: float = 1.0, gamma0: float = 1.0, nu_c: float = 10.0) -> float:
    if abs(w) < 1e-11:
        return gamma0 / beta
    nu = abs(w)
    jval = gamma0 * nu * np.exp(-nu / nu_c)
    if w > 0:
        return float(jval / (1.0 - np.exp(-beta * nu)))
    return float(jval / (np.exp(beta * nu) - 1.0))


def bogoliubov_tfim(N: int, J: float = 1.0, h: float = 1.5):
    A = np.zeros((N, N), dtype=np.float64)
    B = np.zeros((N, N), dtype=np.float64)
    for i in range(N):
        A[i, i] = 2.0 * h
    for i in range(N - 1):
        A[i, i + 1] = A[i + 1, i] = -J
        B[i, i + 1] = -J
        B[i + 1, i] = J
    Psi, svals, PhiT = svd(A + B)
    order = np.argsort(svals)
    two_eps = svals[order]
    Phi = PhiT[order, :].T
    Psi = Psi[:, order]
    u = 0.5 * (Phi + Psi)
    v = 0.5 * (Phi - Psi)
    return two_eps, Phi, Psi, u, v


def bdg_matrix_of_sigma_z(j: int, u: np.ndarray, v: np.ndarray) -> np.ndarray:
    w = np.concatenate([u[j, :], v[j, :]])
    tw = np.concatenate([v[j, :], u[j, :]])
    return -2.0 * (np.outer(w, w) - np.outer(tw, tw))


def bdg_kms_norm_sq(M: np.ndarray, f: np.ndarray, centered: bool = False) -> float:
    N = len(f)
    s = np.sqrt(f * (1.0 - f))
    diag_M = np.diag(M[:N, :N])
    c0_sq = 0.0 if centered else float(np.abs(np.sum(diag_M * (f - 0.5))) ** 2)
    diag_part = float(np.sum(np.abs(diag_M) ** 2 * f * (1.0 - f)))
    S = np.outer(s, s)
    np.fill_diagonal(S, 0.0)
    scatt_part = float(np.sum(np.abs(M[:N, :N]) ** 2 * S))
    pair_part = 0.5 * float(np.sum((np.abs(M[:N, N:]) ** 2 + np.abs(M[N:, :N]) ** 2) * S))
    return c0_sq + diag_part + scatt_part + pair_part


def exact_bogoliubov_scaling(N_list, J=1.0, h=1.5, beta=1.0, gamma0=1.0, nu_c=10.0):
    rows = []
    for N in N_list:
        two_eps, Phi, Psi, u, v = bogoliubov_tfim(N, J, h)
        f = 1.0 / (np.exp(beta * two_eps) + 1.0)
        s = np.sqrt(f * (1.0 - f))
        Gamma = np.array([
            Phi[0, k] ** 2 * (gamma_ohmic(two_eps[k], beta, gamma0, nu_c) + gamma_ohmic(-two_eps[k], beta, gamma0, nu_c))
            for k in range(N)
        ])
        # Exact sigma_N^z and sigma_{mid}^z under S_1 = sigma_1^x
        def rate_sx(j):
            num = 0.0
            den = 0.0
            for k in range(N):
                cd = -2.0 * (u[j, k] ** 2 - v[j, k] ** 2)
                wn = (cd ** 2) * f[k] * (1.0 - f[k])
                den += wn
                num += Gamma[k] * wn
            for k in range(N):
                for q in range(k + 1, N):
                    cs = -2.0 * (u[j, k] * u[j, q] - v[j, k] * v[j, q])
                    cp = -2.0 * (u[j, k] * v[j, q] - u[j, q] * v[j, k])
                    wn = 2.0 * (cs ** 2 + cp ** 2) * s[k] * s[q]
                    den += wn
                    num += 0.5 * (Gamma[k] + Gamma[q]) * wn
            return float(num / den)

        # Exact sigma_j^z under S_1 = sigma_1^z via BdG so(2N) algebra
        M1 = bdg_matrix_of_sigma_z(0, u, v)
        e = np.concatenate([two_eps, -two_eps])
        W_freq = e[None, :] - e[:, None]
        ws = np.sort(W_freq[np.abs(M1) > 1e-12])
        unique_w = []
        for w in ws:
            if not unique_w or abs(w - unique_w[-1]) > 1e-8:
                unique_w.append(float(w))
        blocks_M1 = [(w, csr_matrix(np.where(np.abs(W_freq - w) <= 1e-8, M1, 0.0)),
                      np.sqrt(gamma_ohmic(w, beta, gamma0, nu_c) * gamma_ohmic(-w, beta, gamma0, nu_c)))
                     for w in unique_w]

        def rate_sz(j):
            Mj = bdg_matrix_of_sigma_z(j, u, v)
            num = 0.0
            num_w0 = 0.0
            for w, B, ww in blocks_M1:
                C = B @ Mj - (B.T @ Mj.T).T
                term = 0.5 * ww * bdg_kms_norm_sq(C, f, centered=False)
                num += term
                if abs(w) < 1e-8:
                    num_w0 += term
            den = bdg_kms_norm_sq(Mj, f, centered=True)
            return float(num / den), float(num_w0 / den)

        alpha = -2.0 * Phi[0, :] * Psi[0, :]
        g0 = gamma_ohmic(0.0, beta, gamma0, nu_c)
        r_sx_end = rate_sx(N - 1)
        r_sx_mid = rate_sx(N // 2)
        r_sz_end, r_sz_end_w0 = rate_sz(N - 1)
        r_sz_mid, r_sz_mid_w0 = rate_sz(N // 2)
        rows.append({
            "N": N,
            "gap_HS": float(two_eps[0]),
            "gap_L_Sx": float(0.5 * np.min(Gamma)),
            "max_Gamma_Sx": float(np.max(Gamma)),
            "sum_Gamma_Sx": float(np.sum(Gamma)),
            "l1_alpha_Sz": float(np.sum(np.abs(alpha))),
            "deph_min_Sz": float(0.5 * g0 * np.min(alpha ** 2)),
            "deph_max_Sz": float(0.5 * g0 * np.max(alpha ** 2)),
            "deph_sum_Sz": float(0.5 * g0 * np.sum(alpha ** 2)),
            "rate_sigmaN_z_Sx": r_sx_end,
            "rate_sigmaMid_z_Sx": r_sx_mid,
            "rate_sigmaN_z_Sz": r_sz_end,
            "rate_sigmaN_z_Sz_w0": r_sz_end_w0,
            "rate_sigmaMid_z_Sz": r_sz_mid,
            "rate_sigmaMid_z_Sz_w0": r_sz_mid_w0,
        })
    return rows


def build_tfim(N: int, J: float = 1.0, h: float = 1.5) -> np.ndarray:
    dim = 1 << N
    H = np.zeros((dim, dim), dtype=np.float64)
    idx = np.arange(dim)
    zsum = np.zeros(dim, dtype=np.float64)
    for i in range(N):
        zsum += np.where(((idx >> (N - 1 - i)) & 1) == 0, 1.0, -1.0)
    H[idx, idx] = -h * zsum
    for i in range(N - 1):
        flip = (1 << (N - 1 - i)) | (1 << (N - 1 - (i + 1)))
        H[idx, idx ^ flip] -= J
    return H


def pauli_in_U(N: int, ops_dict: dict[int, str], U: np.ndarray) -> np.ndarray:
    dim = 1 << N
    rows = np.arange(dim)
    coeff = np.ones(dim, dtype=np.complex128)
    for site, ch in ops_dict.items():
        mask = 1 << (N - 1 - site)
        bit = (rows >> (N - 1 - site)) & 1
        if ch == "X":
            rows = rows ^ mask
        elif ch == "Z":
            coeff *= np.where(bit == 0, 1.0, -1.0)
        elif ch == "Y":
            coeff *= np.where(bit == 0, -1j, 1j)
            rows = rows ^ mask
    return U.conj().T @ (coeff[:, None] * U[rows, :])


def run_ed_case(N: int, coupling: str, dw: float = 0.0, J: float = 1.0, h: float = 1.5,
                beta: float = 1.0, gamma0: float = 1.0, nu_c: float = 10.0, full_algebra: bool = False):
    H = build_tfim(N, J, h)
    E, U = eigh(H)
    E = E - E[0]
    p = np.exp(-beta * E)
    p /= p.sum()
    sqp = np.sqrt(p)
    sqW = np.sqrt(np.outer(sqp, sqp))
    dim = 1 << N
    dE = E[None, :] - E[:, None]

    S_eig = pauli_in_U(N, {0: coupling}, U)
    nz_m, nz_n = np.where(np.abs(S_eig) > 1e-9)
    freqs = dE[nz_m, nz_n]
    order = np.argsort(freqs)
    nz_m, nz_n, freqs = nz_m[order], nz_n[order], freqs[order]
    tol = 1e-7 if dw == 0.0 else dw
    blocks = []
    start = 0
    for idx in range(1, len(freqs) + 1):
        if idx == len(freqs) or (freqs[idx] - freqs[start]) > tol:
            w_rep = float(np.mean(freqs[start:idx]))
            B = csr_matrix((S_eig[nz_m[start:idx], nz_n[start:idx]],
                            (nz_m[start:idx], nz_n[start:idx])), shape=(dim, dim))
            blocks.append((w_rep, B))
            start = idx

    block_data = []
    L_sig = np.zeros((dim, dim), dtype=np.complex128)
    for w, B in blocks:
        gw = gamma_ohmic(w, beta, gamma0, nu_c)
        Bd = B.conj().T.tocsr()
        BdB = (Bd @ B).tocsr()
        block_data.append((w, gw, B, Bd, BdB))
        Bp = B.multiply(p[None, :])
        L_sig += gw * ((Bp @ Bd).toarray() - 0.5 * (BdB.multiply(p[None, :]).toarray() + BdB.multiply(p[:, None]).toarray()))
    gibbs_defect = float(np.sum(np.linalg.svd(L_sig, compute_uv=False)))

    # Pinching commutator defect on a test Hermitian off-diagonal/diagonal operator:
    # Check max |[D^dag, Delta](O)| on basis!
    basis_ops = []
    op_min_sites = []
    op_is_B = []
    if full_algebra:
        for tup in product(("I", "X", "Y", "Z"), repeat=N - 1):
            if all(ch == "I" for ch in tup):
                continue
            ops_d = {i + 1: ch for i, ch in enumerate(tup) if ch != "I"}
            sites = sorted(ops_d.keys())
            basis_ops.append(pauli_in_U(N, ops_d, U))
            op_min_sites.append(sites[0])
            op_is_B.append(len(sites) == 1 or (len(sites) == 2 and sites[1] - sites[0] == 1))
    else:
        for i in range(1, N):
            for ch in ("X", "Y", "Z"):
                basis_ops.append(pauli_in_U(N, {i: ch}, U))
                op_min_sites.append(i)
                op_is_B.append(True)
        for i in range(1, N - 1):
            for p1 in ("X", "Y", "Z"):
                for p2 in ("X", "Y", "Z"):
                    basis_ops.append(pauli_in_U(N, {i: p1, i + 1: p2}, U))
                    op_min_sites.append(i)
                    op_is_B.append(True)

    op_min_sites = np.array(op_min_sites)
    op_is_B = np.array(op_is_B)
    M_tot = len(basis_ops)
    V = np.empty((M_tot, dim * dim), dtype=np.complex128)
    DV = np.empty((M_tot, dim * dim), dtype=np.complex128)
    pinch_comm_max = 0.0
    for k, O in enumerate(basis_ops):
        V[k] = (sqW * O).ravel()
        DO = np.zeros_like(O)
        for w, gw, B, Bd, BdB in block_data:
            OB = (B.T @ O.T).T
            DO += gw * (Bd @ OB - 0.5 * (BdB @ O + (BdB.T @ O.T).T))
        DV[k] = (sqW * DO).ravel()
        if k < 6:
            O_diag = np.diag(np.diag(O))
            DO_diag = np.zeros_like(O)
            for w, gw, B, Bd, BdB in block_data:
                OB = (B.T @ O_diag.T).T
                DO_diag += gw * (Bd @ OB - 0.5 * (BdB @ O_diag + (BdB.T @ O_diag.T).T))
            pinch_comm_max = max(pinch_comm_max, float(np.linalg.norm(DO_diag - np.diag(np.diag(DO)), "fro")))

    G_full = np.real(V @ V.conj().T)
    G_full = 0.5 * (G_full + G_full.T)
    M_raw = -np.real(V @ DV.conj().T)
    kms_asym = float(np.max(np.abs(M_raw - M_raw.T)))
    M_full = 0.5 * (M_raw + M_raw.T)

    # Global kernel: {I} for S=X, {I, P} for S=Z
    I_op = np.eye(dim, dtype=np.complex128)
    P_op = pauli_in_U(N, {i: "Z" for i in range(N)}, U)
    ker_ops = [I_op] if coupling == "X" else [I_op, P_op]
    K_vecs = np.array([(sqW * K).ravel() for K in ker_ops])
    KG = np.real(K_vecs @ K_vecs.conj().T)
    C_full = np.real(K_vecs @ V.conj().T)

    # Off-diagonal (coherent) projections of basis ops (only meaningful for strict dw=0 where [D^dag, Delta]=0)
    V_off = np.array([(sqW * (O - np.diag(np.diag(O)))).ravel() for O in basis_ops])
    G_off = 0.5 * (np.real(V_off @ V_off.conj().T) + np.real(V_off @ V_off.conj().T).T)
    DV_off = np.array([(sqW * (DV[k].reshape(dim, dim) / np.where(sqW > 0, sqW, 1.0) - np.diag(np.diag(DV[k].reshape(dim, dim) / np.where(sqW > 0, sqW, 1.0))))).ravel() for k in range(M_tot)])
    # Cleaner: compute DO_off directly from DV since off-diag of sqW*DO equals sqW*(DO_off)!
    DV_off_clean = np.empty_like(DV)
    mask_off = ~np.eye(dim, dtype=bool)
    for k in range(M_tot):
        arr = DV[k].reshape(dim, dim)
        DV_off_clean[k] = (arr * mask_off).ravel()
    M_off = -np.real(V_off @ DV_off_clean.conj().T)
    M_off = 0.5 * (M_off + M_off.T)

    def summarize(idx):
        Gs = G_full[np.ix_(idx, idx)]
        Ms = M_full[np.ix_(idx, idx)]
        Cs = C_full[:, idx]
        ev_raw = eigh(Ms, Gs, eigvals_only=True)
        # B cap K^perp
        Q = null_space(Cs)
        ev_int = eigh(Q.T @ Ms @ Q, Q.T @ Gs @ Q, eigvals_only=True)
        # Centered (B + K) cap K^perp
        Gc = Gs - Cs.T @ np.linalg.solve(KG, Cs)
        Gc = 0.5 * (Gc + Gc.T)
        ev_cent = eigh(Ms, Gc, eigvals_only=True)
        # Coherent off-diagonal projection O -> O^off (filter zero-norm off-diag modes)
        Gso = G_off[np.ix_(idx, idx)]
        Mso = M_off[np.ix_(idx, idx)]
        go_vals, go_vecs = eigh(Gso)
        keep = go_vals > 1e-10 * max(go_vals[-1], 1e-15)
        Uo = go_vecs[:, keep]
        ev_off = eigh(Uo.T @ Mso @ Uo, Uo.T @ Gso @ Uo, eigvals_only=True)
        return {
            "dim": int(len(idx)),
            "raw_sup": float(ev_raw[-1]),
            "raw_perp": float(ev_raw[0]),
            "orth_sup": float(ev_int[-1]),
            "orth_perp": float(ev_int[0]),
            "cent_sup": float(ev_cent[-1]),
            "cent_perp": float(ev_cent[0]),
            "off_sup": float(ev_off[-1]),
            "off_perp": float(ev_off[0]),
        }

    envelopes_B = {}
    envelopes_A = {}
    for eps in range(1, N):
        idx_B = np.where((op_min_sites >= eps) & op_is_B)[0]
        envelopes_B[str(eps)] = summarize(idx_B)
        if full_algebra:
            idx_A = np.where(op_min_sites >= eps)[0]
            envelopes_A[str(eps)] = summarize(idx_A)

    # Spatial delocalization w_{>d} of omega=0 block (for S=Z) and largest |omega| block (for both)
    deloc = {}
    if dw == 0.0:
        # omega = 0 block
        S0_eig = np.where(np.abs(dE) < 1e-7, S_eig, 0.0)
        S0_comp = U @ S0_eig @ U.conj().T
        n0 = float(np.linalg.norm(S0_comp, "fro"))
        if n0 > 1e-10:
            w_gt = {}
            for d in range(1, N):
                d1, d2 = 1 << d, 1 << (N - d)
                T = S0_comp.reshape(d1, d2, d1, d2)
                ptr = np.einsum("aibi->ab", T) / d2
                proj = np.kron(ptr, np.eye(d2))
                w_gt[str(d)] = float(np.linalg.norm(S0_comp - proj, "fro") / n0)
            deloc["omega_0"] = {"hs_norm_normalized": float(n0 / np.sqrt(dim)), "w_gt_d": w_gt}
        # dominant nonzero Bohr block (largest Frobenius norm with w > 0)
        pos_blocks = [(w, B) for w, B in blocks if w > 1e-7]
        if pos_blocks:
            w_dom, B_dom = max(pos_blocks, key=lambda wb: float(np.linalg.norm(wb[1].data)))
            Sd_comp = U @ B_dom.toarray() @ U.conj().T
            nd = float(np.linalg.norm(Sd_comp, "fro"))
            w_gt_d = {}
            for d in range(1, N):
                d1, d2 = 1 << d, 1 << (N - d)
                T = Sd_comp.reshape(d1, d2, d1, d2)
                ptr = np.einsum("aibi->ab", T) / d2
                proj = np.kron(ptr, np.eye(d2))
                w_gt_d[str(d)] = float(np.linalg.norm(Sd_comp - proj, "fro") / nd)
            deloc["dominant_pos_omega"] = {"omega": float(w_dom), "hs_norm_normalized": float(nd / np.sqrt(dim)), "w_gt_d": w_gt_d}

    return {
        "N": N,
        "coupling": coupling,
        "dw": dw,
        "n_blocks": len(blocks),
        "spectral_gap_HS": float(E[1] - E[0]),
        "gibbs_defect_L1": gibbs_defect,
        "kms_asymmetry_max": kms_asym,
        "pinching_comm_defect": pinch_comm_max,
        "envelopes_B": envelopes_B,
        "envelopes_A": envelopes_A if full_algebra else None,
        "delocalization": deloc,
    }


def main():
    out = {
        "parameters": {"J": 1.0, "h": 1.5, "beta": 1.0, "gamma0": 1.0, "nu_c": 10.0, "j0": 1},
        "bogoliubov_scaling": exact_bogoliubov_scaling([4, 5, 6, 7, 8, 10, 12, 16, 24, 32, 48]),
        "ed_strict": [],
        "ed_coarse_N6": [],
    }
    for N in [4, 5, 6]:
        for c in ["X", "Z"]:
            res = run_ed_case(N, c, dw=0.0, full_algebra=(N == 4))
            out["ed_strict"].append(res)
            print(f"[ED strict] N={N} S={c} nblk={res['n_blocks']} ||L(sig)||1={res['gibbs_defect_L1']:.2e} deloc={list(res['delocalization'].keys())}", flush=True)
            for eps, v in res["envelopes_B"].items():
                print(f"  eps={eps}: cent_sup={v['cent_sup']:.5f} cent_perp={v['cent_perp']:.5f} off_perp={v['off_perp']:.5f} raw_perp={v['raw_perp']:.5f}", flush=True)
            if res["delocalization"]:
                for k, dv in res["delocalization"].items():
                    print(f"  deloc[{k}]: {dv['w_gt_d']}", flush=True)

    for c in ["X", "Z"]:
        for dw in [0.05, 0.10]:
            res = run_ed_case(6, c, dw=dw, full_algebra=False)
            out["ed_coarse_N6"].append(res)
            print(f"[ED coarse N=6] S={c} dw={dw} nblk={res['n_blocks']} ||L(sig)||1={res['gibbs_defect_L1']:.2e} asym={res['kms_asymmetry_max']:.2e} pinch={res['pinching_comm_defect']:.2e}", flush=True)

    out_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "tfim_davies_diagnostics.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path}", flush=True)


if __name__ == "__main__":
    main()
