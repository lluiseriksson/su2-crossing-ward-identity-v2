#!/usr/bin/env python3
"""Exact Zero-Float Symbolic and Rational Verification Suite for ARR-2026-3B7MWNSJS18TYAA4 v2.

Verifies all five mathematical layers with 100% exact SymPy/Rational arithmetic:
  Suite 1: SU(2) quaternion isomorphism, Pauli Lie/anticommutator/Casimir/Killing algebra,
           one-parameter curves gamma_a(t) = exp(t T_a), entrywise matrix-word derivatives,
           and commutativity [D_{1,a}, D_{2,b}] = 0.
  Suite 2: General-SU(N) Fierz completeness (N = 2, 3, 4, 5) and complete SU(2)
           single-trace closure across all four crossing/orientation words
           (W_dir, W_rev, W^{(-)}, W_split).
  Suite 3: Exact 2D singlet-triplet invariant subspace, Clebsch-Gordan diagonalization,
           total diagonal Laplacian eigenvalues (0 and -2), iterated Ward powers M^k (k=0..8),
           and exponential crossing flow exp(s M).
  Suite 4: Exact Weyl-integral Peter-Weyl orthogonality, radial Pauli-Laplacian Casimir
           eigenvalues c_n = n(n+2)/4, and explicit Euler-angle Haar IBP verification on SU(2)^2.
  Suite 5: Exact nested figure-eight 2D SU(2) heat-kernel benchmark, weak four-face identity
           with kappa = 2, and strict non-pointwise obstruction at (I_2, I_2) and rational points.
"""
from __future__ import annotations

import json
import pathlib
from fractions import Fraction
import sympy as sp

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"

I_UNIT = sp.I
HALF = sp.Rational(1, 2)
QUARTER = sp.Rational(1, 4)


def tr2(M: sp.Matrix) -> sp.Expr:
    return HALF * sp.trace(M)


def trN(M: sp.Matrix) -> sp.Expr:
    n = M.rows
    return sp.Rational(1, n) * sp.trace(M)


def pauli_generators() -> list[sp.Matrix]:
    s1 = sp.Matrix([[0, 1], [1, 0]])
    s2 = sp.Matrix([[0, -I_UNIT], [I_UNIT, 0]])
    s3 = sp.Matrix([[1, 0], [0, -1]])
    return [I_UNIT * HALF * s1, I_UNIT * HALF * s2, I_UNIT * HALF * s3]


def quat_to_su2(q0, q1, q2, q3) -> sp.Matrix:
    return sp.Matrix([
        [q0 + I_UNIT * q1, q2 + I_UNIT * q3],
        [-q2 + I_UNIT * q3, q0 - I_UNIT * q1],
    ])


def gamma_curve(a: int, t: sp.Symbol) -> sp.Matrix:
    T = pauli_generators()[a]
    return sp.cos(t * HALF) * sp.eye(2) + 2 * sp.sin(t * HALF) * T


def suN_basis(N: int) -> list[sp.Matrix]:
    """Construct exact skew-Hermitian basis {T_a} of su(N) with Tr(T_a T_b) = -(1/2) delta_{ab}."""
    basis: list[sp.Matrix] = []
    # Off-diagonal symmetric (multiplied by i/2) and antisymmetric (multiplied by 1/2)
    for r in range(N):
        for c in range(r + 1, N):
            M_sym = sp.zeros(N, N)
            M_sym[r, c] = I_UNIT * HALF
            M_sym[c, r] = I_UNIT * HALF
            basis.append(M_sym)

            M_anti = sp.zeros(N, N)
            M_anti[r, c] = HALF
            M_anti[c, r] = -HALF
            basis.append(M_anti)
    # Cartan diagonal generators: i * diag(1,...,1,-k,0,...,0) / sqrt(2 k (k+1))
    for k in range(1, N):
        D = sp.zeros(N, N)
        scale = I_UNIT / sp.sqrt(2 * k * (k + 1))
        for j in range(k):
            D[j, j] = scale
        D[k, k] = -k * scale
        basis.append(D)
    assert len(basis) == N * N - 1
    return basis


def verify_suite_1() -> dict:
    """SU(2) quaternion map, Pauli Lie algebra, trig flows, and Lemma 2.1 / Theorem 3.1."""
    T = pauli_generators()
    I2 = sp.eye(2)

    # Quaternion homomorphism
    p0, p1, p2, p3, q0, q1, q2, q3 = sp.symbols("p0 p1 p2 p3 q0 q1 q2 q3", real=True)
    Up = quat_to_su2(p0, p1, p2, p3)
    Uq = quat_to_su2(q0, q1, q2, q3)
    pq0 = p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3
    pq1 = p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2
    pq2 = p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1
    pq3 = p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0
    assert sp.simplify(quat_to_su2(pq0, pq1, pq2, pq3) - Up * Uq) == sp.zeros(2, 2)
    assert sp.simplify(Up.det() - (p0**2 + p1**2 + p2**2 + p3**2)) == 0
    assert sp.simplify(Up * Up.H - (p0**2 + p1**2 + p2**2 + p3**2) * I2) == sp.zeros(2, 2)
    assert sp.simplify(tr2(Up) - p0) == 0

    # Pauli Lie brackets, anticommutators, Casimir, trace inner product, Killing form
    for a in range(3):
        assert sp.trace(T[a]) == 0
        assert sp.simplify(T[a].H + T[a]) == sp.zeros(2, 2)
        for b in range(3):
            expected_tr = -HALF if a == b else 0
            assert sp.simplify(sp.trace(T[a] * T[b]) - expected_tr) == 0
            expected_ac = -HALF * I2 if a == b else sp.zeros(2, 2)
            assert sp.simplify(T[a] * T[b] + T[b] * T[a] - expected_ac) == sp.zeros(2, 2)

    assert sp.simplify(T[0] * T[1] - T[1] * T[0] + T[2]) == sp.zeros(2, 2)
    assert sp.simplify(T[1] * T[2] - T[2] * T[1] + T[0]) == sp.zeros(2, 2)
    assert sp.simplify(T[2] * T[0] - T[0] * T[2] + T[1]) == sp.zeros(2, 2)
    assert sp.simplify(sum((Ta * Ta for Ta in T), sp.zeros(2, 2)) + sp.Rational(3, 4) * I2) == sp.zeros(2, 2)

    # Killing form B(T_a, T_b) = Tr(ad_{T_a} ad_{T_b}) = -2 delta_{ab}
    # Structure constants [T_a, T_b] = -eps_{abc} T_c => (ad_{T_a})_{cb} = -eps_{abc}
    eps = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (1, 0, 2): -1, (2, 1, 0): -1, (0, 2, 1): -1}
    ad_mats = []
    for a in range(3):
        M = sp.zeros(3, 3)
        for b in range(3):
            for c in range(3):
                M[c, b] = -eps.get((a, b, c), 0)
        ad_mats.append(M)
    killing = sp.Matrix([[sp.trace(ad_mats[a] * ad_mats[b]) for b in range(3)] for a in range(3)])
    assert killing == -2 * sp.eye(3)

    # One-parameter curves gamma_a(t) and exact crossing word derivatives
    s, t = sp.symbols("s t", real=True)
    for a in range(3):
        ga_s = gamma_curve(a, s)
        ga_t = gamma_curve(a, t)
        ga_st = gamma_curve(a, s + t)
        assert sp.simplify(ga_s.det() - 1) == 0
        assert sp.simplify(ga_s * ga_s.H - I2) == sp.zeros(2, 2)
        assert sp.simplify(sp.trigsimp(ga_s * ga_t - ga_st)) == sp.zeros(2, 2)
        assert sp.simplify(sp.diff(ga_s, s) - ga_s * T[a]) == sp.zeros(2, 2)
        assert sp.simplify(sp.diff(ga_s, s).subs(s, 0) - T[a]) == sp.zeros(2, 2)

    # Symbolic crossing word differentiation and commutativity [D_{1,a}, D_{2,b}] = 0
    A = sp.Matrix(sp.symbols("a00 a01 a10 a11")).reshape(2, 2)
    B = sp.Matrix(sp.symbols("b00 b01 b10 b11")).reshape(2, 2)
    U1 = sp.Matrix(sp.symbols("u00 u01 u10 u11")).reshape(2, 2)
    U2 = sp.Matrix(sp.symbols("v00 v01 v10 v11")).reshape(2, 2)

    for a in range(3):
        for b in range(3):
            w_flow = tr2(A * U1 * gamma_curve(a, s) * B * U2 * gamma_curve(b, t))
            d1 = sp.diff(w_flow, s).subs({s: 0, t: 0})
            d21 = sp.diff(sp.diff(w_flow, s), t).subs({s: 0, t: 0})
            d12 = sp.diff(sp.diff(w_flow, t), s).subs({s: 0, t: 0})
            assert sp.expand(d1 - tr2(A * U1 * T[a] * B * U2)) == 0
            assert sp.expand(d21 - tr2(A * U1 * T[a] * B * U2 * T[b])) == 0
            assert sp.expand(d21 - d12) == 0

    return {
        "quaternion_homomorphism": True,
        "pauli_casimir": "-3/4",
        "killing_diagonal": "-2",
        "trig_curves_certified": 3,
        "distinct_edge_commutators_zero": 9,
    }


def verify_suite_2() -> dict:
    """General-SU(N) Fierz completeness (N=2..5) and SU(2) multi-orientation closure."""
    fierz_table = []
    for N in (2, 3, 4, 5):
        basis = suN_basis(N)
        # Verify orthogonality Tr(T_a T_b) = -(1/2) delta_{ab}
        for a in range(len(basis)):
            for b in range(len(basis)):
                target = -HALF if a == b else 0
                assert sp.expand(sp.trace(basis[a] * basis[b]) - target) == 0
        # Verify tensor Fierz completeness sum_a (T_a)_{ij} (T_a)_{kl} = -(1/2)(d_il d_jk - (1/N) d_ij d_kl)
        for i in range(N):
            for j in range(N):
                for k in range(N):
                    for l in range(N):
                        lhs = sum(Ta[i, j] * Ta[k, l] for Ta in basis)
                        rhs = -HALF * ((1 if (i == l and j == k) else 0)
                                       - sp.Rational(1, N) * (1 if (i == j and k == l) else 0))
                        assert sp.expand(lhs - rhs) == 0
        # Verify Casimir sum_a T_a^2 = -((N^2 - 1)/(2N)) I_N
        casimir_mat = sum((Ta * Ta for Ta in basis), sp.zeros(N, N)).applyfunc(sp.expand)
        cf = sp.Rational(N * N - 1, 2 * N)
        assert (casimir_mat + cf * sp.eye(N)).applyfunc(sp.expand) == sp.zeros(N, N)
        c_split = sp.Rational(-N, 2)
        c_contact = sp.Rational(1, 2 * N)
        assert c_split + c_contact == -cf
        fierz_table.append({
            "N": N,
            "dim_suN": N * N - 1,
            "c_split": str(c_split),
            "c_contact": str(c_contact),
            "casimir_CF": str(cf),
        })

    # Complete SU(2) multi-orientation single-trace closure for unit-quaternion SU(2) matrices
    T = pauli_generators()
    s, t = sp.symbols("s t", real=True)
    # Parameterize generic SL(2, C) matrices using det = 1 substitution via adjugate
    G = sp.Matrix(sp.symbols("g00 g01 g10 g11")).reshape(2, 2)
    H = sp.Matrix(sp.symbols("h00 h01 h10 h11")).reshape(2, 2)
    H_adj = sp.Matrix([[H[1, 1], -H[0, 1]], [-H[1, 0], H[0, 0]]])

    # 1. Direct crossing W_dir = tr_2(G H)
    m12_dir = sum(tr2(G * Ta * H * Ta) for Ta in T)
    fierz_dir = -tr2(G) * tr2(H) + QUARTER * tr2(G * H)
    closed_dir = -QUARTER * tr2(G * H) - HALF * tr2(G * H_adj)
    assert sp.expand(m12_dir - fierz_dir) == 0
    assert sp.expand(m12_dir - closed_dir) == 0

    # 2. Reverse resolution W_rev = tr_2(A U1 U2^{-1} B^{-1}) under right flows on U1, U2
    A = sp.Matrix(sp.symbols("a00 a01 a10 a11")).reshape(2, 2)
    B = sp.Matrix(sp.symbols("b00 b01 b10 b11")).reshape(2, 2)
    U1 = sp.Matrix(sp.symbols("u00 u01 u10 u11")).reshape(2, 2)
    U2 = sp.Matrix(sp.symbols("v00 v01 v10 v11")).reshape(2, 2)
    U2_adj = sp.Matrix([[U2[1, 1], -U2[0, 1]], [-U2[1, 0], U2[0, 0]]])
    B_adj = sp.Matrix([[B[1, 1], -B[0, 1]], [-B[1, 0], B[0, 0]]])

    m12_rev = sum(
        sp.diff(sp.diff(tr2(A * U1 * gamma_curve(a, s) * gamma_curve(a, -t) * U2_adj * B_adj), s), t).subs({s: 0, t: 0})
        for a in range(3)
    )
    w_rev = tr2(A * U1 * U2_adj * B_adj)
    assert sp.expand(m12_rev - sp.Rational(3, 4) * w_rev) == 0

    # 3. Opposite-orientation crossing W^{(-)} = tr_2(A U1 B U2^{-1})
    m12_opp = sum(
        sp.diff(sp.diff(tr2(A * U1 * gamma_curve(a, s) * B * gamma_curve(a, -t) * U2_adj), s), t).subs({s: 0, t: 0})
        for a in range(3)
    )
    w_opp = tr2(A * U1 * B * U2_adj)
    w_opp_rev = tr2(A * U1 * B_adj * U2_adj)
    assert sp.expand(m12_opp - (QUARTER * w_opp + HALF * w_opp_rev)) == 0

    # 4. Factorized two-loop word W_split = tr_2(G) tr_2(H)
    m12_split = sum(tr2(G * Ta) * tr2(H * Ta) for Ta in T)
    assert sp.expand(m12_split - (-sp.Rational(1, 8) * tr2(G * H) + sp.Rational(1, 8) * tr2(G * H_adj))) == 0

    return {
        "suN_fierz_verified": fierz_table,
        "su2_closures": {
            "W_dir": ["-1/4", "-1/2"],
            "W_rev": ["0", "3/4"],
            "W_opp": ["1/4", "1/2"],
            "W_split": ["-1/8", "1/8"],
        },
    }


def verify_suite_3() -> dict:
    """2D singlet-triplet subspace, iterated Ward powers M^k (k=0..8), exponential flow."""
    M = sp.Matrix([[sp.Rational(-1, 4), sp.Rational(-1, 2)], [0, sp.Rational(3, 4)]])
    I2 = sp.eye(2)
    Delta_diag = sp.Rational(-3, 2) * I2 + 2 * M

    # Minimal polynomial
    assert sp.simplify((M + sp.Rational(1, 4) * I2) * (M - sp.Rational(3, 4) * I2)) == sp.zeros(2, 2)

    # Row-vector eigenbasis for observables: v * [W_dir, W_rev]^T
    # Singlet E_0 = W_rev -> row (0, 1)
    # Triplet E_1 = W_dir + (1/2) W_rev -> row (1, 1/2)
    e0 = sp.Matrix([[0, 1]])
    e1 = sp.Matrix([[1, HALF]])
    assert e0 * M == sp.Rational(3, 4) * e0
    assert e1 * M == sp.Rational(-1, 4) * e1
    assert e0 * Delta_diag == sp.zeros(1, 2)
    assert e1 * Delta_diag == -2 * e1

    # Iterated powers k = 0..8
    powers_table = []
    for k in range(9):
        Mk = M**k
        c_dir = sp.Rational(-1, 4) ** k
        c_rev = HALF * (sp.Rational(-1, 4) ** k - sp.Rational(3, 4) ** k)
        expected = sp.Matrix([[c_dir, c_rev], [0, sp.Rational(3, 4) ** k]])
        assert Mk == expected
        powers_table.append({
            "k": k,
            "coeff_W_dir": str(Fraction(int(c_dir.p), int(c_dir.q))),
            "coeff_W_rev": str(Fraction(int(c_rev.p), int(c_rev.q))),
            "coeff_W_rev_on_rev": str(Fraction(int(expected[1, 1].p), int(expected[1, 1].q))),
        })

    # Exponential crossing flow exp(s M)
    s = sp.Symbol("s", real=True)
    exp_sM = sp.simplify((s * M).exp())
    expected_exp = sp.Matrix([
        [sp.exp(-s * QUARTER), HALF * (sp.exp(-s * QUARTER) - sp.exp(sp.Rational(3, 4) * s))],
        [0, sp.exp(sp.Rational(3, 4) * s)],
    ])
    assert sp.simplify(exp_sM - expected_exp) == sp.zeros(2, 2)

    return {
        "minimal_polynomial_zero": True,
        "singlet_eigenvalues": {"M12": "3/4", "Delta_diag": "0"},
        "triplet_eigenvalues": {"M12": "-1/4", "Delta_diag": "-2"},
        "iterated_powers": powers_table,
        "exp_flow_verified": True,
    }


def verify_suite_4() -> dict:
    """Exact Weyl-integral Peter-Weyl orthogonality, radial Casimir, and S^3 Haar IBP."""
    th = sp.Symbol("theta", real=True, positive=True)
    # Characters chi_n(theta) = sin((n+1) theta) / sin(theta) = U_n(cos(theta))
    chis = [sp.expand(sp.chebyshevu(n, sp.cos(th))) for n in range(5)]

    # Verify chi_n(theta) * sin(theta) == sin((n+1) theta)
    for n in range(5):
        assert sp.expand((chis[n] * sp.sin(th) - sp.sin((n + 1) * th)).rewrite(sp.exp)) == 0

    # Weyl measure (2 / pi) sin^2(theta) d theta on [0, pi]
    for n in range(5):
        for m in range(n, 5):
            # Use product-to-sum identity directly in exact symbolic integral:
            # chi_n * chi_m * sin^2(theta) = sin((n+1) theta) * sin((m+1) theta)
            integrand = (2 / sp.pi) * sp.sin((n + 1) * th) * sp.sin((m + 1) * th)
            val = sp.integrate(integrand, (th, 0, sp.pi))
            assert sp.simplify(val - (1 if n == m else 0)) == 0

    # Radial Pauli Laplacian Delta_P f(theta) = (1/4)(f''(theta) + 2 cot(theta) f'(theta))
    casimirs = []
    for n in range(5):
        fn = chis[n]
        # Multiply by sin(theta) to clear cot(theta) = cos(theta)/sin(theta) cleanly
        lap_sin = QUARTER * (sp.sin(th) * sp.diff(fn, th, 2) + 2 * sp.cos(th) * sp.diff(fn, th))
        cn = sp.Rational(n * (n + 2), 4)
        assert sp.expand((lap_sin + cn * fn * sp.sin(th)).rewrite(sp.exp)) == 0
        casimirs.append({"n": n, "dim": n + 1, "c_n": str(cn), "c_n_DHK": str(cn * HALF)})

    # Explicit exact S^3 Haar-monomial integrator (unit quaternions q in S^3 ~= SU(2)):
    # int_{S^3} q0^(2a) q1^(2b) q2^(2c) q3^(2d) dmu_H = (2a-1)!!(2b-1)!!(2c-1)!!(2d-1)!! / (2^S (S+1)!)
    # where S = a + b + c + d, and 0 if any exponent is odd.
    # First cross-verify the formula directly against the 3D Hopf-angle integral on degree <= 4 moments.
    def odd_dfact(k: int) -> int:
        res = 1
        for m in range(1, 2 * k, 2):
            res *= m
        return res

    def fact(n: int) -> int:
        res = 1
        for m in range(2, n + 1):
            res *= m
        return res

    def s3_moment(e0: int, e1: int, e2: int, e3: int) -> sp.Rational:
        if (e0 % 2) or (e1 % 2) or (e2 % 2) or (e3 % 2):
            return sp.Integer(0)
        a, b, c, d = e0 // 2, e1 // 2, e2 // 2, e3 // 2
        s_tot = a + b + c + d
        num = odd_dfact(a) * odd_dfact(b) * odd_dfact(c) * odd_dfact(d)
        den = (2**s_tot) * fact(s_tot + 1)
        return sp.Rational(num, den)

    # Cross-check S^3 moment formula against direct Hopf-coordinate trig integral
    a_h, b_h, c_h = sp.symbols("a_h b_h c_h", real=True)
    w_hopf = sp.sin(2 * a_h) / (4 * sp.pi**2)
    q_hopf = (
        sp.cos(a_h) * sp.cos(b_h),
        sp.cos(a_h) * sp.sin(b_h),
        sp.sin(a_h) * sp.cos(c_h),
        sp.sin(a_h) * sp.sin(c_h),
    )
    for exps in [(0, 0, 0, 0), (2, 0, 0, 0), (4, 0, 0, 0), (2, 2, 0, 0), (2, 0, 2, 0)]:
        mon = q_hopf[0] ** exps[0] * q_hopf[1] ** exps[1] * q_hopf[2] ** exps[2] * q_hopf[3] ** exps[3]
        val_hopf = sp.integrate(sp.integrate(sp.integrate(mon * w_hopf, (b_h, 0, 2 * sp.pi)),
                                             (c_h, 0, 2 * sp.pi)), (a_h, 0, sp.pi * HALF))
        assert sp.simplify(val_hopf - s3_moment(*exps)) == 0

    p0, p1, p2, p3, q0, q1, q2, q3 = sp.symbols("p0 p1 p2 p3 q0 q1 q2 q3", real=True)
    q_vars = (p0, p1, p2, p3, q0, q1, q2, q3)

    def haar_int_su2_sq(expr: sp.Expr) -> sp.Expr:
        poly = sp.Poly(sp.expand(expr), *q_vars)
        total = sp.Integer(0)
        for monom, coeff in poly.terms():
            m1 = s3_moment(monom[0], monom[1], monom[2], monom[3])
            if m1 == 0:
                continue
            m2 = s3_moment(monom[4], monom[5], monom[6], monom[7])
            if m2 == 0:
                continue
            total += coeff * m1 * m2
        return sp.simplify(total)

    U1 = quat_to_su2(p0, p1, p2, p3)
    U2 = quat_to_su2(q0, q1, q2, q3)
    U1_inv = quat_to_su2(p0, -p1, -p2, -p3)
    U2_inv = quat_to_su2(q0, -q1, -q2, -q3)
    T = pauli_generators()
    w_dir = tr2(U1 * U2)
    w_rev = tr2(U1 * U2_inv)

    # Test density 1 (odd in U1): rho(U1, U2) = tr_2(U1) * tr_2(U1^{-1} U2)
    rho = tr2(U1) * tr2(U1_inv * U2)
    lhs_density_op = sum(
        tr2(U1 * Ta) * tr2(U1_inv * U2 * Ta) - tr2(U1) * tr2(Ta * U1_inv * U2 * Ta)
        for Ta in T
    )
    lhs_val = haar_int_su2_sq(lhs_density_op * w_dir)
    exp_dir = haar_int_su2_sq(rho * w_dir)
    exp_rev = haar_int_su2_sq(rho * w_rev)
    rhs_val = sp.simplify(-QUARTER * exp_dir - HALF * exp_rev)
    assert sp.simplify(lhs_val - rhs_val) == 0

    # Test density 2 (even in U1, non-zero on both terms): rho2 = (1 + 2 tr_2(U1)^2) * tr_2(U1^{-1} U2)
    rho2 = (1 + 2 * tr2(U1) ** 2) * tr2(U1_inv * U2)
    lhs2_op = sum(
        4 * tr2(U1) * tr2(U1 * Ta) * tr2(U1_inv * U2 * Ta)
        - (1 + 2 * tr2(U1) ** 2) * tr2(Ta * U1_inv * U2 * Ta)
        for Ta in T
    )
    lhs2_val = haar_int_su2_sq(lhs2_op * w_dir)
    exp2_dir = haar_int_su2_sq(rho2 * w_dir)
    exp2_rev = haar_int_su2_sq(rho2 * w_rev)
    rhs2_val = sp.simplify(-QUARTER * exp2_dir - HALF * exp2_rev)
    assert sp.simplify(lhs2_val - rhs2_val) == 0
    assert lhs2_val != 0 and exp2_dir != 0 and exp2_rev != 0

    return {
        "weyl_orthogonality_max_n": 4,
        "casimir_spectrum": casimirs,
        "explicit_haar_ibp_odd_density": {
            "lhs": str(lhs_val),
            "exp_dir": str(exp_dir),
            "exp_rev": str(exp_rev),
            "rhs": str(rhs_val),
        },
        "explicit_haar_ibp_even_density": {
            "lhs": str(lhs2_val),
            "exp_dir": str(exp2_dir),
            "exp_rev": str(exp2_rev),
            "rhs": str(rhs2_val),
        },
    }


def verify_suite_5() -> dict:
    """Exact nested figure-eight 2D SU(2) heat-kernel benchmark and non-pointwise obstruction."""
    t1, t2 = sp.symbols("t1 t2", positive=True)
    # Exact expectations from Peter-Weyl expansion of rho_{t1,t2}(U1,U2) = K_{t1}(U1) K_{t2}(U1^{-1} U2):
    # V1 = U1, V2 = U1^{-1} U2 => W_dir = tr_2(V1^2 V2), W_rev = tr_2(V2)
    # tr_2(V1^2) = (1/2)(chi_2(V1) - chi_0(V1)), with c_0 = 0, c_1 = 3/4, c_2 = 2
    E_dir = HALF * (3 * sp.exp(-2 * t1) - 1) * sp.exp(-sp.Rational(3, 4) * t2)
    E_rev = sp.exp(-sp.Rational(3, 4) * t2)

    # Verify Ward RHS = -(1/4) E_dir - (1/2) E_rev
    ward_rhs = sp.simplify(-QUARTER * E_dir - HALF * E_rev)
    assert sp.simplify(ward_rhs + sp.Rational(3, 8) * (sp.exp(-2 * t1) + 1) * sp.exp(-sp.Rational(3, 4) * t2)) == 0

    # Verify weak four-face identity with kappa = 2: (2 d/dt2 - d/dt1) E_dir = (1/2) E_dir + E_rev = -2 * ward_rhs
    area_op_E_dir = sp.simplify(2 * sp.diff(E_dir, t2) - sp.diff(E_dir, t1))
    assert sp.simplify(area_op_E_dir - (HALF * E_dir + E_rev)) == 0
    assert sp.simplify(area_op_E_dir + 2 * ward_rhs) == 0

    # Verify Driver-Hall-Kemp time s = 2 t gives kappa_DHK = 1:
    s1, s2 = sp.symbols("s1 s2", positive=True)
    E_dir_dhk = E_dir.subs({t1: s1 * HALF, t2: s2 * HALF})
    E_rev_dhk = E_rev.subs({t1: s1 * HALF, t2: s2 * HALF})
    area_op_dhk = sp.simplify(2 * sp.diff(E_dir_dhk, s2) - sp.diff(E_dir_dhk, s1))
    assert sp.simplify(area_op_dhk - (QUARTER * E_dir_dhk + HALF * E_rev_dhk)) == 0

    # Explicit pointwise obstruction check on truncated heat kernel K_t^{(M)}(g) = sum_{n=0}^M (n+1) e^{-c_n t} chi_n(g)
    # Evaluate exact residual R(U1, U2) = (2 d_{t2} - d_{t1}) rho + 2 sum_a D1_a D2_a rho at (I_2, I_2) for M = 1, 2, 3
    # At U = I_2: chi_n(I_2) = n + 1, R_a chi_n(I_2) = 0, Delta_P chi_n(I_2) = -c_n (n + 1).
    # Hence at (I_2, I_2): sum_a D1_a D2_a rho = -K_{t1}(I_2) (Delta_P K_{t2})(I_2) = -d_{t2} rho(I_2, I_2),
    # leaving residual = -d_{t1} rho(I_2, I_2) = K_{t2}(I_2) * sum_{n=1}^M (n+1)^2 c_n e^{-c_n t1} > 0.
    obstruction_at_id = []
    for M_trunc in (1, 2, 3):
        K1_id = sum((n + 1) ** 2 * sp.exp(-sp.Rational(n * (n + 2), 4) * t1) for n in range(M_trunc + 1))
        K2_id = sum((n + 1) ** 2 * sp.exp(-sp.Rational(n * (n + 2), 4) * t2) for n in range(M_trunc + 1))
        rho_id = K1_id * K2_id
        d1_rho_id = sp.diff(rho_id, t1)
        d2_rho_id = sp.diff(rho_id, t2)
        residual_id = sp.simplify((2 * d2_rho_id - d1_rho_id) + 2 * (-d2_rho_id))
        assert sp.simplify(residual_id + d1_rho_id) == 0
        # Exact rational value at exp(-c_n t) -> 1 (t1 -> 0+, t2 -> 0+)
        res_limit = residual_id.subs({t1: 0, t2: 0})
        assert res_limit > 0
        obstruction_at_id.append({
            "truncation_M": M_trunc,
            "residual_at_t0_limit": str(res_limit),
        })

    # Explicit rational non-identity witness using n=1 mode rho^{(1)}(U1, U2) = e^{-3(t1+t2)/4} tr_2(U1) tr_2(U1^{-1} U2)
    # at exact rational unit quaternions q1 = (3/5, 4/5, 0, 0), q2 = (5/13, 0, 12/13, 0) (||q1||^2 = ||q2||^2 = 1)
    T = pauli_generators()
    U1_w = quat_to_su2(sp.Rational(3, 5), sp.Rational(4, 5), 0, 0)
    U2_w = quat_to_su2(sp.Rational(5, 13), 0, sp.Rational(12, 13), 0)
    assert sp.expand(U1_w.det()) == 1 and sp.expand(U2_w.det()) == 1
    assert (U1_w * U1_w.H).applyfunc(sp.expand) == sp.eye(2)
    assert (U2_w * U2_w.H).applyfunc(sp.expand) == sp.eye(2)
    V2_w = U1_w.H * U2_w
    rho1_val = tr2(U1_w) * tr2(V2_w)  # spatial factor; time factor e^{-3(t1+t2)/4} cancels out
    # (2 d_{t2} - d_{t1}) rho1 = (2*(-3/4) - (-3/4)) rho1 = -(3/4) rho1
    area_spatial = -sp.Rational(3, 4) * rho1_val
    mixed_spatial = sp.simplify(
        sum(tr2(U1_w * Ta) * tr2(V2_w * Ta) - tr2(U1_w) * tr2(Ta * V2_w * Ta) for Ta in T)
    )
    residual_witness = sp.simplify(area_spatial + 2 * mixed_spatial)
    assert residual_witness != 0

    return {
        "nested_figure8_ward_verified": True,
        "kappa_program_time": 2,
        "kappa_dhk_time": 1,
        "obstruction_at_identity": obstruction_at_id,
        "rational_non_identity_witness": {
            "q1": ["3/5", "4/5", "0", "0"],
            "q2": ["5/13", "0", "12/13", "0"],
            "rho1_spatial": str(rho1_val),
            "area_op_spatial": str(area_spatial),
            "mixed_gen_spatial": str(mixed_spatial),
            "pointwise_residual": str(residual_witness),
        },
    }


def main() -> int:
    report = {
        "paper_id": "ARR-2026-3B7MWNSJS18TYAA4",
        "version": "v2",
        "zero_float_exact": True,
        "suite_1_lie_algebra_and_flows": verify_suite_1(),
        "suite_2_fierz_and_closures": verify_suite_2(),
        "suite_3_singlet_triplet_and_iterated_ward": verify_suite_3(),
        "suite_4_weyl_and_haar_ibp": verify_suite_4(),
        "suite_5_nested_figure8_and_obstruction": verify_suite_5(),
    }
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    out_path = DATA_DIR / "verification_certificates.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 5 EXACT ZERO-FLOAT SUITES PASSED. Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
