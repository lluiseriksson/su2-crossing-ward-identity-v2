# Verification Report — ARR-2026-3B7MWNSJS18TYAA4 v2

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization
- **Toolchain:** Lean `4.36.0` (core `Init`/`Std` only, zero Mathlib).
- **Files:** `lean/SU2CrossingWard.lean`, `lean/AuditAxioms.lean`.
- **Flags:** `-DwarningAsError=true`.
- **Result:** 37/37 theorems compiled cleanly with 0 `sorry`, 0 warnings, 0 `native_decide`, 0 custom axioms.
- **Axiom Audit:** Every audited theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]` (5 theorems use `[propext]` only; 4 theorems use `[propext, Quot.sound]` only).

## 2. AST-Audited Zero-Float Exact Python/SymPy Suite
- **AST Audit:** `python src/ast_zero_float_audit.py` PASSED (2 files, 0 float/complex literals, 0 `float()`/`evalf()` calls, 0 `numpy`/`scipy`/`math` imports).
- **Exact Suites:** `python src/exact_verify.py` PASSED all 5 suites and wrote `data/verification_certificates.json`:
  1. Cayley–Klein $\mathrm{SU}(2)\cong S^3$ homomorphism, Pauli Lie/anticommutator/Casimir/Killing algebra, trig curves $\gamma_a(t)$, and 9/9 distinct-edge commutators $[D_{1,a},D_{2,b}]=0$.
  2. General-$\mathrm{SU}(N)$ Fierz completeness ($N \in \{2,3,4,5\}$) and $\mathrm{SU}(2)$ single-trace closures across $W_{\mathrm{dir}}$, $W_{\mathrm{rev}}$, $W^{(-)}$, and $W_{\mathrm{split}}$.
  3. 2D singlet–triplet eigenbasis, minimal polynomial, exact iterated powers $M^k$ ($k=0,\dots,8$), and $\exp(sM)$.
  4. Exact Weyl-integral Peter–Weyl orthogonality ($0 \le n,m \le 4$), radial Pauli-Laplacian Casimirs $c_n = n(n+2)/4$, and exact $S^3$ polynomial-moment Haar IBP on $\mathrm{SU}(2)^2$ ($-5/32 = -\frac{1}{4}(-1/8) - \frac{1}{2}(3/8)$).
  5. Exact nested figure-eight 2D heat-kernel benchmark ($\kappa = 2$) and strict non-pointwise obstruction at $(I_2,I_2)$ plus rational witness ($-1/52 \neq 0$).
- **Pytest:** `pytest -W error -v` PASSED (6/6 tests).
