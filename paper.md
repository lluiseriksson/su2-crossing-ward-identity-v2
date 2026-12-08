AIRR.SCIENCE · ARR-2026-3B7MWNSJS18TYAA4 v2 [Mathematical Physics] 8 Dec 2026

Machine-Checked Finite-Edge SU(2) Crossing Ward
Identity: Pauli Generator Transfer, Singlet–Triplet
Closure, Iterated Ward Hierarchy, and Weak
Heat-Kernel Boundary
Lluis Eriksson
Independent Researcher, Östersund, Sweden
editor@airr.science

8 December 2026
Version 2 of ARR-2026-3B7MWNSJS18TYAA4

Abstract
We present a self-contained, formally verified treatment of the finite-edge SU(2) crossing Ward identity for fundamental Wilson trace words on arbitrary finite edge spaces
SU(2)E . This version 2 revision of ARR-2026-3B7MWNSJS18TYAA4 replaces the external
unpublished Mathlib dependencies and single-orientation scope of version 1 with complete proofs, a standalone zero-Mathlib Lean 4.36.0 formalization (37 audited theorems,
-DwarningAsError=true, zero sorry, zero warnings, zero native_decide, axioms strictly
within [propext, Classical.choice, Quot.sound]), and an AST-audited zero-float exact rational/symbolic Python/SymPy suite (5 suites, 6/6 pytest -W error). Six substantive results sharpen and extend version 1: (1) an explicit Cayley–Klein quaternion
realization SU(2) ∼
= S 3 , normalized Pauli generators Ta = iσa /2, one-parameter flows
γa (t) = exp(tTa ), entrywise matrix-word and dual-number jet differentiation, and commutativity [D1,a , D2,b ] = 0 for distinct edges e1 ̸= e2 ; (2) the exact general-SU(N ) Fierz
PN 2 −1
1
contraction a=1 trN (GTa HTa ) = − N2 trN (G) trN (H)+ 2N
trN (GH) (explicitly verified for
N ∈ {2, 3, 4, 5}) paired with SU(2) Cayley–Hamilton trace–skein closure across all four crossing/orientation words (Wdir , Wrev , opposite-orientation W (−) , and factorized two-loop Wsplit );
(3) identification of the exact 2-dimensional M12 -invariant subspace span{Wdir , Wrev } with
−1/2 
action matrix M = −1/4
, Clebsch–Gordan singlet–triplet diagonalization (λ0 = +3/4,
0
3/4
∆diag = 0 on E0 = Wrev ; λ1 = −1/4, ∆diag = −2 on E1 = Wdir + 12 Wrev ), exact allorders iterated Ward powers Mk12 Wdir = (− 41 )k Wdir + 12 ((− 14 )k − ( 34 )k )Wrev , and exact
exponential flow esM12 Wdir ; (4) dominated-flow two-step Haar integration by parts transferP3
ring a=1 D1,a D2,a from a density ρ to Wdir with coefficients (−1/4, −1/2), independently
certified by exact S 3 polynomial-moment integration on SU(2)2 (exact non-zero witness
−5/32 = − 14 (−1/8) − 21 (3/8)); (5) an exact analytical benchmark on the nested figure-eight
two-dimensional SU(2) heat-kernel model (E[Wdir ] = 12 (3e−2t1 − 1)e−3t2 /4 with exact zerocrossing threshold t∗1 = 12 ln 3, E[Wrev ] = e−3t2 /4 ), directly confirming both the crossing
Ward identity and the weak four-face area equation (2∂t2 − ∂t1 )E[Wdir ] = 12 E[Wdir ] + E[Wrev ]
with program heat-time factor κ = 2; and
P (6) a universal strict non-pointwise obstruction
theorem proving [(2∂t2 − ∂t1 )ρt1 ,t2 + 2 a D1,a D2,a ρt1 ,t2 ](I2 , I2 ) = −∂t1 ρt1 ,t2 (I2 , I2 ) > 0 for
all t1 , t2 > 0, complemented by an exact rational non-identity counterexample (residual
−1/52 ̸= 0). An explicit verification boundary ledger separates compiled Lean theorems, zerofloat SymPy certificates, analytic proofs, and the remaining open geometric input required
for a general planar Makeenko–Migdal area equation.

Contents
1 Introduction, Revision Summary, and Claim Boundary
1

2

2 Quaternion Realization of SU(2), Pauli Lie Algebra, and Crossing Flows
2.1 Cayley–Klein realization and Pauli generators . . . . . . . . . . . . . . . . . . . .
2.2 Crossing words, one-parameter Pauli flows, and distinct-edge commutativity . . .

3
3
5

3 General-SU(N ) Fierz Contraction and SU(2) Multi-Orientation Closure

6

4 Exact 2D Singlet–Triplet Subspace and Iterated Ward Hierarchy

8

5 Haar Integration by Parts and the Finite-Edge Crossing Ward Identity

9

6 Nested Figure-Eight Benchmark and Non-Pointwise Obstruction
6.1 Weyl integration, Peter–Weyl characters, and κ = 2 heat-time scaling . . . . . . .
6.2 Exact solution of the nested figure-eight crossing . . . . . . . . . . . . . . . . . .
6.3 Universal strict non-pointwise obstruction . . . . . . . . . . . . . . . . . . . . . .

11
11
11
12

7 Formal Architecture, Zero-Float Suite, and Reproducibility

13

8 Conclusion and Open Interface

14

A Audited Lean 4.36.0 Theorem Index (37 Declarations)

14

1

Introduction, Revision Summary, and Claim Boundary

The Makeenko–Migdal loop equation [11] expresses an alternating sum of face-area derivatives
around a transverse self-intersection of a Wilson loop in two-dimensional Yang–Mills theory as a
linear combination of the resolved loops obtained by reconnecting the strands at the crossing. In
the rigorous probabilistic constructions on the plane [10, 4] and on compact surfaces [3, 2, 13],
the local mechanism factorizes into two sharply distinct layers:
1. Geometric area-to-generator conversion: using Migdal heat-kernel convolution [12] and
extended gauge invariance of the embedded crossing holonomies, the alternating four-face
derivative At = ∂t1 − ∂t2 + ∂t3 − ∂t4 acting on the measure is weakly rewritten as a mixed
invariant Lie-algebraic derivative of the edge-space density ρt [4, Eq. (50)].
2. Finite-edge generator transfer and algebraic closure: two integrations by parts with
E
respect to product Haar measure µE
H on SU(N ) transfer the mixed Lie-algebra derivatives
from ρt onto the Wilson trace word, where the su(N ) Fierz completeness identity splits
the trace. For SU(2), the Cayley–Hamilton trace–skein identity eliminates double traces
altogether and closes linearly on single traces—the algebraic mechanism underlying both
exact 2D computations and modern finite-N loop-bootstrap approaches [9].
Version 1 of this record (ARR-2026-3B7MWNSJS18TYAA4) connected two separate machinechecked layers in an earlier Lean 4/Mathlib development—trace–skein closure [7] and Haar
integration by parts [8], alongside companion crossing-geometry modules [6, 5]—to compile a
single finite-edge SU(2) crossing Ward identity for the direct word Wdir . However, version 1
suffered from four structural limitations that prevented independent verification and obscured
the full mathematical structure: (a) its code depended on an unpublished external Mathlib
repository pinned to a release-candidate toolchain with 2,913 build jobs; (b) it treated only one
edge orientation (Wdir ) and did not identify the closed 2D representation-theoretic eigenstructure
or iterated Ward hierarchy; (c) it asserted the heat-time conversion factor κ = 2 and the
non-pointwise character of the four-face relation conceptually without any worked heat-kernel
calculation or explicit counterexample; and (d) it provided no public MIT repository, zero-float
symbolic suite, or continuous integration.

2

What is upgraded in Version 2. This revision resolves all four deficiencies while strictly
preserving version 1’s honest claim boundary:
• Complete self-containment and zero-Mathlib Lean 4.36.0 artifact: All 37 machinechecked theorems compile in a single standalone zero-Mathlib Lean 4.36.0 file (lean/
SU2CrossingWard.lean) under -DwarningAsError=true with zero sorry, zero warnings,
zero native_decide, and axioms verified strictly within [propext, Classical.choice,
Quot.sound] (lean/AuditAxioms.lean).
• General-SU(N ) comparison and full SU(2) multi-orientation closure: Section 3
proves the exact su(N ) Fierz contraction for arbitrary N ≥ 2 (verified symbolically for
N ∈ {2, 3, 4, 5}) and derives exact single-trace closures for all four crossing/orientation words
(Wdir , Wrev , opposite-orientation W (−) , and factorized two-loop Wsplit ).
• Exact 2D Clebsch–Gordan singlet–triplet diagonalization and iterated Ward
P
hierarchy: Section 4 shows that M12 = 3a=1 D2,a D1,a stabilizes span{Wdir , Wrev } with
−1/4 −1/2 
exact upper-triangular matrix M =
, diagonalizes it via the 12 ⊗ 21 = 0 ⊕ 1
0
3/4
singlet–triplet eigenbasis, and proves the closed-form k-th power Mk12 for all k ∈ N and exact
exponential flow esM12 .
• Exact S 3 Haar IBP verification and nested figure-eight heat-kernel benchmark:
Sections 5–6 verify Theorem 5.3 directly by exact rational S 3 polynomial-moment integration
on SU(2)2 (yielding −5/32 = − 14 (−1/8) − 12 (3/8)), solve the nested figure-eight 2D SU(2)
heat-kernel model in closed form to confirm κ = 2, and prove a universal strict non-pointwise
obstruction at (I2 , I2 ) for all t1 , t2 > 0 plus an explicit rational unit-quaternion witness.

2

Quaternion Realization of SU(2), Pauli Lie Algebra, and Crossing Flows

For any complex 2 × 2 matrix M ∈ M2 (C), denote its unnormalized trace by Tr(M ) = M00 + M11 ,
its normalized trace by
1
(1)
tr2 (M ) := Tr(M ),
2


d −b
and its classical adjugate by adj ac db = −c
a . On M2 (C), the identities M adj(M ) =
det(M ) I2 , M + adj(M ) = Tr(M ) I2 , and adj(AB) = adj(B) adj(A) hold unconditionally; when
det(M ) = 1 (in particular for M ∈ SU(2)), adj(M ) = M −1 .

2.1

Cayley–Klein realization and Pauli generators

Let H = {q0 + q1 i + q2 j + q3 k : qµ ∈ R} be Hamilton’s quaternions with i2 = j2 = k2 = ijk = −1,
P
conjugate q̄ = q0 − q1 i − q2 j − q3 k, and squared norm ∥q∥2 = 3µ=0 qµ2 . Define the standard Pauli
matrices
!
!
!
0 1
0 −i
1 0
σ1 =
,
σ2 =
,
σ3 =
,
1 0
i 0
0 −1
and the normalized skew-Hermitian Lie-algebra basis Ta := 2i σa ∈ su(2) (a ∈ {1, 2, 3}), explicitly
!

T1 =

0 i/2
,
i/2 0

!

T2 =

0
1/2
,
−1/2 0

!

T3 =

i/2
0
.
0 −i/2

(2)

Proposition 2.1 (Cayley–Klein homomorphism and Pauli Lie algebra). Define U : H → M2 (C)
by
!
q0 + iq1 q2 + iq3
U (q) := q0 I2 + 2q1 T3 + 2q2 T2 + 2q3 T1 =
.
(3)
−q2 + iq3 q0 − iq1
3

Table 1: Claim and verification-boundary ledger for ARR-2026-3B7MWNSJS18TYAA4 v2. Every
claim is assigned to its exact certification layer; open geometric items are strictly outside the
theorems proved here.
Mathematical Statement

Certification Layer

Exact Scope / Reference

∼
Cayley–Klein
SU(2)
=
3
S
homomorphism,
Pauli
Lie/anticommutator/Casimir/Killing
algebra
One-parameter trig flows γa (t) =
exp(tTa ), Lemma 2.1, [D1,a , D2,b ] = 0

Lean 4.36.0 (Thms 1–
18) + Zero-float SymPy
(Suite 1)

Universal over Z[i] / C; exact
Killing form B = −2I3

Analytic
proof
+
Lean 4.36.0 jets (Thms 19–
22) + SymPy (Suite 1)
General-SU(N ) Fierz contraction & Analytic
proof
+
Casimir sum csplit +ccontact = −CF (N ) Lean 4.36.0 (Thm 32) +
SymPy N = 2..5 (Suite 2)
Pointwise SU(2) single-trace closure for Lean 4.36.0 (Thms 23–
Wdir , Wrev , W (−) , Wsplit
28) + Zero-float SymPy
(Suite 2)
2D singlet–triplet eigenbasis, minimal Lean 4.36.0 (Thms 29–31,
poly, all-orders Mk12 (k ∈ N), esM12
all k ∈ N) + SymPy
(Suite 3)
Two-step Haar IBP transfer & Cross- Analytic DCT proof +
ing Ward Identity (Thm 5.3, Cor 5.4) Lean 4.36.0 abstract IBP
(Thms 33–34) + exact S 3
SymPy (Suite 4)
Nested figure-eight heat-kernel bench- Analytic
proof
+
mark (κ = 2) & strict non-pointwise Lean 4.36.0 (Thms 35–37)
obstruction
+
Zero-float
SymPy
(Suite 5)

Dual-number jets in Lean; real
cos / sin calculus in text &
SymPy
Exact for all N ≥ 2; tensor completeness checked N ≤ 5

General planar weak four-face identity
for arbitrary multi-crossing graphs

OPEN

Full Makeenko–Migdal area equation
on planar/compact surfaces

OPEN

Requires embedded crossing geometry & extended gauge invariance
Conditional on the preceding
open geometric assembly

Universal
for
all
G, H, A, B, U1 , U2 (det = 1
for H −1 = adj H)
Exact rational matrix powers by induction; exp(sM ) in
text/SymPy
Dominated-flow Bochner calculus proved analytically; linearity/IBP closure in Lean; exact
S 3 test −5/32 in SymPy
Exact closed-form expectations;
residual −∂t1 ρ(I2 , I2 ) > 0 for all
t1 , t2 > 0

Then for all p, q ∈ H and a, b ∈ {1, 2, 3}:
(i) U (pq) = U (p)U (q), det U (q) = ∥q∥2 , U (q)U (q)† = ∥q∥2 I2 , U (q̄) = U (q)† = adj(U (q)), and
∼
tr2 (U (q)) = q0 . In particular, U restricts to a Lie-group isomorphism S 3 −−→ SU(2).
(ii) Each Ta is traceless and skew-Hermitian (Tr(Ta ) = 0, Ta† = −Ta ), and satisfies
[Ta , Tb ] = −εabc Tc ,
1
Tr(Ta Tb ) = − δab ,
2

1
{Ta , Tb } = − δab I2 ,
2
1
tr2 (Ta Tb ) = − δab ,
4

3
X

3
Ta2 = − I2 ,
4
a=1

(4)

Bsu(2) (Ta , Tb ) = Tr(adTa adTb ) = −2δab , (5)

where ε123 = +1 is the Levi–Civita symbol.
Proof. Direct matrix expansion of (3) gives (iσ3 )(iσ2 ) = −σ3 σ2 = iσ1 and cyclic permutations,
matching ij = k; the determinant, unitarity, adjugate, and trace identities follow entrywise
(Lean Theorems 10–13). For (4), σa σb = δab I2 + iεabc σc implies Ta Tb = − 41 δab I2 − 12 εabc Tc ,
P
yielding the commutator, anticommutator, Casimir a Ta2 = − 43 I2 , and trace inner product
(Lean Theorems 14–18). From [Ta , Tb ] = −εabc Tc , the matrix entries (adTa )cb = −εabc give
P
Bsu(2) (Ta , Tb ) = c,d εadc εbcd = −2δab = 4 Tr(Ta Tb ).
4

2.2

Crossing words, one-parameter Pauli flows, and distinct-edge commutativity

Let E be a finite edge set, let e1 , e2 ∈ E be distinct (e1 ̸= e2 ), and write U = (Ue )e∈E ∈ SU(2)E .
Fix arbitrary background holonomies A, B ∈ SU(2) representing the complementary strand
segments between e1 and e2 , and set G(U ) := AUe1 , H(U ) := BUe2 . The direct and reverse
single-trace crossing words are
Wrev (U ) := tr2 AUe1 (BUe2 )−1 = tr2 (GH −1 ). (6)

Wdir (U ) := tr2 (AUe1 BUe2 ) = tr2 (GH),



We also consider the opposite-orientation crossing word W (−) (U ) := tr2 (AUe1 BUe−1
) (with
2
(−)

reverse partner Wrev (U ) := tr2 (AUe1 B −1 Ue−1
)) and the factorized two-loop word Wsplit (U ) :=
2
tr2 (AUe1 ) tr2 (BUe2 ).
For a ∈ {1, 2, 3} and t ∈ R, define the concrete one-parameter SU(2) curves with c(t) :=
cos(t/2) and s(t) := sin(t/2):
γa (t) := exp(tTa ) = c(t)I2 + 2s(t)Ta ∈ SU(2).

(7)

Explicitly,
!

γ1 (t) =

c(t) is(t)
,
is(t) c(t)

!

γ2 (t) =

c(t) s(t)
,
−s(t) c(t)

!

γ3 (t) =

c(t) + is(t)
0
.
0
c(t) − is(t)

Each γa satisfies γa (0) = I2 , γa (s + t) = γa (s)γa (t), det γa (t) = c(t)2 + s(t)2 = 1, γa (t)† = γa (−t),
and entrywise derivative γa′ (t) = γa (t)Ta (in particular γa′ (0) = Ta ). For e ∈ E, define the
right-multiplicative coordinate flow Re,γ : R × SU(2)E → SU(2)E by
(

Re,γ (t, U ) j :=


Ue γ(t), j = e,
Uj ,
j ̸= e.

(8)

For any differentiable f : SU(2)E → C, denote the right-invariant directional derivative along γa
at edge ek (k ∈ {1, 2}) by
(Dk,a f )(U ) :=


d
f Rek ,γa (t, U ) .
dt t=0

Lemma 2.2 (Entrywise matrix-word and inverse-word differentiation). Let γ : R → SU(2)
be entrywise differentiable at t = 0 with γ(0) = I2 and γ ′ (0) = X ∈ M2 (C). Then for all
P, Q ∈ M2 (C) and U0 ∈ SU(2):

d
tr2 P U0 γ(t)Q = tr2 (P U0 XQ),
dt t=0

(9)


d
tr2 P (U0 γ(t))−1 Q = − tr2 (P XU0−1 Q).
dt t=0

(10)

Proof. Expanding the two diagonal entries of P U0 γ(t)Q expresses tr2 (P U0 γ(t)Q) as an affine
linear combination of the four entries γ(t)ij , so linearity of scalar differentiation yields (9).
For (10), (U0 γ(t))−1 = γ(t)−1 U0−1 = adj(γ(t))U0−1 ; since γ(t)γ(t)−1 = I2 , differentiating at t = 0
gives (γ −1 )′ (0) = −X, and linearity yields (10). Both identities are also verified algebraically as
exact dual-number jets in M2 (Z[i])[ε]/(ε2 ) (Lean Theorems 19–21).
Theorem 2.3 (Certified crossing derivatives and distinct-edge commutativity). For every e1 ̸= e2
in E, A, B ∈ SU(2), U ∈ SU(2)E , and a, b ∈ {1, 2, 3}:
D1,a Wdir (U ) = tr2 (AUe1 Ta BUe2 ),

(11)

D2,b D1,a Wdir (U ) = D1,a D2,b Wdir (U ) = tr2 (AUe1 Ta BUe2 Tb ),

(12)

D2,b D1,a Wrev (U ) = D1,a D2,b Wrev (U ) = − tr2 (AUe1 Ta Tb Ue−1
B −1 ),
2
D2,b D1,a W (−) (U ) = D1,a D2,b W (−) (U ) = − tr2 (AUe1 Ta BTb Ue−1
).
2

(13)

In particular, [D1,a , D2,b ] = 0 on all smooth observables depending on (Ue1 , Ue2 ).
5

(14)

Proof. Since e1 ̸= e2 , the coordinate flows Re1 ,γa (s, ·) and Re2 ,γb (t, ·) act on disjoint coordinates
and commute: Re2 ,γb (t, Re1 ,γa (s, U )) = Re1 ,γa (s, Re2 ,γb (t, U )). Because each word is a smooth
(polynomial in entries of γa (s), γb (t)) function of (s, t), Schwarz’s theorem guarantees [D1,a , D2,b ] =
0. Applying Lemma 2.2 with γ = γa (and γ = γb ) and γa′ (0) = Ta yields (11)–(14). Note in (13)
that (BUe2 )−1 = Ue−1
B −1 , so the insertion −Tb to the left of Ue−1
lands directly adjacent to Ta
2
2
on the right of Ue1 (Lean Theorem 22; SymPy Suite 1).

3

General-SU(N ) Fierz Contraction and SU(2) Multi-Orientation
Closure

Before specializing to SU(2), we establish the exact finite-N Fierz contraction for SU(N ) to
isolate which part of the crossing identity is universal in N and which part is SU(2)-specific
single-trace closure.
Proposition 3.1 (General-SU(N ) Fierz contraction and Casimir consistency). Let N ≥ 2 and
N 2 −1
let {Ta }a=1
be a basis of su(N ) normalized by Tr(Ta Tb ) = − 12 δab . Then:
(i) Tensor completeness: For all 1 ≤ i, j, k, l ≤ N ,
2 −1
NX

(Ta )ij (Ta )kl = −

a=1

1
1
δil δjk − δij δkl .
2
N




(15)

(ii) Normalized crossing contraction: Writing trN (M ) := N1 Tr(M ), for all G, H ∈ MN (C),
2 −1
NX

trN (GTa HTa ) = csplit (N ) trN (G) trN (H) + ccontact (N ) trN (GH),

(16)

a=1
1
with csplit (N ) = − N2 and ccontact (N ) = 2N
.

(iii) Same-edge Casimir consistency: Setting H = IN in (16) yields
2 −1
NX

Ta2 = −CF (N ) IN ,

CF (N ) =

a=1


N2 − 1
= − csplit (N ) + ccontact (N ) .
2N

(17)

Proof. Equip MN (C) with the Hilbert–Schmidt inner product ⟨X, Y ⟩ = Tr(X † Y ). The N 2
√
2 −1
†
matrices { √1N IN } ∪ { 2 Ta }N
a=1 form an orthonormal basis of MN (C) (using Ta = −Ta and

Tr(Ta† Tb ) = − Tr(Ta Tb ) = 12 δab ). Expanding the rank-one matrix unit Eji in this basis gives Eji =
PN 2 −1
1
†
a=1 (Ta )ij Ta (using Tr(Ta Eji ) = −(Ta )ij ). Taking the (k, l) entry immediately
N δij IN − 2
gives (15). Contracting (15) with Gli Hjk and dividing by N gives
2 −1
NX

1
trN (GTa HTa ) = −
2N
a=1
=−



1
Tr(G) Tr(H) −
Tr(GH)
N



N
1
trN (G) trN (H) +
trN (GH).
2
2N
2

1
Setting H = IN gives a trN (GTa2 ) = − N2 + 2N
trN (G) = − N2N−1 trN (G) for all G, proving (17)
(Lean Theorem 32; explicitly verified entrywise via exact generalized Gell-Mann bases for
N ∈ {2, 3, 4, 5} in SymPy Suite 2; Table 2).

P



In ’t Hooft scaling (λ = g 2 N fixed as N → ∞), dividing (16) by N leaves the planar doubletrace splitting − 12 trN (G) trN (H) while the contact term + 2N1 2 trN (GH) vanishes at O(1/N 2 ).
At N = 2, the double-trace term is exact and reduces back to single traces by the SL(2, C)
Cayley–Hamilton skein identity.
6

Table 2: Exact finite-N Fierz crossing coefficients and fundamental Casimir CF (N ) verified in
Lean 4.36.0 (Theorem 32, all N ≥ 1) and entrywise in zero-float SymPy (Suite 2, N ∈ {2, 3, 4, 5}).
N

dim su(N ) = N 2 − 1

csplit (N ) = −N/2

ccontact (N ) = 1/(2N )

CF (N ) = (N 2 − 1)/(2N )

2
3
4
5

3
8
15
24

−1
−3/2
−2
−5/2

1/4
1/6
1/8
1/10

3/4
4/3
15/8
12/5

Theorem 3.2 (Complete pointwise SU(2) single-trace closure across orientations). Define
P
the Pauli-summed mixed crossing operator M12 := 3a=1 D2,a D1,a . For all e1 ̸= e2 in E,
A, B ∈ SU(2), and U ∈ SU(2)E (with G = AUe1 , H = BUe2 ):
(i) Cayley–Hamilton trace–skein identity:

1
tr2 (GH) + tr2 (GH −1 ) .
2

(18)

1
1
M12 Wdir (U ) = − Wdir (U ) − Wrev (U ).
4
2

(19)

tr2 (G) tr2 (H) =
(ii) Direct crossing word:

(iii) Reverse crossing resolution:
3
M12 Wrev (U ) = + Wrev (U ).
4

(20)

(iv) Opposite-orientation crossing word:
1
1 (−)
M12 W (−) (U ) = + W (−) (U ) + Wrev
(U ).
4
2

(21)

(v) Factorized two-loop word:
1
1
M12 Wsplit (U ) = − Wdir (U ) + Wrev (U ).
8
8

(22)

Proof. (i) For any H ∈ SL(2, C), H + H −1 = H + adj(H) = Tr(H)I2 = 2 tr2 (H)I2 . Leftmultiplying by G and applying tr2 gives 2 tr2 (G) tr2 (H) = tr2 (GH) + tr2 (GH −1 ) (Lean Theorems 5–8). (ii) By Theorem 2.3 and Proposition 3.1 at N = 2,
M12 Wdir =

3
X

tr2 (GTa HTa ) = − tr2 (G) tr2 (H) +

a=1

1
tr2 (GH).
4

Substituting (18) gives − 12 (tr2 (GH) + tr2 (GH −1 )) + 14 tr2 (GH) = − 14 Wdir − 12 Wrev (Lean Theorems 23 and 25). (iii) By (13) and (4),
M12 Wrev = −

3
X

tr2 (AUe1 Ta2 Ue−1
B −1 ) = −
2

a=1



3
3
−
tr2 (AUe1 Ue−1
B −1 ) = + Wrev
2
4
4


(Lean Theorem 26). (iv) By (14) and cyclicity of tr2 , M12 W (−) = − 3a=1 tr2 ((Ue−1
AUe1 )Ta BTa ).
2
1
1
−1
−1
Applying part (ii) with G̃ = Ue2 AUe1 and H̃ = B gives + 4 tr2 (G̃B) + 2 tr2 (G̃B ) = + 14 W (−) +
P

(−)
1
1
2 Wrev (Lean Theorem 27). (v) By (18), Wsplit = 2 (Wdir + Wrev ), so linearity with (ii)–(iii)
1
1
1
3
yields M12 Wsplit = 2 (− 4 Wdir − 2 Wrev ) + 4 Wrev = − 18 Wdir + 18 Wrev , matching the direct
P
Fierz computation a tr2 (GTa ) tr2 (HTa ) = − 14 tr2 (GH) + 14 tr2 (G) tr2 (H) (Lean Theorems 24

and 28).

7

4

Exact 2D Singlet–Triplet Subspace and Iterated Ward Hierarchy

A structural consequence missed in version 1 is that (19) and (20) together show that the crossing
operator M12 closes on a two-dimensional invariant subspace of observables, governed directly
by the SU(2) Clebsch–Gordan decomposition 12 ⊗ 12 = 0 ⊕ 1.
Theorem 4.1 (Singlet–triplet diagonalization of the crossing operator). Fix e1 ̸= e2 and
A, B ∈ SU(2), and set VA,B := spanC {Wdir , Wrev }. Denote the single-edge Pauli Laplacians
P
2
by ∆k := 3a=1 Dk,a
(k ∈ {1, 2}) and the total diagonal right-action Laplacian by ∆diag :=
P3
2
a=1 (D1,a + D2,a ) = ∆1 + ∆2 + 2M12 . Then:
(i) VA,B is invariant under M12 , ∆1 , ∆2 , and ∆diag , with exact column action
M12

Wdir
Wrev

!

!

!

Wdir
=M
,
Wrev

M :=

∆1 = ∆2 = − 34 I2 on VA,B , and ∆diag = − 32 I2 + 2M =

−1/4 −1/2
,
0
3/4
−2 −1
0 0



(23)

.

(ii) M satisfies the minimal polynomial identity (M + 14 I2 )(M − 34 I2 ) = 0 and is diagonalized by
the singlet–triplet eigenbasis
1
E0 := Wrev ,
E1 := Wdir + Wrev ,
(24)
2
which satisfy
3
M12 E0 = + E0 ,
∆diag E0 = 0 (spin-0 singlet, j = 0),
(25)
4
1
M12 E1 = − E1 ,
∆diag E1 = −2E1 (spin-1 triplet, j = 1).
(26)
4
Proof. Equation (23) combines (19) and (20). For the single-edge Laplacians, ∆1 Wdir =
P 2
3
2
a tr2 (AUe1 Ta BUe2 ) = − 4 Wdir , and identically for ∆2 Wdir , ∆1 Wrev , and ∆2 Wrev using
a Ta =
− 34 I2 . Since [D1,a , D2,a ] = 0 (Theorem 2.3), ∆diag = ∆1 + ∆2 + 2M12 = − 32 I2 + 2M . Direct
matrix multiplication verifies (M + 14 I2 )(M − 43 I2 ) = 0, M12 E0 = 34 E0 , ∆diag E0 = 0 (reflecting invariance of Wrev = tr2 (A(Ue1 Ue−1
)B −1 ) under diagonal right multiplication (Ue1 , Ue2 ) 7→
2
1
1
(Ue1 g, Ue2 g)), M12 E1 = (− 4 Wdir − 2 Wrev ) + 12 ( 34 Wrev ) = − 41 (Wdir + 12 Wrev ) = − 14 E1 , and
∆diag E1 = (− 32 − 21 )E1 = −2E1 = −j(j + 1)E1 at j = 1 (Lean Theorems 29–30; SymPy
Suite 3).
P

Theorem 4.2 (All-orders iterated crossing hierarchy and exponential flow). For every integer
k ≥ 0 and every s ∈ R,
(−1/4)k
0

M =
k

(−1/4)k − (3/4)k
(3/4)k

!

(27)

,

1
1 k
3 k
Wdir +
−
−
Wrev ,
2
4
4

1
esM12 Wdir = e−s/4 Wdir + e−s/4 − e3s/4 Wrev .
2
1
Proof. Since Wdir = E1 − 2 E0 and Wrev = E0 , Theorem 4.1 gives
Mk12 Wdir =

Mk12 Wdir =



1
−
4

k



1
E1 −
2

1
−
4

1
2

 k
3

4

"

k

1
E0 = −
4


k



  #

1
Wdir +
2

"

1
−
4

k

−

(28)
(29)

 k #
3

4

Wrev .

Inductive verification of (27) over exact rationals is machine-checked for all k ∈ N in Lean
P
sk
k
Theorem 31. Summing ∞
k=0 k! M (absolutely convergent for all s ∈ R) yields (29) (SymPy
Suite 3; Table 3 and Figure 1(a)).
8

Table 3: Exact rational weights in the iterated crossing identity Mk12 Wdir = cdir (k)Wdir +
crev (k)Wrev and singlet power (3/4)k for k = 0, . . . , 8 (verified in Lean Theorem 31 for all k ∈ N
and SymPy Suite 3).
k

cdir (k) = (−1/4)k

crev (k) = 12 ((−1/4)k − (3/4)k )

Singlet (3/4)k

0
1
2
3
4
5
6
7
8

1
−1/4
1/16
−1/64
1/256
−1/1024
1/4096
−1/16384
1/65536

0
−1/2
−1/4
−7/32
−5/32
−61/512
−91/1024
−547/8192
−205/4096

1
3/4
9/16
27/64
81/256
243/1024
729/4096
2187/16384
6561/65536

(a) Iterated Crossing Ward Weights k12Wdir

(b) Exact Machine-Checked Ward Chain & Open Boundary

cdir(k) = (−1/4)k (triplet decay)

1.00

crev(k) = 12 ((−1/4)k − (3/4)k)
Singlet eigenvalue (3/4)k on Wrev

Exact rational weight

0.75

OPEN: Extended Gauge Invariance
from Planar Crossing Geometry
(General multi-crossing loops)

OPEN (General): Weak 4-Face Identity
At[W] = −2 [(ΣaD1, aD2, aρ)W]
(Verified on nested fig-8, κ = 2)

VERIFIED (Analytic + Lean/SymPy):
Pauli Flows γa(t) & Two-Step
Haar IBP Transfer (a ∈ {1, 2, 3})
[D1, a, D2, b] = 0

VERIFIED (Lean 4.36.0 + SymPy):
Rank-2 Fierz + Cayley-Hamilton
Skein Closure & 2D Singlet-Triplet
Eigenbasis (λ = −1/4, + 3/4)

0.50
0.25
0.00
HEADLINE COMPILED WARD THEOREM (Thm 5.1 & Cor 5.2):

−0.25

∫(ΣaD1, aD2, aρ) Wdir dμHE = − 14 [Wdir] − 12 [Wrev]

−0.50

All-orders k12 hierarchy; exact nested fig-8 benchmark (κ = 2)

(−1/4, − 1/2)
(Ward Thm 5.1)

0

1

2

3

4

5

6

7

8

Iteration order k

Figure 1: (a) Exact rational weights cdir (k), crev (k), and (3/4)k in the iterated crossing Ward
hierarchy Mk12 Wdir (Theorem 4.2), showing rapid oscillatory triplet decay (−1/4)k versus slower
singlet decay (3/4)k . (b) Architecture of the verified finite-edge Ward chain and its explicit
boundary relative to the open general planar four-face identity.

5

Haar Integration by Parts and the Finite-Edge Crossing Ward
Identity

Equip SU(2)E with the normalized product Haar probability measure µE
e∈E µH . Because
H =
µH is right-invariant on SU(2), each coordinate flow Re,γa (t, ·) preserves µE
H : for every f ∈
L1 (SU(2)E , µE
)
and
t
∈
R,
H
N

Z
SU(2)E

f Re,γa (t, U ) dµE
H (U ) =


Z
SU(2)E

f (U ) dµE
H (U ).

(30)

Definition 5.1 (Dominated-flow regularity record). Let e ∈ E and a ∈ {1, 2, 3}. A pair of
measurable functions (f, g) on SU(2)E satisfies dominated-flow regularity along (e, a) if there exist
δ > 0, a constant C > 0, and measurable functions De,a f, De,a g such that for every U ∈ SU(2)E
and |t| < δ:
(a) t 7→ f (Re,γa (t, U )) and t 7→ g(Re,γa (t, U )) are differentiable on (−δ, δ) with derivatives at
t = 0 equal to (De,a f )(U ) and (De,a g)(U );
d
d
(b) |f (Re,γa (t, U ))| ≤ C, |g(Re,γa (t, U ))| ≤ C, | dt
f (Re,γa (t, U ))| ≤ C, and | dt
g(Re,γa (t, U ))| ≤
C.

9

Note that any smooth function ρ ∈ C 2 (SU(2)E ) (in particular any finite linear combination
of matrix coefficients or the positive-time heat-kernel density ρt for t > 0) automatically satisfies
Definition 5.1 on the compact manifold SU(2)E .
Lemma 5.2 (Single-step and two-step Haar generator transfer). If (f, g) satisfies Definition 5.1
along (e, a), then
Z

Z

(De,a f )(U ) g(U ) dµE
f (U ) (De,a g)(U ) dµE
H (U ) = −
H (U ).
SU(2)E
SU(2)E

(31)

Consequently, for distinct e1 , e2 ∈ E, if (D2,a ρ, W ) satisfies Definition 5.1 along (e1 , a) and
(ρ, D1,a W ) satisfies Definition 5.1 along (e2 , a), then the two minus signs cancel:
Z
SU(2)E

(D1,a D2,a ρ)(U ) W (U ) dµE
H (U ) =

Z
SU(2)E

ρ(U ) (D2,a D1,a W )(U ) dµE
H (U ).

(32)

Proof. Set F (t) := SU(2)E f (Re,γa (t, U )) g(Re,γa (t, U )) dµE
H (U ). By right-invariance (30), F (t) =
′
F (0) is constant, so F (0) = 0. On (−δ, δ), the product rule and the uniform bound in
d
Definition 5.1(b) dominate dt
[f (Re,γa (t, U ))g(Re,γa (t, U ))] ≤ 2C 2 ∈ L1 (µE
H ). By the dominated
convergence theorem (differentiation under the integral sign),
R

′

0 = F (0) =

Z

(De,a f )(U ) g(U ) + f (U ) (De,a g)(U ) dµE
H (U ),



SU(2)E



proving (31). Applying (31) first on e1 to (D2,a ρ, W ) and then on e2 to (ρ, D1,a W ) yields (32)
(abstract transfer formalized in Lean Theorem 33).
Theorem 5.3 (Finite-edge SU(2) crossing Ward identity). Let e1 ̸= e2 in E, A, B ∈ SU(2), and
suppose ρ : SU(2)E → C satisfies the six dominated-flow records of Lemma 5.2 (two transfers in
each Pauli direction a ∈ {1, 2, 3}) with W = Wdir . Then
3
X

Z
SU(2)E

!

D1,a D2,a ρ(U ) Wdir (U ) dµE
H (U )

(33)

a=1

1
1
=
ρ(U ) − Wdir (U ) − Wrev (U ) dµE
H (U ).
E
4
2
SU(2)




Z

Proof. By Definition 5.1(b), all six integrands (D1,a D2,a ρ)Wdir and ρ(D2,a D1,a Wdir ) are bounded
and measurable, hence integrable against the probability measure µE
H . Linearity of the integral
and three applications of (32) give
Z

3
X

!

D1,a D2,a ρ Wdir dµE
H =

Z

ρ (M12 Wdir ) dµE
H.

a=1

Substituting Theorem 3.2(ii) pointwise inside the right-hand integral yields (33) (abstract integral
closure formalized in Lean Theorem 34).
Corollary 5.4 (Iterated crossing Ward hierarchy). Let L12 :=
side mixed Pauli operator. For any ρ ∈ C 2k (SU(2)E ) (k ≥ 0),
Z
SU(2)E

=

P3

a=1 D1,a D2,a denote the density-

(Lk12 ρ)(U ) Wdir (U ) dµE
H (U )

Z
SU(2)E

ρ(U )

"

1
−
4

k

1
Wdir (U ) +
2

1
−
4



3
4

 k !

k

−

#

(34)

Wrev (U ) dµE
H (U ).

Proof. RBecause SU(2)E is compact
and ρ ∈ C 2k (SU(2)E ), induction on k applies Lemma 5.2 to
R
k
E
k
k
obtain (L12 ρ) Wdir dµH = ρ (M12 Wdir ) dµE
H , and Theorem 4.2 evaluates M12 Wdir .
10

Exact S 3 Haar-moment verification on SU(2)2 . Under the Cayley–Klein isomorphism
SU(2) ∼
= S 3 ⊂ R4 of Proposition 2.1, normalized Haar measure µH is the uniform probability
measure on S 3 , whose polynomial moments are exactly rational:
Z
S3

q02a q12b q22c q32d dµH (q) =

(2a − 1)!! (2b − 1)!! (2c − 1)!! (2d − 1)!!
,
2a+b+c+d (a + b + c + d + 1)!

(35)

and zero whenever any exponent is odd (cross-checked directly against the 3D Hopf-angle integral
sin(2α)
dα dβ dγ in SymPy Suite 4). Taking E = {1, 2}, A = B = I2 , and the smooth even
4π 2
test density ρeven (U1 , U2 ) := (1 + 2 tr2 (U1 )2 ) tr2 (U1−1 U2 ), direct integration of both sides of (33)
via (35) yields the exact non-zero rational values (SymPy Suite 4):
Z
SU(2)2

(L12 ρeven ) Wdir dµ2H = −

5
,
32

1
ρeven Wdir dµ2H = − ,
8
SU(2)2

Z

3
ρeven Wrev dµ2H = + ,
8
SU(2)2

Z

1
6
5
confirming − 14 − 81 − 21 83 = 32
− 32
= − 32
identically without floating-point arithmetic.



6



Nested Figure-Eight Benchmark and Non-Pointwise Obstruction

We now connect Theorem 5.3 quantitatively to the two-dimensional SU(2) Yang–Mills heat
kernel, verifying the exact heat-time conversion κ = 2 on a concrete planar crossing and proving
why the area-to-generator bridge cannot hold pointwise on densities.

6.1

Weyl integration, Peter–Weyl characters, and κ = 2 heat-time scaling

Every g ∈ SU(2) is conjugate to diag(eiθ , e−iθ ) with θ ∈ [0, π]. By the Weyl integration formula,
for any integrable class function f on SU(2),
Z
SU(2)

f (g) dµH (g) =

2
π

Z π
0

f (θ) sin2 θ dθ.

The irreducible characters χn (θ) := sin((n+1)θ)
= Un (cos θ) (n ∈ N, dimension dn = n + 1) form an
sin θ
P
orthonormal basis of L2class (SU(2), µH ). On class functions, the Pauli Laplacian ∆P := 3a=1 Da2
acts radially as ∆P f (θ) = 14 (f ′′ (θ) + 2 cot θ f ′ (θ)), giving exact Casimir eigenvalues
∆P χn = −cn χn ,

cn :=

n(n + 2)
4

(c0 = 0, c1 = 34 , c2 = 2, c3 = 15
4 , c4 = 6).

(36)

−cn t χ (g) (t > 0) solves ∂ K = ∆ K , whereas
The program heat kernel Kt (g) := ∞
n
t t
P t
n=0 (n + 1)e
Driver–Hall–Kemp [4] use heat time s solving ∂s Rs = 12 ∆P Rs with eigenvalues cDHK
= n(n+2)
=
n
8
1
c
(Lean
Theorem
35;
SymPy
Suite
4).
Thus
K
=
R
,
and
∂
=
2∂
,
giving
the
heat-time
t
2t
t
s
2 n
conversion factor κ = 2.

P

6.2

Exact solution of the nested figure-eight crossing

Consider the planar nested figure-eight loop with a single transverse self-intersection, enclosing
an inner disk of area t1 > 0, an outer annular crescent of area t2 > 0, and the unbounded exterior
of area t3 = ∞. Choosing two edges with holonomies U1 , U2 ∈ SU(2) such that the inner face
has holonomy V1 = U1 and the outer crescent has holonomy V2 = U1−1 U2 (so U2 = V1 V2 ), the
exact two-dimensional Yang–Mills density on SU(2)2 is
ρt1 ,t2 (U1 , U2 ) := Kt1 (U1 ) Kt2 (U1−1 U2 ),

11

(37)

and the crossing word with A = B = I2 is Wdir (U1 , U2 ) = tr2 (U1 U2 ) = tr2 (V12 V2 ), while its
reverse resolution is Wrev (U1 , U2 ) = tr2 (U1 U2−1 ) = tr2 (V2−1 ) = tr2 (V2 ). At this crossing, the
four adjacent face quadrants carry areas (t1 , t2 , ∞, t2 ), so the alternating four-face operator At
reduces to At = 2∂t2 − ∂t1 (with signs assigning + to the two t2 -quadrants and − to the t1 and
∞ quadrants).
Theorem 6.1 (Exact nested figure-eight benchmark and κ = 2 confirmation). For every
t1 , t2 > 0, under the exact 2D Yang–Mills density (37):
(i) The exact crossing and resolution expectations are
Et1 ,t2 [Wdir ] =


1 −2t1
3e
− 1 e−3t2 /4 ,
2

Et1 ,t2 [Wrev ] = e−3t2 /4 .

(38)

In particular, Et1 ,t2 [Wdir ] reverses sign at the exact inner area t∗1 = 12 ln 3 ≈ 0.5493, independently of t2 .
(ii) Both the finite-edge crossing Ward identity (Theorem 5.3) and the weak four-face Makeenko–
Migdal identity with κ = 2 hold in closed form:
Z


1
1
3
(L12 ρt1 ,t2 ) Wdir dµ2H = − Et1 ,t2 [Wdir ] − Et1 ,t2 [Wrev ] = − e−2t1 + 1 e−3t2 /4 , (39)
4
2
8
Z
1
(2∂t2 − ∂t1 )Et1 ,t2 [Wdir ] = −2
(L12 ρt1 ,t2 ) Wdir dµ2H = Et1 ,t2 [Wdir ] + Et1 ,t2 [Wrev ].
2
SU(2)2
(40)

SU(2)2

Proof. (i) Changing variables (U1 , U2 ) 7→R (V1 , V2 ) = (U1 , U1−1 U2 ) preserves µ2H by left-invariance
of µH . Since Kt is a class function and SU(2) χ1 (g)gij dµH (g) = 12 δij , we obtain
Z
SU(2)

Kt2 (V2 ) (V2 )ij dµH (V2 ) = e−3t2 /4 δij .

Hence E[Wrev ] = E[tr2 (V2 )] = e−3t2 /4 and E[Wdir ] = e−3t2 /4 E[tr2 (V12 )]. By the Chebyshev trace
identity Tr(V12 ) = Tr(V1 )2 −2 = χ2 (V1 )−χ0 (V1 ) (Lean Theorem 9), tr2 (V12 ) = 12 (χ2 (V1 )−χ0 (V1 )).
Integrating against Kt1 (V1 ) with c0 = 0, c2 = 2 and d0 = 1, d2 = 3 gives E[tr2 (V12 )] = 12 (3e−2t1 −1),
proving (38). (ii) Since ρt1 ,t2 ∈ C ∞ (SU(2)2 ) for t1 , t2 > 0, Theorem 5.3 immediately gives (39).
Directly differentiating (38) gives
3
(2∂t2 − ∂t1 )Et1 ,t2 [Wdir ] = − (3e−2t1 − 1) + 3e−2t1 e−3t2 /4
4

3 −2t1
1
= e
+ 1 e−3t2 /4 = E[Wdir ] + E[Wrev ],
4
2




matching −2 (L12 ρt1 ,t2 )Wdir dµ2H identically (Lean Theorem 36; SymPy Suite 5; Figure 2(a)).
In Driver–Hall–Kemp time sk = 2tk , the factor 2 cancels to (2∂s2 − ∂s1 )E[Wdir ] = 14 E[Wdir ] +
1
2 E[Wrev ].
R

6.3

Universal strict non-pointwise obstruction

Version 1 emphasized that the four-face identity (40) holds only weakly against crossing-certified
observables and must not be promoted to a pointwise identity on densities. The nested figure-eight
density (37) yields a two-line universal proof of this obstruction.
Theorem 6.2 (Strict non-pointwise obstruction). For the nested figure-eight heat-kernel density
ρt1 ,t2 (U1 , U2 ) = Kt1 (U1 )Kt2 (U1−1 U2 ), define the pointwise Makeenko–Migdal residual
Rt1 ,t2 (U1 , U2 ) := (2∂t2 − ∂t1 )ρt1 ,t2 (U1 , U2 ) + 2(L12 ρt1 ,t2 )(U1 , U2 ).
12

(a) Nested Figure-Eight Benchmark (κ = 2 Exact)

(b) Strict Pointwise Obstruction at (I2, I2) (t2 = 0.5)

[Wdir] (t2 = 0.2)

(2∂t2 − ∂t1 )[Wdir] (t2 = 0.8)

1.00
0.75
0.50
0.25
0.00

Truncation M = 2

103

[Wdir] (t2 = 0.8)

Residual −∂t1 ρt1, t2 (I2, I2) > 0

Expectation / area derivative

Truncation M = 1

(2∂t2 − ∂t1 )[Wdir] (t2 = 0.2)

1.25

Truncation M = 3
Full heat kernel (M = 12)

102

101

Zero crossing
t1* = 12 ln 3 ≈ 0.549

−0.25
−0.50
0.0

0.5

1.0

1.5

2.0

0.5

1.0

Inner face area t1

1.5

2.0

2.5

Inner face area t1

Figure 2: (a) Exact nested figure-eight expectation Et1 ,t2 [Wdir ] (reversing sign at t∗1 = 12 ln 3) and
alternating area derivative (2∂t2 − ∂t1 )E[Wdir ] = 12 E[Wdir ] + E[Wrev ] for t2 ∈ {0.2, 0.8}, confirming
κ = 2. (b) Exact pointwise residual Rt1 ,t2 (I2 , I2 ) = −∂t1 ρt1 ,t2 (I2 , I2 ) > 0 at t2 = 0.5 across
heat-kernel truncations M ∈ {1, 2, 3, 12}, illustrating Theorem 6.2.
Then at the identity configuration (U1 , U2 ) = (I2 , I2 ), for every t1 , t2 > 0:
Rt1 ,t2 (I2 , I2 ) = −∂t1 ρt1 ,t2 (I2 , I2 ) = Kt2 (I2 )

∞
X

(n + 1)2 cn e−cn t1 > 0.

(41)

n=1

Consequently, (2∂t2 − ∂t1 )ρt1 ,t2 ̸= −2L12 ρt1 ,t2 pointwise for all positive face areas (t1 , t2 ).
Proof. Under U2 7→ U2 γa (s), V2 = U1−1 U2 7→ V2 γa (s), so D2,a ρ = Kt1 (U1 )(Ra Kt2 )(V2 ). Under
U1 7→ U1 γa (r), V2 7→ γa (−r)V2 , so by the product rule
L12 ρt1 ,t2 (U1 , U2 ) =

3
X

(Ra Kt1 )(U1 )(Ra Kt2 )(V2 ) − Kt1 (U1 )

a=1

3
X

(La Ra Kt2 )(V2 ).

a=1

Because Kt2 is a class function (central), left and right directional derivatives agree (La Kt2 =
P
Ra Kt2 ), so a La Ra Kt2 = ∆P Kt2 = ∂t2 Kt2 . Moreover, since Kt (g −1 ) = Kt (g), every t-slice
s 7→ Kt (γa (s)) is even in s, forcing (Ra Kt )(I2 ) = 0 for all a ∈ {1, 2, 3}. Evaluating at (I2 , I2 )
therefore kills the cross-gradient term and yields L12 ρt1 ,t2 (I2 , I2 ) = −∂t2 ρt1 ,t2 (I2 , I2 ). Substituting
into Rt1 ,t2 (I2 , I2 ) cancels 2∂t2 ρ and leaves −∂t1 ρt1 ,t2 (I2 , I2 ), which is strictly positive since
Kt2 (I2 ) > 1 and every n ≥ 1 term (n + 1)2 cn e−cn t1 is strictly positive (Lean Theorem 37;
Figure 2(b)).
Remark 6.3 (Explicit rational non-identity counterexample). The obstruction is not confined to
3
(1)
(I2 , I2 ): for the fundamental n = 1 mode ρt1 ,t2 (U1 , U2 ) = e− 4 (t1 +t2 ) tr2 (U1 ) tr2 (U1−1 U2 ) evaluated
at the exact rational unit quaternions q1 = (3/5, 4/5, 0, 0) and q2 = (5/13, 0, 12/13, 0) (∥q1 ∥2 =
3
(1)
(1)
(1)
27
9
11
∥q2 ∥2 = 1), factoring out e− 4 (t1 +t2 ) gives ρsp = 65
, (2∂t2 − ∂t1 )ρsp = − 260
, L12 ρsp = 260
, and
27
11
1
non-zero residual − 260 + 2 · 260 = − 52 ̸= 0 (SymPy Suite 5).

7

Formal Architecture, Zero-Float Suite, and Reproducibility

The complete verification bundle is published under the MIT license (code/Lean/tests), CCBY-4.0 (manuscript), and CC0-1.0 (data/metadata) at https://github.com/lluiseriksson/
su2-crossing-ward-identity-v2 (release tag v1.0.0) with automated GitHub Actions CI
verifying both Lean 4.36.0 and the zero-float Python/SymPy suite on every push and release tag:
13

1. Standalone zero-Mathlib Lean 4.36.0 (modules lean/SU2CrossingWard.lean and
lean/AuditAxioms.lean): Compiles under Lean 4.36.0 [1] core (Init/Std) via
lean -DwarningAsError=true -o SU2CrossingWard.olean SU2CrossingWard.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

with zero Mathlib, zero sorry, zero warnings, and zero native_decide. All 37 audited
theorems depend strictly on standard logical axioms within [propext, Classical.choice,
Quot.sound] (5 theorems use only [propext]; 4 use only [propext, Quot.sound]). Appendix A lists every audited declaration verbatim.
2. AST-audited zero-float Python/SymPy suite (src/ast_zero_float_audit.py, src/
exact_verify.py, tests/test_su2_crossing_ward.py): An AST walker verifies zero
float/complex literals, zero float() casts, zero numpy/scipy/math imports, and zero
.evalf() calls across exact_verify.py and the test suite. Five exact suites (6/6 pytest
-W error) regenerate data/verification_certificates.json, certifying every symbolic
identity, table entry, S 3 Haar integral, and rational witness in this paper.

8

Conclusion and Open Interface

We have delivered a self-contained, formally verified finite-edge SU(2) crossing Ward framework
connecting Pauli generator differentiation, general-SU(N ) versus SU(2) Fierz–skein closure across
all four crossing orientations, the exact 2D Clebsch–Gordan singlet–triplet eigenstructure and
all-orders iterated Ward hierarchy, dominated-flow two-step Haar integration by parts, and an
exact nested figure-eight 2D heat-kernel benchmark that quantitatively confirms κ = 2 and
proves a universal strict non-pointwise obstruction at (I2 , I2 ).
The remaining bottleneck toward a fully mechanized Makeenko–Migdal area equation on
arbitrary planar or compact-surface graphs remains sharply localized: proving the weak four-face
area-to-generator identity for general embedded multi-crossing Wilson graphs from extended
gauge invariance of the surrounding face holonomies [4, 6]. Until that geometric assembly is
formalized in full generality, the theorems proved here certify the finite-dimensional crossing
Ward layer and the exact nested figure-eight benchmark, not a general Makeenko–Migdal area
theorem.

A

Audited Lean 4.36.0 Theorem Index (37 Declarations)

Every theorem below is compiled in lean/SU2CrossingWard.lean under Lean 4.36.0 (-DwarningAsError=
true, zero Mathlib) and audited via #print axioms in lean/AuditAxioms.lean. Axioms key:
P = [propext], PQ = [propext, Quot.sound], and PCQ = [propext, Classical.choice,
Quot.sound].
#

Lean Declaration

Axioms

Paper Correspondence

1
2
3
4
5

Mat2.tr_mul_comm
Mat2.mul_assoc
Mat2.det_mul
Mat2.adj_mul
Mat2.cayley_hamilton

PCQ
PCQ
PCQ
PCQ
PCQ

6
7
8
9
10

Mat2.add_adj_eq_tr_id
Mat2.mul_adj_eq_det_id
Mat2.trace_skein_exact
Mat2.chebyshev_trace_square
Quat.toMat2_mul

PCQ
PCQ
PCQ
PCQ
PCQ

Trace cyclicity Tr(AB) = Tr(BA)
Associativity in M2 (Z[i])
Determinant multiplicativity
Adjugate anti-multiplicativity
Cayley–Hamilton G2 − Tr(G)G +
det(G)I = 0
G + adj(G) = Tr(G)I
G adj(G) = det(G)I
Trace–skein identity (18)
Tr(V 2 ) = Tr(V )2 − 2 det(V ) (Thm 6.1)
Cayley–Klein homomorphism U (pq) =
U (p)U (q)

14

#

Lean Declaration

Axioms

Paper Correspondence

11
12
13
14
15
16
17
18
19
20
21
22

Quat.toMat2_det
Quat.toMat2_unitary
Quat.toMat2_tr
pauli_traceless_skew
pauli_commutators
pauli_anticommutators
pauli_casimir
pauli_trace_orthog
DualMat.jet_matrix_word_deriv
DualMat.invRightFlow_jet_inverse
DualMat.jet_inverse_word_deriv
distinct_edge_generators_commute

PCQ
PCQ
PCQ
P
P
P
P
P
PCQ
PCQ
PCQ
PCQ

23

fierz_rank2_exact

PCQ

24
25
26
27
28
29
30
31
32
33
34
35
36
37

fierz_split_exact
pointwise_single_trace_closure_dir
pointwise_closure_rev
pointwise_closure_opposite_orientation
pointwise_closure_split
crossing_matrix_minimal_poly
singlet_triplet_eigenbasis
iterated_crossing_matrix_exact
general_suN_fierz_casimir_sum
one_direction_double_transfer
su2_crossing_ward_closed
heat_time_kappa_two
nested_figure8_area_identity_exact
weak_not_pointwise_obstruction

PCQ
PCQ
PCQ
PCQ
PCQ
PQ
PQ
PCQ
PCQ
PQ
PQ
PCQ
PCQ
PCQ

det U (q) = ∥q∥2 (Prop 2.1(i))
Unitarity & U (q̄) = U (q)† = adj(U (q))
Tr(U (q)) = 2q0 (tr2 (U (q)) = q0 )
Ta traceless & skew-Hermitian
[Ta , Tb ] = −εabc Tc (4)
{Ta , Tb } = − 21 δab I2 (4)
P
T 2 = − 43 I2 (4)
a a
Tr(Ta Tb ) = − 12 δab (5)
Algebraic jet Lemma 2.2 (9)
Inverse flow jet consistency
Inverse-word jet Lemma 2.2 (10)
Commutativity [D1,a , D2,b ]
=
0
(Thm 2.3)
Rank-2 Fierz contraction (Prop 3.1, N =
2)
Factorized-trace Fierz identity
Direct closure (−1/4, −1/2) (19)
Reverse closure +3/4 (20)
Opposite-orientation (+1/4, +1/2) (21)
Factorized two-loop (−1/8, +1/8) (22)
(M + 14 I)(M − 43 I) = 0 (Thm 4.1)
Eigenbasis (E0 , E1 ) & ∆diag (Thm 4.1)
Closed-form M k for all k ∈ N (Thm 4.2)
csplit (N ) + ccontact (N ) = −CF (N ) (17)
Two-step IBP sign cancellation (Lem 5.2)
Headline crossing Ward closure (Thm 5.3)
κ = 2 Casimir spectrum cn = 2cDHK
n
Exact nested fig-8 area identity (Thm 6.1)
Strict non-pointwise residual > 0
(Thm 6.2)

References
[1] Leonardo de Moura and Sebastian Ullrich. The Lean 4 theorem prover and programming
language. In Automated Deduction – CADE 28, volume 12699 of Lecture Notes in Computer
Science, pages 625–635. Springer, 2021.
[2] Bruce K. Driver. A functional integral approach to the Makeenko–Migdal equations.
arXiv:1709.04041, 2019.
[3] Bruce K. Driver, Franck Gabriel, Brian C. Hall, and Todd Kemp. The Makeenko–Migdal
equation for Yang–Mills theory on compact surfaces. Communications in Mathematical
Physics, 352(3):967–978, 2017. arXiv:1602.03905.
[4] Bruce K. Driver, Brian C. Hall, and Todd Kemp. Three proofs of the Makeenko–Migdal
equation for Yang–Mills theory on the plane. Communications in Mathematical Physics,
351(2):741–774, 2017. arXiv:1601.06283.
[5] Lluis Eriksson. Exact two-dimensional SU(2) Yang–Mills in Lean: Weyl integration, heatkernel convolution, Migdal invariance, and the exact simple-loop area law. AIRR.SCIENCE,
https://airr.science/papers/ARR-2026-1DNF7Z9F579X8SQA/, 2026.
[6] Lluis Eriksson. Machine-checked extended gauge invariance at an SU(2) crossing: Four-edge
Wilson holonomy, Haar-preserving quotient coordinates, and reduction to the Ward chart.
AIRR.SCIENCE, https://airr.science/papers/ARR-2026-0JTZHGRV1C8G98TM/, 2026.

15

[7] Lluis Eriksson.
Machine-checked finite-SU(2) trace–skein closure for Makeenko–
Migdal crossing terms.
AIRR.SCIENCE, https://airr.science/papers/
ARR-2026-7C7E7PRA1Y8MNAWK/, 2026.
[8] Lluis Eriksson. Machine-checked Haar integration by parts on finite SU(2) edge spaces:
Pauli flows and two-generator transfer. AIRR.SCIENCE, https://airr.science/papers/
ARR-2026-2FKPJ10YES8A0TWE/, 2026.
[9] Vladimir Kazakov and Zechuan Zheng. Bootstrap for finite N lattice Yang–Mills theory.
arXiv:2404.16925, 2024.
[10] Thierry Lévy. The master field on the plane. Astérisque, 388:ix+201, 2017. arXiv:1112.2452.
[11] Yu. M. Makeenko and A. A. Migdal. Exact equation for the loop average in multicolor QCD.
Physics Letters B, 88(1–2):135–137, 1979.
[12] A. A. Migdal. Recursion equations in gauge field theories. Soviet Physics JETP, 42:413–418,
1975.
[13] Ambar Sengupta. Gauge theory on compact surfaces. Memoirs of the American Mathematical
Society, 126(600), 1997.

16

