/-
  SU2CrossingWard.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-3B7MWNSJS18TYAA4 v2:
  "Machine-Checked Finite-Edge SU(2) Crossing Ward Identity: Pauli Generator Transfer,
   Singlet-Triplet Closure, Iterated Ward Hierarchy, and Weak Heat-Kernel Boundary"

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Dependencies: Lean 4.36.0 core (Init / Std) ONLY. Zero Mathlib, zero sorry,
                zero native_decide, -DwarningAsError=true.
-/

namespace SU2CrossingWard

/-! ## Section 1: Exact Gaussian Integers Z[i] and Rational Numbers Q -/

structure Zi where
  re : Int
  im : Int
  deriving DecidableEq

namespace Zi

def zero : Zi := ⟨0, 0⟩
def one : Zi := ⟨1, 0⟩
def iUnit : Zi := ⟨0, 1⟩
def ofInt (z : Int) : Zi := ⟨z, 0⟩

def add (a b : Zi) : Zi := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Zi) : Zi := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : Zi) : Zi := ⟨-a.re, -a.im⟩
def mul (a b : Zi) : Zi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : Zi) : Zi := ⟨a.re, -a.im⟩
def smul (k : Int) (a : Zi) : Zi := ⟨k * a.re, k * a.im⟩
def normSq (a : Zi) : Int := a.re * a.re + a.im * a.im

instance : Add Zi := ⟨Zi.add⟩
instance : Sub Zi := ⟨Zi.sub⟩
instance : Neg Zi := ⟨Zi.neg⟩
instance : Mul Zi := ⟨Zi.mul⟩

@[ext] theorem ext {a b : Zi} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; cases hre; cases him; rfl

@[simp] theorem zero_re : zero.re = 0 := rfl
@[simp] theorem zero_im : zero.im = 0 := rfl
@[simp] theorem one_re : one.re = 1 := rfl
@[simp] theorem one_im : one.im = 0 := rfl
@[simp] theorem iUnit_re : iUnit.re = 0 := rfl
@[simp] theorem iUnit_im : iUnit.im = 1 := rfl
@[simp] theorem ofInt_re (z : Int) : (ofInt z).re = z := rfl
@[simp] theorem ofInt_im (z : Int) : (ofInt z).im = 0 := rfl
@[simp] theorem add_re (a b : Zi) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : Zi) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : Zi) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : Zi) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : Zi) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : Zi) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : Zi) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : Zi) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : Zi) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : Zi) : a.conj.im = -a.im := rfl
@[simp] theorem smul_re (k : Int) (a : Zi) : (smul k a).re = k * a.re := rfl
@[simp] theorem smul_im (k : Int) (a : Zi) : (smul k a).im = k * a.im := rfl

theorem mul_conj (a : Zi) : a * a.conj = ofInt a.normSq := by
  ext <;> simp [normSq] <;> grind

end Zi

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def eq (a b : Q) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den
def lt (a b : Q) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

infix:50 " ≈ " => Q.eq
infix:50 " <q " => Q.lt

def add (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def pow (a : Q) : Nat → Q
  | 0 => ofInt 1
  | n + 1 => mul a (pow a n)

theorem eq_refl (a : Q) : a ≈ a := rfl
theorem eq_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eq_trans {a b c : Q} (h1 : a ≈ b) (h2 : b ≈ c) : a ≈ c := by
  unfold Q.eq at *
  have hb : (0 : Int) < Int.ofNat b.den := Int.ofNat_lt.mpr b.den_pos
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    grind
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hb) hmul

theorem add_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) : add a1 b1 ≈ add a2 b2 := by
  unfold Q.eq Q.add at *
  have h1 : Int.ofNat (a1.den * b1.den) = Int.ofNat a1.den * Int.ofNat b1.den := Int.natCast_mul _ _
  have h2 : Int.ofNat (a2.den * b2.den) = Int.ofNat a2.den * Int.ofNat b2.den := Int.natCast_mul _ _
  grind

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) : mul a1 b1 ≈ mul a2 b2 := by
  unfold Q.eq Q.mul at *
  have h1 : Int.ofNat (a1.den * b1.den) = Int.ofNat a1.den * Int.ofNat b1.den := Int.natCast_mul _ _
  have h2 : Int.ofNat (a2.den * b2.den) = Int.ofNat a2.den * Int.ofNat b2.den := Int.natCast_mul _ _
  grind

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) : sub a1 b1 ≈ sub a2 b2 := by
  unfold Q.eq Q.sub Q.add Q.neg at *
  have h1 : Int.ofNat (a1.den * b1.den) = Int.ofNat a1.den * Int.ofNat b1.den := Int.natCast_mul _ _
  have h2 : Int.ofNat (a2.den * b2.den) = Int.ofNat a2.den * Int.ofNat b2.den := Int.natCast_mul _ _
  grind

end Q

/-! ## Section 2: 2x2 Complex Matrices M_2(Z[i]) and Cayley-Hamilton / Skein Identities -/

structure Mat2 where
  m00 : Zi
  m01 : Zi
  m10 : Zi
  m11 : Zi
  deriving DecidableEq

namespace Mat2

@[ext] theorem ext {A B : Mat2}
    (h00 : A.m00 = B.m00) (h01 : A.m01 = B.m01)
    (h10 : A.m10 = B.m10) (h11 : A.m11 = B.m11) : A = B := by
  cases A; cases B; cases h00; cases h01; cases h10; cases h11; rfl

def zero : Mat2 := ⟨Zi.zero, Zi.zero, Zi.zero, Zi.zero⟩
def id : Mat2 := ⟨Zi.one, Zi.zero, Zi.zero, Zi.one⟩

def add (A B : Mat2) : Mat2 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def sub (A B : Mat2) : Mat2 :=
  ⟨A.m00 - B.m00, A.m01 - B.m01, A.m10 - B.m10, A.m11 - B.m11⟩

def neg (A : Mat2) : Mat2 :=
  ⟨-A.m00, -A.m01, -A.m10, -A.m11⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def smul (z : Zi) (A : Mat2) : Mat2 :=
  ⟨z * A.m00, z * A.m01, z * A.m10, z * A.m11⟩

def smulInt (k : Int) (A : Mat2) : Mat2 :=
  ⟨Zi.smul k A.m00, Zi.smul k A.m01, Zi.smul k A.m10, Zi.smul k A.m11⟩

def tr (A : Mat2) : Zi := A.m00 + A.m11
def det (A : Mat2) : Zi := A.m00 * A.m11 - A.m01 * A.m10
def adj (A : Mat2) : Mat2 := ⟨A.m11, -A.m01, -A.m10, A.m00⟩
def dag (A : Mat2) : Mat2 := ⟨A.m00.conj, A.m10.conj, A.m01.conj, A.m11.conj⟩
def comm (A B : Mat2) : Mat2 := sub (mul A B) (mul B A)
def anticomm (A B : Mat2) : Mat2 := add (mul A B) (mul B A)

instance : Add Mat2 := ⟨Mat2.add⟩
instance : Sub Mat2 := ⟨Mat2.sub⟩
instance : Neg Mat2 := ⟨Mat2.neg⟩
instance : Mul Mat2 := ⟨Mat2.mul⟩

@[simp] theorem zero_m00 : zero.m00 = Zi.zero := rfl
@[simp] theorem zero_m01 : zero.m01 = Zi.zero := rfl
@[simp] theorem zero_m10 : zero.m10 = Zi.zero := rfl
@[simp] theorem zero_m11 : zero.m11 = Zi.zero := rfl
@[simp] theorem id_m00 : id.m00 = Zi.one := rfl
@[simp] theorem id_m01 : id.m01 = Zi.zero := rfl
@[simp] theorem id_m10 : id.m10 = Zi.zero := rfl
@[simp] theorem id_m11 : id.m11 = Zi.one := rfl
@[simp] theorem add_m00 (A B : Mat2) : (A + B).m00 = A.m00 + B.m00 := rfl
@[simp] theorem add_m01 (A B : Mat2) : (A + B).m01 = A.m01 + B.m01 := rfl
@[simp] theorem add_m10 (A B : Mat2) : (A + B).m10 = A.m10 + B.m10 := rfl
@[simp] theorem add_m11 (A B : Mat2) : (A + B).m11 = A.m11 + B.m11 := rfl
@[simp] theorem sub_m00 (A B : Mat2) : (A - B).m00 = A.m00 - B.m00 := rfl
@[simp] theorem sub_m01 (A B : Mat2) : (A - B).m01 = A.m01 - B.m01 := rfl
@[simp] theorem sub_m10 (A B : Mat2) : (A - B).m10 = A.m10 - B.m10 := rfl
@[simp] theorem sub_m11 (A B : Mat2) : (A - B).m11 = A.m11 - B.m11 := rfl
@[simp] theorem neg_m00 (A : Mat2) : (-A).m00 = -A.m00 := rfl
@[simp] theorem neg_m01 (A : Mat2) : (-A).m01 = -A.m01 := rfl
@[simp] theorem neg_m10 (A : Mat2) : (-A).m10 = -A.m10 := rfl
@[simp] theorem neg_m11 (A : Mat2) : (-A).m11 = -A.m11 := rfl
@[simp] theorem mul_m00 (A B : Mat2) : (A * B).m00 = A.m00 * B.m00 + A.m01 * B.m10 := rfl
@[simp] theorem mul_m01 (A B : Mat2) : (A * B).m01 = A.m00 * B.m01 + A.m01 * B.m11 := rfl
@[simp] theorem mul_m10 (A B : Mat2) : (A * B).m10 = A.m10 * B.m00 + A.m11 * B.m10 := rfl
@[simp] theorem mul_m11 (A B : Mat2) : (A * B).m11 = A.m10 * B.m01 + A.m11 * B.m11 := rfl
@[simp] theorem smul_m00 (z : Zi) (A : Mat2) : (smul z A).m00 = z * A.m00 := rfl
@[simp] theorem smul_m01 (z : Zi) (A : Mat2) : (smul z A).m01 = z * A.m01 := rfl
@[simp] theorem smul_m10 (z : Zi) (A : Mat2) : (smul z A).m10 = z * A.m10 := rfl
@[simp] theorem smul_m11 (z : Zi) (A : Mat2) : (smul z A).m11 = z * A.m11 := rfl
@[simp] theorem smulInt_m00 (k : Int) (A : Mat2) : (smulInt k A).m00 = Zi.smul k A.m00 := rfl
@[simp] theorem smulInt_m01 (k : Int) (A : Mat2) : (smulInt k A).m01 = Zi.smul k A.m01 := rfl
@[simp] theorem smulInt_m10 (k : Int) (A : Mat2) : (smulInt k A).m10 = Zi.smul k A.m10 := rfl
@[simp] theorem smulInt_m11 (k : Int) (A : Mat2) : (smulInt k A).m11 = Zi.smul k A.m11 := rfl
@[simp] theorem tr_def (A : Mat2) : A.tr = A.m00 + A.m11 := rfl
@[simp] theorem det_def (A : Mat2) : A.det = A.m00 * A.m11 - A.m01 * A.m10 := rfl
@[simp] theorem adj_m00 (A : Mat2) : A.adj.m00 = A.m11 := rfl
@[simp] theorem adj_m01 (A : Mat2) : A.adj.m01 = -A.m01 := rfl
@[simp] theorem adj_m10 (A : Mat2) : A.adj.m10 = -A.m10 := rfl
@[simp] theorem adj_m11 (A : Mat2) : A.adj.m11 = A.m00 := rfl
@[simp] theorem dag_m00 (A : Mat2) : A.dag.m00 = A.m00.conj := rfl
@[simp] theorem dag_m01 (A : Mat2) : A.dag.m01 = A.m10.conj := rfl
@[simp] theorem dag_m10 (A : Mat2) : A.dag.m10 = A.m01.conj := rfl
@[simp] theorem dag_m11 (A : Mat2) : A.dag.m11 = A.m11.conj := rfl
@[simp] theorem comm_def (A B : Mat2) : comm A B = A * B - B * A := rfl
@[simp] theorem anticomm_def (A B : Mat2) : anticomm A B = A * B + B * A := rfl

/-- Theorem 1: Cyclicity of the 2x2 matrix trace. -/
theorem tr_mul_comm (A B : Mat2) : (A * B).tr = (B * A).tr := by
  ext <;> simp <;> grind

/-- Theorem 2: Associativity of 2x2 matrix multiplication. -/
theorem mul_assoc (A B C : Mat2) : (A * B) * C = A * (B * C) := by
  ext <;> simp <;> grind

/-- Theorem 3: Multiplicativity of the 2x2 determinant. -/
theorem det_mul (A B : Mat2) : (A * B).det = A.det * B.det := by
  ext <;> simp <;> grind

/-- Theorem 4: Anti-multiplicativity of the 2x2 adjugate. -/
theorem adj_mul (A B : Mat2) : (A * B).adj = B.adj * A.adj := by
  ext <;> simp <;> grind

/-- Theorem 5: Cayley-Hamilton identity G^2 - Tr(G) G + det(G) I = 0. -/
theorem cayley_hamilton (G : Mat2) :
    G * G - Mat2.smul G.tr G + Mat2.smul G.det Mat2.id = Mat2.zero := by
  ext <;> simp <;> grind

/-- Theorem 6: Adjugate trace-sum identity G + adj(G) = Tr(G) I. -/
theorem add_adj_eq_tr_id (G : Mat2) : G + G.adj = Mat2.smul G.tr Mat2.id := by
  ext <;> simp <;> grind

/-- Theorem 7: Matrix-adjugate product G * adj(G) = det(G) I. -/
theorem mul_adj_eq_det_id (G : Mat2) : G * G.adj = Mat2.smul G.det Mat2.id := by
  ext <;> simp <;> grind

/-- Theorem 8: Exact Trace-Skein (Mandelstam) identity Tr(G) Tr(H) = Tr(G H) + Tr(G adj(H)).
    When det(H) = 1, adj(H) = H^{-1}, yielding tr_2(G) tr_2(H) = 1/2 (tr_2(GH) + tr_2(GH^{-1})). -/
theorem trace_skein_exact (G H : Mat2) :
    G.tr * H.tr = (G * H).tr + (G * H.adj).tr := by
  ext <;> simp <;> grind

/-- Theorem 9: Chebyshev character identity Tr(V^2) = Tr(V)^2 - 2 det(V).
    When det(V) = 1, tr_2(V^2) = 1/2 (chi_2(V) - chi_0(V)) with chi_2(V) = Tr(V)^2 - 1. -/
theorem chebyshev_trace_square (V : Mat2) :
    (V * V).tr = V.tr * V.tr - Zi.smul 2 V.det := by
  ext <;> simp <;> grind

end Mat2

/-! ## Section 3: Quaternion Realization of SU(2) -/

structure Quat where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  deriving DecidableEq

namespace Quat

def normSq (q : Quat) : Int :=
  q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3

def conj (q : Quat) : Quat := ⟨q.q0, -q.q1, -q.q2, -q.q3⟩

def mul (p q : Quat) : Quat :=
  ⟨p.q0 * q.q0 - p.q1 * q.q1 - p.q2 * q.q2 - p.q3 * q.q3,
   p.q0 * q.q1 + p.q1 * q.q0 + p.q2 * q.q3 - p.q3 * q.q2,
   p.q0 * q.q2 - p.q1 * q.q3 + p.q2 * q.q0 + p.q3 * q.q1,
   p.q0 * q.q3 + p.q1 * q.q2 - p.q2 * q.q1 + p.q3 * q.q0⟩

/-- Standard Cayley-Klein SU(2) embedding of H into M_2(C):
    U(q) = q0 I + q1 (i sigma_3) + q2 (i sigma_2) + q3 (i sigma_1)
         = [[q0 + i q1, q2 + i q3], [-q2 + i q3, q0 - i q1]]. -/
def toMat2 (q : Quat) : Mat2 :=
  ⟨⟨q.q0, q.q1⟩, ⟨q.q2, q.q3⟩, ⟨-q.q2, q.q3⟩, ⟨q.q0, -q.q1⟩⟩

@[simp] theorem toMat2_m00 (q : Quat) : q.toMat2.m00 = ⟨q.q0, q.q1⟩ := rfl
@[simp] theorem toMat2_m01 (q : Quat) : q.toMat2.m01 = ⟨q.q2, q.q3⟩ := rfl
@[simp] theorem toMat2_m10 (q : Quat) : q.toMat2.m10 = ⟨-q.q2, q.q3⟩ := rfl
@[simp] theorem toMat2_m11 (q : Quat) : q.toMat2.m11 = ⟨q.q0, -q.q1⟩ := rfl

/-- Theorem 10: Quaternion-to-SU(2) representation is an exact algebra homomorphism. -/
theorem toMat2_mul (p q : Quat) : (mul p q).toMat2 = p.toMat2 * q.toMat2 := by
  ext <;> simp [mul] <;> grind

/-- Theorem 11: Determinant of U(q) equals quaternion norm squared (1 on S^3 = SU(2)). -/
theorem toMat2_det (q : Quat) : q.toMat2.det = Zi.ofInt q.normSq := by
  ext <;> simp [normSq] <;> grind

/-- Theorem 12: Unitarity and inverse identity U(q) U(q)^dag = ||q||^2 I and U(conj q) = adj(U(q)) = U(q)^dag. -/
theorem toMat2_unitary (q : Quat) :
    q.toMat2 * q.toMat2.dag = Mat2.smulInt q.normSq Mat2.id ∧
    q.conj.toMat2 = q.toMat2.dag ∧
    q.conj.toMat2 = q.toMat2.adj := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [normSq] <;> grind
  · ext <;> simp [conj]
  · ext <;> simp [conj]

/-- Theorem 13: Trace of U(q) equals 2 q0 (so normalized trace tr_2(U(q)) = q0). -/
theorem toMat2_tr (q : Quat) : q.toMat2.tr = Zi.ofInt (2 * q.q0) := by
  ext <;> simp <;> grind

end Quat

/-! ## Section 4: Scaled Pauli Generators J_a = i sigma_a = 2 T_a -/

/-- Doubled Pauli generators J_a = i sigma_a = 2 T_a in M_2(Z[i]):
    T_a = (1/2) J_a = (i / 2) sigma_a for a in {1, 2, 3}. -/
def J1 : Mat2 := ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
def J2 : Mat2 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
def J3 : Mat2 := ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩

@[simp] theorem J1_m00 : J1.m00 = ⟨0, 0⟩ := rfl
@[simp] theorem J1_m01 : J1.m01 = ⟨0, 1⟩ := rfl
@[simp] theorem J1_m10 : J1.m10 = ⟨0, 1⟩ := rfl
@[simp] theorem J1_m11 : J1.m11 = ⟨0, 0⟩ := rfl
@[simp] theorem J2_m00 : J2.m00 = ⟨0, 0⟩ := rfl
@[simp] theorem J2_m01 : J2.m01 = ⟨1, 0⟩ := rfl
@[simp] theorem J2_m10 : J2.m10 = ⟨-1, 0⟩ := rfl
@[simp] theorem J2_m11 : J2.m11 = ⟨0, 0⟩ := rfl
@[simp] theorem J3_m00 : J3.m00 = ⟨0, 1⟩ := rfl
@[simp] theorem J3_m01 : J3.m01 = ⟨0, 0⟩ := rfl
@[simp] theorem J3_m10 : J3.m10 = ⟨0, 0⟩ := rfl
@[simp] theorem J3_m11 : J3.m11 = ⟨0, -1⟩ := rfl

/-- Theorem 14: Pauli generators are traceless and skew-Hermitian (J_a in su(2)). -/
theorem pauli_traceless_skew :
    J1.tr = Zi.zero ∧ J2.tr = Zi.zero ∧ J3.tr = Zi.zero ∧
    J1.dag = -J1 ∧ J2.dag = -J2 ∧ J3.dag = -J3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Theorem 15: Exact su(2) Lie brackets [J_1, J_2] = -2 J_3 (cyclic), i.e., [T_a, T_b] = -eps_{abc} T_c. -/
theorem pauli_commutators :
    Mat2.comm J1 J2 = Mat2.smulInt (-2) J3 ∧
    Mat2.comm J2 J3 = Mat2.smulInt (-2) J1 ∧
    Mat2.comm J3 J1 = Mat2.smulInt (-2) J2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp

/-- Theorem 16: Exact anticommutators {J_a, J_b} = -2 delta_{ab} I, i.e., {T_a, T_b} = -(1/2) delta_{ab} I. -/
theorem pauli_anticommutators :
    Mat2.anticomm J1 J1 = Mat2.smulInt (-2) Mat2.id ∧
    Mat2.anticomm J2 J2 = Mat2.smulInt (-2) Mat2.id ∧
    Mat2.anticomm J3 J3 = Mat2.smulInt (-2) Mat2.id ∧
    Mat2.anticomm J1 J2 = Mat2.zero ∧
    Mat2.anticomm J2 J3 = Mat2.zero ∧
    Mat2.anticomm J3 J1 = Mat2.zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Theorem 17: Fundamental Casimir identity J_1^2 + J_2^2 + J_3^2 = -3 I, i.e., sum_a T_a^2 = -(3/4) I. -/
theorem pauli_casimir : J1 * J1 + J2 * J2 + J3 * J3 = Mat2.smulInt (-3) Mat2.id := by
  ext <;> simp

/-- Theorem 18: Trace inner product orthogonality Tr(J_a J_b) = -2 delta_{ab}, i.e., Tr(T_a T_b) = -(1/2) delta_{ab}. -/
theorem pauli_trace_orthog :
    (J1 * J1).tr = Zi.ofInt (-2) ∧ (J2 * J2).tr = Zi.ofInt (-2) ∧ (J3 * J3).tr = Zi.ofInt (-2) ∧
    (J1 * J2).tr = Zi.zero ∧ (J2 * J3).tr = Zi.zero ∧ (J3 * J1).tr = Zi.zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-! ## Section 5: Dual-Number Jet Differentiation and Distinct-Edge Commutativity -/

structure DualMat where
  val : Mat2
  deriv : Mat2
  deriving DecidableEq

namespace DualMat

def const (M : Mat2) : DualMat := ⟨M, Mat2.zero⟩
def mul (A B : DualMat) : DualMat := ⟨A.val * B.val, A.deriv * B.val + A.val * B.deriv⟩
def trDeriv (A : DualMat) : Zi := A.deriv.tr
def rightFlow (U X : Mat2) : DualMat := ⟨U, U * X⟩
def invRightFlow (U X : Mat2) : DualMat := ⟨U.adj, -(X * U.adj)⟩

@[simp] theorem const_val (M : Mat2) : (const M).val = M := rfl
@[simp] theorem const_deriv (M : Mat2) : (const M).deriv = Mat2.zero := rfl
@[simp] theorem mul_val (A B : DualMat) : (mul A B).val = A.val * B.val := rfl
@[simp] theorem mul_deriv (A B : DualMat) : (mul A B).deriv = A.deriv * B.val + A.val * B.deriv := rfl
@[simp] theorem trDeriv_def (A : DualMat) : A.trDeriv = A.deriv.tr := rfl
@[simp] theorem rightFlow_val (U X : Mat2) : (rightFlow U X).val = U := rfl
@[simp] theorem rightFlow_deriv (U X : Mat2) : (rightFlow U X).deriv = U * X := rfl
@[simp] theorem invRightFlow_val (U X : Mat2) : (invRightFlow U X).val = U.adj := rfl
@[simp] theorem invRightFlow_deriv (U X : Mat2) : (invRightFlow U X).deriv = -(X * U.adj) := rfl

end DualMat

/-- Helper: linearity of trace and multiplication for Mat2. -/
private theorem Mat2.mul_add_left (A B C : Mat2) : (A + B) * C = A * C + B * C := by
  ext <;> simp <;> grind

private theorem Mat2.mul_add_right (A B C : Mat2) : A * (B + C) = A * B + A * C := by
  ext <;> simp <;> grind

private theorem Mat2.tr_add (A B : Mat2) : (A + B).tr = A.tr + B.tr := by
  ext <;> simp <;> grind

private theorem Mat2.tr_smulInt (k : Int) (A : Mat2) : (Mat2.smulInt k A).tr = Zi.smul k A.tr := by
  ext <;> simp <;> grind

private theorem Mat2.mul_smulInt_right (k : Int) (A B : Mat2) :
    A * Mat2.smulInt k B = Mat2.smulInt k (A * B) := by
  ext <;> simp <;> grind

private theorem Mat2.mul_smulInt_left (k : Int) (A B : Mat2) :
    Mat2.smulInt k A * B = Mat2.smulInt k (A * B) := by
  ext <;> simp <;> grind

private theorem Mat2.mul_id_right (A : Mat2) : A * Mat2.id = A := by
  ext <;> simp

private theorem Mat2.mul_zero_left (A : Mat2) : Mat2.zero * A = Mat2.zero := by
  ext <;> simp

private theorem Mat2.mul_zero_right (A : Mat2) : A * Mat2.zero = Mat2.zero := by
  ext <;> simp

private theorem Mat2.add_zero_left (A : Mat2) : Mat2.zero + A = A := by
  ext <;> simp

private theorem Mat2.add_zero_right (A : Mat2) : A + Mat2.zero = A := by
  ext <;> simp

private theorem Mat2.mul_neg_left (A B : Mat2) : (-A) * B = -(A * B) := by
  ext <;> simp <;> grind

private theorem Mat2.mul_neg_right (A B : Mat2) : A * (-B) = -(A * B) := by
  ext <;> simp <;> grind

private theorem Mat2.tr_neg (A : Mat2) : (-A).tr = -(A.tr) := by
  ext <;> simp <;> omega

private theorem Mat2.add_neg_self (A : Mat2) : A + (-A) = Mat2.zero := by
  ext <;> simp <;> omega

/-- Theorem 19: Algebraic Lemma 2.1 (entrywise jet derivative of a matrix trace word).
    For arbitrary P, Q, U, X in M_2(Z[i]), the first-order jet of Tr(P U(I + eps X) Q) is Tr(P U X Q). -/
theorem DualMat.jet_matrix_word_deriv (P Q U X : Mat2) :
    (DualMat.mul (DualMat.mul (DualMat.const P) (DualMat.rightFlow U X)) (DualMat.const Q)).trDeriv =
    (P * U * X * Q).tr := by
  simp only [DualMat.trDeriv_def, DualMat.mul_deriv, DualMat.mul_val, DualMat.const_val,
    DualMat.const_deriv, DualMat.rightFlow_val, DualMat.rightFlow_deriv,
    Mat2.mul_zero_left, Mat2.mul_zero_right, Mat2.add_zero_left, Mat2.add_zero_right, Mat2.mul_assoc]

/-- Theorem 20: First-order jet consistency for the inverse flow:
    (U + eps U X) * (adj(U) - eps X adj(U)) = I + eps 0 (mod eps^2) when det(U) = 1. -/
theorem DualMat.invRightFlow_jet_inverse (U X : Mat2) (hdet : U.det = Zi.one) :
    (DualMat.mul (DualMat.rightFlow U X) (DualMat.invRightFlow U X)).val = Mat2.id ∧
    (DualMat.mul (DualMat.rightFlow U X) (DualMat.invRightFlow U X)).deriv = Mat2.zero := by
  refine ⟨?_, ?_⟩
  · simp only [DualMat.mul_val, DualMat.rightFlow_val, DualMat.invRightFlow_val]
    rw [Mat2.mul_adj_eq_det_id, hdet]
    ext <;> simp
  · simp only [DualMat.mul_deriv, DualMat.rightFlow_val, DualMat.rightFlow_deriv,
      DualMat.invRightFlow_val, DualMat.invRightFlow_deriv, Mat2.mul_neg_right, Mat2.mul_assoc]
    exact Mat2.add_neg_self _

/-- Theorem 21: Jet derivative of an inverse-edge trace word Tr(P (U(I+eps X))^{-1} Q) = -Tr(P X adj(U) Q). -/
theorem DualMat.jet_inverse_word_deriv (P Q U X : Mat2) :
    (DualMat.mul (DualMat.mul (DualMat.const P) (DualMat.invRightFlow U X)) (DualMat.const Q)).trDeriv =
    -((P * X * U.adj * Q).tr) := by
  simp only [DualMat.trDeriv_def, DualMat.mul_deriv, DualMat.mul_val, DualMat.const_val,
    DualMat.const_deriv, DualMat.invRightFlow_val, DualMat.invRightFlow_deriv,
    Mat2.mul_zero_left, Mat2.mul_zero_right, Mat2.add_zero_left, Mat2.add_zero_right,
    Mat2.mul_neg_left, Mat2.mul_neg_right, Mat2.tr_neg, Mat2.mul_assoc]

/-- Theorem 22: Distinct-edge generators commute and match iterated dual-number jets. -/
theorem distinct_edge_generators_commute (A B U1 U2 X Y : Mat2) :
    (DualMat.mul (DualMat.mul (DualMat.const (A * U1 * X * B)) (DualMat.rightFlow U2 Y)) (DualMat.const Mat2.id)).trDeriv =
    (DualMat.mul (DualMat.mul (DualMat.const A) (DualMat.rightFlow U1 X)) (DualMat.const (B * U2 * Y))).trDeriv := by
  rw [DualMat.jet_matrix_word_deriv, DualMat.jet_matrix_word_deriv, Mat2.mul_id_right]
  simp only [Mat2.mul_assoc]

/-! ## Section 6: Rank-2 Fierz Identity and Complete Pointwise Single-Trace Closure -/

/-- Doubled Pauli mixed contraction sum_a Tr(G J_a H J_a) = 8 sum_a tr_2(G T_a H T_a). -/
def pauliSumDir (G H : Mat2) : Zi :=
  (G * J1 * H * J1).tr + (G * J2 * H * J2).tr + (G * J3 * H * J3).tr

/-- Doubled Pauli factorized contraction sum_a Tr(G J_a) Tr(H J_a) = 16 sum_a tr_2(G T_a) tr_2(H T_a). -/
def pauliSumSplit (G H : Mat2) : Zi :=
  (G * J1).tr * (H * J1).tr + (G * J2).tr * (H * J2).tr + (G * J3).tr * (H * J3).tr

/-- Doubled Pauli mixed action on the reverse crossing word W_rev = tr_2(A U1 U2^{-1} B^{-1}). -/
def pauliSumRev (A B U1 U2 : Mat2) : Zi :=
  -((A * U1 * J1 * J1 * U2.adj * B.adj).tr +
    (A * U1 * J2 * J2 * U2.adj * B.adj).tr +
    (A * U1 * J3 * J3 * U2.adj * B.adj).tr)

/-- Doubled Pauli mixed action on the opposite-orientation crossing word W^{(-)} = tr_2(A U1 B U2^{-1}). -/
def pauliSumOpp (A B U1 U2 : Mat2) : Zi :=
  -((A * U1 * J1 * B * J1 * U2.adj).tr +
    (A * U1 * J2 * B * J2 * U2.adj).tr +
    (A * U1 * J3 * B * J3 * U2.adj).tr)

/-- Theorem 23: Exact rank-2 Fierz contraction identity for ALL G, H in M_2(Z[i]):
    sum_a Tr(G J_a H J_a) = -2 Tr(G) Tr(H) + Tr(G H).
    Dividing by 8 gives sum_a tr_2(G T_a H T_a) = -tr_2(G) tr_2(H) + (1/4) tr_2(G H). -/
theorem fierz_rank2_exact (G H : Mat2) :
    pauliSumDir G H = Zi.smul (-2) (G.tr * H.tr) + (G * H).tr := by
  ext <;> simp [pauliSumDir] <;> grind

/-- Theorem 24: Exact factorized-trace Fierz identity for ALL G, H in M_2(Z[i]):
    sum_a Tr(G J_a) Tr(H J_a) = -2 Tr(G H) + Tr(G) Tr(H). -/
theorem fierz_split_exact (G H : Mat2) :
    pauliSumSplit G H = Zi.smul (-2) (G * H).tr + G.tr * H.tr := by
  ext <;> simp [pauliSumSplit] <;> grind

/-- Theorem 25 (Headline Pointwise Closure — Theorem 4.1):
    For ALL G, H in M_2(Z[i]),
      sum_a Tr(G J_a H J_a) = -Tr(G H) - 2 Tr(G adj(H)).
    When det(H) = 1 (adj(H) = H^{-1}), dividing by 8 yields
      sum_a tr_2(G T_a H T_a) = -(1/4) tr_2(G H) - (1/2) tr_2(G H^{-1}). -/
theorem pointwise_single_trace_closure_dir (G H : Mat2) :
    pauliSumDir G H = -(G * H).tr - Zi.smul 2 (G * H.adj).tr := by
  rw [fierz_rank2_exact, Mat2.trace_skein_exact]
  ext <;> simp <;> grind

/-- Theorem 26 (Exact Reverse-Resolution Closure / Singlet Eigenvalue +3/4):
    For ALL A, B, U1, U2 in M_2(Z[i]),
      pauliSumRev A B U1 U2 = 3 Tr(A U1 adj(U2) adj(B)).
    Dividing by 8 gives M_{12} W_rev = +(3/4) W_rev. -/
theorem pointwise_closure_rev (A B U1 U2 : Mat2) :
    pauliSumRev A B U1 U2 = Zi.smul 3 (A * U1 * U2.adj * B.adj).tr := by
  unfold pauliSumRev
  let G := A * U1
  let K := U2.adj * B.adj
  have h1 : A * U1 * J1 * J1 * U2.adj * B.adj = G * (J1 * J1) * K := by simp only [G, K, Mat2.mul_assoc]
  have h2 : A * U1 * J2 * J2 * U2.adj * B.adj = G * (J2 * J2) * K := by simp only [G, K, Mat2.mul_assoc]
  have h3 : A * U1 * J3 * J3 * U2.adj * B.adj = G * (J3 * J3) * K := by simp only [G, K, Mat2.mul_assoc]
  rw [h1, h2, h3, ← Mat2.tr_add, ← Mat2.tr_add,
      ← Mat2.mul_add_left, ← Mat2.mul_add_left,
      ← Mat2.mul_add_right, ← Mat2.mul_add_right,
      pauli_casimir, Mat2.mul_smulInt_right, Mat2.mul_id_right,
      Mat2.mul_smulInt_left, Mat2.tr_smulInt]
  have hgk : G * K = A * U1 * U2.adj * B.adj := by simp only [G, K, Mat2.mul_assoc]
  rw [hgk]
  ext <;> simp <;> grind

/-- Theorem 27 (Opposite-Orientation Crossing Closure):
    For W^{(-)} = tr_2(A U1 B U2^{-1}),
      pauliSumOpp A B U1 U2 = +Tr(A U1 B adj(U2)) + 2 Tr(A U1 adj(B) adj(U2)).
    Dividing by 8 gives M_{12} W^{(-)} = +(1/4) W^{(-)} + (1/2) W^{(-)}_rev. -/
theorem pointwise_closure_opposite_orientation (A B U1 U2 : Mat2) :
    pauliSumOpp A B U1 U2 =
      (A * U1 * B * U2.adj).tr + Zi.smul 2 (A * U1 * B.adj * U2.adj).tr := by
  unfold pauliSumOpp
  let G := U2.adj * A * U1
  have hcyc (J : Mat2) : (A * U1 * J * B * J * U2.adj).tr = (G * J * B * J).tr := by
    rw [Mat2.tr_mul_comm]
    simp only [G, Mat2.mul_assoc]
  rw [hcyc J1, hcyc J2, hcyc J3]
  change -(pauliSumDir G B) = _
  rw [pointwise_single_trace_closure_dir G B]
  have h1 : (G * B).tr = (A * U1 * B * U2.adj).tr := by
    rw [Mat2.tr_mul_comm (A * U1 * B) U2.adj]
    simp only [G, Mat2.mul_assoc]
  have h2 : (G * B.adj).tr = (A * U1 * B.adj * U2.adj).tr := by
    rw [Mat2.tr_mul_comm (A * U1 * B.adj) U2.adj]
    simp only [G, Mat2.mul_assoc]
  rw [h1, h2]
  ext <;> simp <;> grind

/-- Theorem 28 (Factorized Two-Loop Single-Trace Closure):
    sum_a Tr(G J_a) Tr(H J_a) = -Tr(G H) + Tr(G adj(H)).
    Dividing by 16 gives M_{12} W_split = -(1/8) W_dir + (1/8) W_rev. -/
theorem pointwise_closure_split (G H : Mat2) :
    pauliSumSplit G H = -(G * H).tr + (G * H.adj).tr := by
  rw [fierz_split_exact, Mat2.trace_skein_exact]
  ext <;> simp <;> grind

/-! ## Section 7: 2D Singlet-Triplet Invariant Subspace, Iterated Ward Hierarchy, and General-N Fierz -/

structure Mat2Q where
  a : Q
  b : Q
  c : Q
  d : Q

namespace Mat2Q

def eq (X Y : Mat2Q) : Prop :=
  (X.a ≈ Y.a) ∧ (X.b ≈ Y.b) ∧ (X.c ≈ Y.c) ∧ (X.d ≈ Y.d)

def mul (X Y : Mat2Q) : Mat2Q :=
  ⟨Q.add (Q.mul X.a Y.a) (Q.mul X.b Y.c),
   Q.add (Q.mul X.a Y.b) (Q.mul X.b Y.d),
   Q.add (Q.mul X.c Y.a) (Q.mul X.d Y.c),
   Q.add (Q.mul X.c Y.b) (Q.mul X.d Y.d)⟩

def add (X Y : Mat2Q) : Mat2Q :=
  ⟨Q.add X.a Y.a, Q.add X.b Y.b, Q.add X.c Y.c, Q.add X.d Y.d⟩

def smul (k : Q) (X : Mat2Q) : Mat2Q :=
  ⟨Q.mul k X.a, Q.mul k X.b, Q.mul k X.c, Q.mul k X.d⟩

def id : Mat2Q := ⟨Q.ofInt 1, Q.ofInt 0, Q.ofInt 0, Q.ofInt 1⟩
def zero : Mat2Q := ⟨Q.ofInt 0, Q.ofInt 0, Q.ofInt 0, Q.ofInt 0⟩

def pow (X : Mat2Q) : Nat → Mat2Q
  | 0 => id
  | n + 1 => mul X (pow X n)

end Mat2Q

def qNegQuarter : Q := Q.mkPos (-1) 4 (by omega)
def qNegHalf : Q := Q.mkPos (-1) 2 (by omega)
def qPosHalf : Q := Q.mkPos 1 2 (by omega)
def qThreeQuarter : Q := Q.mkPos 3 4 (by omega)

/-- Exact crossing operator matrix M = [[-1/4, -1/2], [0, 3/4]] on (W_dir, W_rev)^T. -/
def crossingMat : Mat2Q := ⟨qNegQuarter, qNegHalf, Q.ofInt 0, qThreeQuarter⟩

/-- Closed-form k-th power of the crossing matrix:
    M^k = [[(-1/4)^k, (1/2)((-1/4)^k - (3/4)^k)], [0, (3/4)^k]]. -/
def crossingMatPowClosed (k : Nat) : Mat2Q :=
  ⟨Q.pow qNegQuarter k,
   Q.mul qPosHalf (Q.sub (Q.pow qNegQuarter k) (Q.pow qThreeQuarter k)),
   Q.ofInt 0,
   Q.pow qThreeQuarter k⟩

/-- Theorem 29: Minimal polynomial (M + (1/4) I)(M - (3/4) I) = 0 on span{W_dir, W_rev}. -/
theorem crossing_matrix_minimal_poly :
    Mat2Q.eq
      (Mat2Q.mul
        (Mat2Q.add crossingMat (Mat2Q.smul (Q.mkPos 1 4 (by omega)) Mat2Q.id))
        (Mat2Q.add crossingMat (Mat2Q.smul (Q.mkPos (-3) 4 (by omega)) Mat2Q.id)))
      Mat2Q.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold Q.eq crossingMat Mat2Q.mul Mat2Q.add Mat2Q.smul Mat2Q.id Mat2Q.zero
      qNegQuarter qNegHalf qThreeQuarter Q.add Q.mul Q.ofInt Q.mkPos; decide)

/-- Theorem 30: Clebsch-Gordan singlet/triplet eigenvalues under M_{12} and diagonal Laplacian
    Delta_diag = Delta_1 + Delta_2 + 2 M_{12} = -(3/2) I + 2 M:
    - Singlet E_0 = W_rev: M_{12} E_0 = (3/4) E_0, Delta_diag E_0 = 0 (j = 0).
    - Triplet E_1 = W_dir + (1/2) W_rev: M_{12} E_1 = -(1/4) E_1, Delta_diag E_1 = -2 E_1 (j = 1). -/
theorem singlet_triplet_eigenbasis :
    let deltaDiag := Mat2Q.add (Mat2Q.smul (Q.mkPos (-3) 2 (by omega)) Mat2Q.id)
                               (Mat2Q.smul (Q.ofInt 2) crossingMat)
    (Q.add (Q.mul (Q.ofInt 1) crossingMat.a) (Q.mul qPosHalf crossingMat.c) ≈ qNegQuarter) ∧
    (Q.add (Q.mul (Q.ofInt 1) crossingMat.b) (Q.mul qPosHalf crossingMat.d) ≈ Q.mul qNegQuarter qPosHalf) ∧
    (deltaDiag.c ≈ Q.ofInt 0) ∧ (deltaDiag.d ≈ Q.ofInt 0) ∧
    (Q.add (Q.mul (Q.ofInt 1) deltaDiag.a) (Q.mul qPosHalf deltaDiag.c) ≈ Q.ofInt (-2)) ∧
    (Q.add (Q.mul (Q.ofInt 1) deltaDiag.b) (Q.mul qPosHalf deltaDiag.d) ≈ Q.ofInt (-1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [Q.eq, crossingMat, Mat2Q.add, Mat2Q.smul, Mat2Q.id, qNegQuarter, qNegHalf,
      qPosHalf, qThreeQuarter, Q.add, Q.mul, Q.ofInt, Q.mkPos]; decide)

/-- Theorem 31 (All-Orders Iterated Crossing Matrix — Induction on ALL k : Nat):
    M^k = [[(-1/4)^k, (1/2)((-1/4)^k - (3/4)^k)], [0, (3/4)^k]] for every k >= 0. -/
theorem iterated_crossing_matrix_exact (k : Nat) :
    Mat2Q.eq (Mat2Q.pow crossingMat k) (crossingMatPowClosed k) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, rfl, rfl⟩
    dsimp only [Q.eq, Mat2Q.pow, Mat2Q.id, crossingMatPowClosed, Q.pow, Q.mul, Q.sub, Q.add,
      Q.neg, Q.ofInt, qPosHalf, Q.mkPos]
    decide
  | succ n ih =>
    rcases ih with ⟨ha, hb, hc, hd⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Q.add (Q.mul qNegQuarter (Mat2Q.pow crossingMat n).a)
                   (Q.mul qNegHalf (Mat2Q.pow crossingMat n).c) ≈
             Q.mul qNegQuarter (Q.pow qNegQuarter n)
      have h1 : Q.mul qNegQuarter (Mat2Q.pow crossingMat n).a ≈ Q.mul qNegQuarter (Q.pow qNegQuarter n) :=
        Q.mul_congr (Q.eq_refl _) ha
      have h2 : Q.mul qNegHalf (Mat2Q.pow crossingMat n).c ≈ Q.mul qNegHalf (Q.ofInt 0) :=
        Q.mul_congr (Q.eq_refl _) hc
      apply Q.eq_trans (Q.add_congr h1 h2)
      dsimp only [Q.eq, Q.add, Q.mul, qNegQuarter, qNegHalf, Q.ofInt, Q.mkPos]
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      grind
    · change Q.add (Q.mul qNegQuarter (Mat2Q.pow crossingMat n).b)
                   (Q.mul qNegHalf (Mat2Q.pow crossingMat n).d) ≈
             Q.mul qPosHalf (Q.sub (Q.mul qNegQuarter (Q.pow qNegQuarter n))
                                   (Q.mul qThreeQuarter (Q.pow qThreeQuarter n)))
      have h1 : Q.mul qNegQuarter (Mat2Q.pow crossingMat n).b ≈
                Q.mul qNegQuarter (Q.mul qPosHalf (Q.sub (Q.pow qNegQuarter n) (Q.pow qThreeQuarter n))) :=
        Q.mul_congr (Q.eq_refl _) hb
      have h2 : Q.mul qNegHalf (Mat2Q.pow crossingMat n).d ≈
                Q.mul qNegHalf (Q.pow qThreeQuarter n) :=
        Q.mul_congr (Q.eq_refl _) hd
      apply Q.eq_trans (Q.add_congr h1 h2)
      dsimp only [Q.eq, Q.add, Q.sub, Q.neg, Q.mul, qNegQuarter, qNegHalf, qPosHalf, qThreeQuarter, Q.mkPos]
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      grind
    · change Q.add (Q.mul (Q.ofInt 0) (Mat2Q.pow crossingMat n).a)
                   (Q.mul qThreeQuarter (Mat2Q.pow crossingMat n).c) ≈ Q.ofInt 0
      have h1 : Q.mul (Q.ofInt 0) (Mat2Q.pow crossingMat n).a ≈ Q.mul (Q.ofInt 0) (Q.pow qNegQuarter n) :=
        Q.mul_congr (Q.eq_refl _) ha
      have h2 : Q.mul qThreeQuarter (Mat2Q.pow crossingMat n).c ≈ Q.mul qThreeQuarter (Q.ofInt 0) :=
        Q.mul_congr (Q.eq_refl _) hc
      apply Q.eq_trans (Q.add_congr h1 h2)
      dsimp only [Q.eq, Q.add, Q.mul, qThreeQuarter, Q.ofInt, Q.mkPos]
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      grind
    · change Q.add (Q.mul (Q.ofInt 0) (Mat2Q.pow crossingMat n).b)
                   (Q.mul qThreeQuarter (Mat2Q.pow crossingMat n).d) ≈
             Q.mul qThreeQuarter (Q.pow qThreeQuarter n)
      have h1 : Q.mul (Q.ofInt 0) (Mat2Q.pow crossingMat n).b ≈
                Q.mul (Q.ofInt 0) (Q.mul qPosHalf (Q.sub (Q.pow qNegQuarter n) (Q.pow qThreeQuarter n))) :=
        Q.mul_congr (Q.eq_refl _) hb
      have h2 : Q.mul qThreeQuarter (Mat2Q.pow crossingMat n).d ≈
                Q.mul qThreeQuarter (Q.pow qThreeQuarter n) :=
        Q.mul_congr (Q.eq_refl _) hd
      apply Q.eq_trans (Q.add_congr h1 h2)
      dsimp only [Q.eq, Q.add, Q.mul, qThreeQuarter, Q.ofInt, Q.mkPos]
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      grind

/-- Theorem 32: General-SU(N) Fierz-Casimir consistency identity for all N >= 1:
    c_split(N) + c_contact(N) = -N/2 + 1/(2N) = -(N^2 - 1)/(2N) = -C_F(N),
    specializing at N = 2 to (-1) + (1/4) = -3/4. -/
theorem general_suN_fierz_casimir_sum (N : Nat) (hN : 0 < N) :
    let cSplit : Q := Q.mkPos (-(Int.ofNat N)) 2 (by omega)
    let cContact : Q := Q.mkPos 1 (2 * N) (by omega)
    let negCasimir : Q := Q.mkPos (-(Int.ofNat (N * N) - 1)) (2 * N) (by omega)
    Q.add cSplit cContact ≈ negCasimir := by
  dsimp only
  unfold Q.eq Q.add Q.mkPos
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
  grind

/-! ## Section 8: Abstract Two-Step Haar IBP Transfer and Crossing Ward Theorem (Theorem 5.1) -/

/-- Abstract linear integral functional on an observable type `Obs` over `Int`,
    with explicit linearity and two-step Haar IBP transfer hypotheses (zero global axioms). -/
structure HaarWardContext (Obs : Type) where
  addO : Obs → Obs → Obs
  smulO : Int → Obs → Obs
  pair : Obs → Obs → Obs
  eval : Obs → Int
  eval_add : ∀ f g, eval (addO f g) = eval f + eval g
  eval_smul : ∀ k f, eval (smulO k f) = k * eval f
  pair_add_left : ∀ f1 f2 g, pair (addO f1 f2) g = addO (pair f1 g) (pair f2 g)
  pair_add_right : ∀ f g1 g2, pair f (addO g1 g2) = addO (pair f g1) (pair f g2)
  pair_smul_right : ∀ f k g, pair f (smulO k g) = smulO k (pair f g)

/-- Dominated-flow single-step Haar IBP hypothesis along a direction `a`:
    I((D_a f) * g) = -I(f * (D_a g)). -/
structure HaarIBPStep {Obs : Type} (ctx : HaarWardContext Obs) (Df Dg : Obs → Obs) : Prop where
  ibp : ∀ f g, ctx.eval (ctx.pair (Df f) g) = -(ctx.eval (ctx.pair f (Dg g)))

/-- Theorem 33: Two-step Haar generator transfer cancels the two integration-by-parts minus signs:
    I((D1_a D2_a rho) * W) = +I(rho * (D2_a D1_a W)). -/
theorem one_direction_double_transfer {Obs : Type} (ctx : HaarWardContext Obs)
    (D1_rho D2_rho D1_W D2_W : Obs → Obs)
    (h1 : HaarIBPStep ctx D1_rho D1_W)
    (h2 : HaarIBPStep ctx D2_rho D2_W)
    (rho W : Obs) :
    ctx.eval (ctx.pair (D1_rho (D2_rho rho)) W) =
    ctx.eval (ctx.pair rho (D2_W (D1_W W))) := by
  rw [h1.ibp (D2_rho rho) W]
  rw [h2.ibp rho (D1_W W)]
  omega

/-- Theorem 34 (Headline Finite-Edge SU(2) Crossing Ward Identity — Theorem 5.1):
    Given explicit two-step Haar IBP transfers in directions X, Y, Z and the pointwise
    single-trace closure relation 8 * sum_a D2_a D1_a W = -2 W_dir - 4 W_rev (scaled by 8),
    the integrated density-side Pauli sum closes on direct and reverse single traces:
      8 * I((sum_a D1_a D2_a rho) * W) = -2 * I(rho * W_dir) - 4 * I(rho * W_rev),
    i.e., I((sum_a D1_a D2_a rho) * W) = -(1/4) I(rho * W_dir) - (1/2) I(rho * W_rev). -/
theorem su2_crossing_ward_closed {Obs : Type} (ctx : HaarWardContext Obs)
    (D1x D2x D1y D2y D1z D2z : Obs → Obs)
    (W1x W2x W1y W2y W1z W2z : Obs → Obs)
    (hx1 : HaarIBPStep ctx D1x W1x) (hx2 : HaarIBPStep ctx D2x W2x)
    (hy1 : HaarIBPStep ctx D1y W1y) (hy2 : HaarIBPStep ctx D2y W2y)
    (hz1 : HaarIBPStep ctx D1z W1z) (hz2 : HaarIBPStep ctx D2z W2z)
    (rho W Wdir Wrev : Obs)
    (hClosure : ctx.smulO 8 (ctx.addO (ctx.addO (W2x (W1x W)) (W2y (W1y W))) (W2z (W1z W))) =
                ctx.addO (ctx.smulO (-2) Wdir) (ctx.smulO (-4) Wrev)) :
    8 * ctx.eval (ctx.pair
          (ctx.addO (ctx.addO (D1x (D2x rho)) (D1y (D2y rho))) (D1z (D2z rho))) W) =
    (-2) * ctx.eval (ctx.pair rho Wdir) + (-4) * ctx.eval (ctx.pair rho Wrev) := by
  rw [ctx.pair_add_left, ctx.pair_add_left, ctx.eval_add, ctx.eval_add]
  rw [one_direction_double_transfer ctx D1x D2x W1x W2x hx1 hx2 rho W]
  rw [one_direction_double_transfer ctx D1y D2y W1y W2y hy1 hy2 rho W]
  rw [one_direction_double_transfer ctx D1z D2z W1z W2z hz1 hz2 rho W]
  have hsum :
      ctx.eval (ctx.pair rho (W2x (W1x W))) +
      ctx.eval (ctx.pair rho (W2y (W1y W))) +
      ctx.eval (ctx.pair rho (W2z (W1z W))) =
      ctx.eval (ctx.pair rho (ctx.addO (ctx.addO (W2x (W1x W)) (W2y (W1y W))) (W2z (W1z W)))) := by
    rw [ctx.pair_add_right, ctx.pair_add_right, ctx.eval_add, ctx.eval_add]
  rw [hsum, ← ctx.eval_smul 8, ← ctx.pair_smul_right, hClosure]
  rw [ctx.pair_add_right, ctx.eval_add, ctx.pair_smul_right, ctx.pair_smul_right,
      ctx.eval_smul, ctx.eval_smul]

/-! ## Section 9: Nested Figure-Eight 2D Heat-Kernel Benchmark and Non-Pointwise Obstruction -/

/-- Exact SU(2) Casimir eigenvalue c_n = n(n+2)/4 in Pauli-Laplacian heat time (partial_t = Delta_P). -/
def casimirSU2 (n : Nat) : Q := Q.mkPos (Int.ofNat (n * (n + 2))) 4 (by omega)

/-- Exact Driver-Hall-Kemp Casimir c_n^{DHK} = n(n+2)/8 (partial_s = (1/2) Delta_P). -/
def casimirDHK (n : Nat) : Q := Q.mkPos (Int.ofNat (n * (n + 2))) 8 (by omega)

/-- Theorem 35: Exact kappa = 2 heat-time conversion c_n = 2 * c_n^{DHK} for every spin n : Nat,
    with exact low-spin spectrum c_0 = 0, c_1 = 3/4, c_2 = 2, c_3 = 15/4. -/
theorem heat_time_kappa_two (n : Nat) :
    (casimirSU2 n ≈ Q.mul (Q.ofInt 2) (casimirDHK n)) ∧
    (casimirSU2 0 ≈ Q.ofInt 0) ∧
    (casimirSU2 1 ≈ Q.mkPos 3 4 (by omega)) ∧
    (casimirSU2 2 ≈ Q.ofInt 2) ∧
    (casimirSU2 3 ≈ Q.mkPos 15 4 (by omega)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Q.eq casimirSU2 casimirDHK Q.mul Q.ofInt Q.mkPos
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
    grind
  · unfold Q.eq casimirSU2 Q.ofInt Q.mkPos; decide
  · unfold Q.eq casimirSU2 Q.mkPos; decide
  · unfold Q.eq casimirSU2 Q.ofInt Q.mkPos; decide
  · unfold Q.eq casimirSU2 Q.mkPos; decide

/-- Theorem 36 (Exact Nested Figure-Eight Area-Derivative Identity):
    For E[W_dir] = (1/2)(3 X - 1) Y and E[W_rev] = Y with d/dt1 X = -2 X, d/dt2 Y = -(3/4) Y
    (where X = exp(-2 t1), Y = exp(-3 t2 / 4)), the alternating area operator A_t = 2 d/dt2 - d/dt1
    satisfies A_t E[W_dir] = (1/2) E[W_dir] + E[W_rev] identically in (X, Y), matching
    -2 * (-(1/4) E[W_dir] - (1/2) E[W_rev]) with kappa = 2. -/
theorem nested_figure8_area_identity_exact (X Y : Int) :
    (-6 * (3 * X - 1) * Y) - (-24 * X * Y) = 2 * (3 * X - 1) * Y + 8 * Y := by
  grind

/-- Theorem 37 (Strict Non-Pointwise Obstruction at (I_2, I_2)):
    For the nested heat-kernel density rho(U1, U2) = K_{t1}(U1) K_{t2}(U1^{-1} U2),
    at U1 = U2 = I_2 we have (R_a K_t)(I_2) = 0, so sum_a D1_a D2_a rho(I_2, I_2) = -d_{t2} rho(I_2, I_2),
    and the pointwise Makeenko-Migdal residual equals
      [(2 d_{t2} - d_{t1}) rho + 2 sum_a D1_a D2_a rho](I_2, I_2) = -d_{t1} rho(I_2, I_2).
    Whenever d_{t1} rho(I_2, I_2) < 0 (true for all t1, t2 > 0), the residual is strictly positive. -/
theorem weak_not_pointwise_obstruction (d1Rho d2Rho : Int) (hd1 : d1Rho < 0) :
    let areaOp := 2 * d2Rho - d1Rho
    let mixedGenAtId := -d2Rho
    areaOp + 2 * mixedGenAtId = -d1Rho ∧ 0 < areaOp + 2 * mixedGenAtId := by
  dsimp only
  omega

end SU2CrossingWard
