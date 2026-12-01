/-!
# Hadamard-Type Matrices over Arbitrary Finite Fields

Complete resolution and formalization of existence, non-existence obstructions,
and constructive families for both general (`H : Fin n → Fin n → F`) and
nowhere-zero (`∀ i j, H i j ≠ 0`) Hadamard-type matrices (`H * Hᵀ = n • I`)
over arbitrary finite fields `F` of odd and even characteristic.

Zero external imports, zero `sorry`, zero `native_decide`.
Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

section FieldCore

/-- Minimal commutative field interface over Lean 4 core (no Mathlib). -/
class CommField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  decEq : DecidableEq F

@[instance_reducible]
instance instDecEqCommField {F : Type} [CommField F] : DecidableEq F := CommField.decEq

instance {F : Type} [CommField F] : Zero F := ⟨CommField.zero⟩
instance {F : Type} [CommField F] : One F := ⟨CommField.one⟩
instance {F : Type} [CommField F] : Add F := ⟨CommField.add⟩
instance {F : Type} [CommField F] : Neg F := ⟨CommField.neg⟩
instance {F : Type} [CommField F] : Mul F := ⟨CommField.mul⟩
instance {F : Type} [CommField F] : Sub F := ⟨fun a b => CommField.add a (CommField.neg b)⟩

def finv {F : Type} [CommField F] (a : F) : F := CommField.inv a

def fdiv {F : Type} [CommField F] (a b : F) : F := a * finv b

def natCastF {F : Type} [CommField F] : Nat → F
  | 0 => CommField.zero
  | n + 1 => CommField.add (natCastF n) CommField.one

instance {F : Type} [CommField F] : NatCast F := ⟨natCastF⟩
instance {F : Type} [CommField F] (n : Nat) : OfNat F n := ⟨natCastF n⟩

namespace CommFieldLemmas

variable {F : Type} [CommField F]

theorem fadd_assoc (a b c : F) : (a + b) + c = a + (b + c) := CommField.add_assoc a b c
theorem fadd_comm (a b : F) : a + b = b + a := CommField.add_comm a b
theorem fneg_add_cancel (a : F) : -a + a = 0 := CommField.add_left_neg a
theorem fmul_assoc (a b c : F) : (a * b) * c = a * (b * c) := CommField.mul_assoc a b c
theorem fmul_comm (a b : F) : a * b = b * a := CommField.mul_comm a b
theorem fleft_distrib (a b c : F) : a * (b + c) = a * b + a * c := CommField.left_distrib a b c

theorem fzero_eq : (0 : F) = CommField.zero := rfl
theorem fzero_add (a : F) : (0 : F) + a = a := CommField.zero_add a
theorem fone_eq : (1 : F) = CommField.one := by
  change CommField.add CommField.zero CommField.one = CommField.one
  exact CommField.zero_add CommField.one

theorem fone_mul (a : F) : (1 : F) * a = a := by
  rw [fone_eq]
  exact CommField.one_mul a

theorem fzero_ne_one : (0 : F) ≠ (1 : F) := by
  rw [fzero_eq, fone_eq]
  exact CommField.zero_ne_one

theorem fone_ne_zero : (1 : F) ≠ (0 : F) := fzero_ne_one.symm

theorem fadd_zero (a : F) : a + 0 = a := by
  rw [fadd_comm]
  exact fzero_add a

theorem fadd_neg_cancel (a : F) : a + (-a) = 0 := by
  rw [fadd_comm]
  exact fneg_add_cancel a

theorem fmul_one (a : F) : a * 1 = a := by
  rw [fmul_comm]
  exact fone_mul a

theorem fright_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  rw [← fadd_assoc, ← fadd_assoc, fneg_add_cancel, fzero_add, fzero_add] at h1
  exact h1

theorem fzero_mul (a : F) : (0 : F) * a = 0 := by
  apply fadd_left_cancel (a := (0 : F) * a)
  calc (0 : F) * a + (0 : F) * a
      = ((0 : F) + (0 : F)) * a := (fright_distrib 0 0 a).symm
    _ = (0 : F) * a := by rw [fzero_add]
    _ = (0 : F) * a + 0 := (fadd_zero _).symm

theorem fmul_zero (a : F) : a * (0 : F) = 0 := by
  rw [fmul_comm]
  exact fzero_mul a

theorem fneg_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : -a = b := by
  have h1 := congrArg (fun x => -a + x) h
  rw [← fadd_assoc, fneg_add_cancel, fzero_add, fadd_zero] at h1
  exact h1.symm

theorem fneg_neg (a : F) : -(-a) = a :=
  fneg_eq_of_add_eq_zero (fneg_add_cancel a)

theorem fneg_zero : -(0 : F) = (0 : F) :=
  fneg_eq_of_add_eq_zero (fzero_add 0)

theorem fneg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  apply fneg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := fadd_assoc _ _ _
    _ = a + ((b + (-a)) + (-b)) := by rw [← fadd_assoc b (-a) (-b)]
    _ = a + (((-a) + b) + (-b)) := by rw [fadd_comm b (-a)]
    _ = a + ((-a) + (b + (-b))) := by rw [fadd_assoc (-a) b (-b)]
    _ = (a + (-a)) + (b + (-b)) := (fadd_assoc _ _ _).symm
    _ = 0 + 0 := by rw [fadd_neg_cancel, fadd_neg_cancel]
    _ = 0 := fzero_add 0

theorem fneg_mul (a b : F) : (-a) * b = -(a * b) := by
  apply Eq.symm
  apply fneg_eq_of_add_eq_zero
  calc a * b + (-a) * b = (a + (-a)) * b := (fright_distrib a (-a) b).symm
    _ = 0 * b := by rw [fadd_neg_cancel]
    _ = 0 := fzero_mul b

theorem fmul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [fmul_comm, fmul_comm a b]
  exact fneg_mul b a

theorem fneg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fsub_eq_add_neg (a b : F) : a - b = a + (-b) := rfl

theorem fsub_self (a : F) : a - a = 0 := fadd_neg_cancel a

theorem feq_of_sub_eq_zero {a b : F} (h : a - b = 0) : a = b := by
  have h1 := congrArg (fun x => x + b) h
  change (a + (-b)) + b = 0 + b at h1
  rw [fadd_assoc, fneg_add_cancel, fadd_zero, fzero_add] at h1
  exact h1

theorem fmul_inv_cancel {a : F} (ha : a ≠ 0) : a * finv a = 1 := by
  rw [fone_eq]
  exact CommField.mul_inv_cancel a ha

theorem finv_mul_cancel {a : F} (ha : a ≠ 0) : finv a * a = 1 := by
  rw [fmul_comm]
  exact fmul_inv_cancel ha

theorem fmul_eq_zero_iff {a b : F} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => finv a * x) h
      rw [fmul_zero, ← fmul_assoc, finv_mul_cancel ha, fone_mul] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, fzero_mul]
    | inr hb => rw [hb, fmul_zero]

theorem fmul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  cases (fmul_eq_zero_iff.mp h) with
  | inl ha0 => exact ha ha0
  | inr hb0 => exact hb hb0

theorem finv_ne_zero {a : F} (ha : a ≠ 0) : finv a ≠ 0 := by
  intro h
  have h1 := fmul_inv_cancel ha
  rw [h, fmul_zero] at h1
  exact fone_ne_zero h1.symm

theorem fneg_ne_zero {a : F} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  apply ha
  have h1 := congrArg Neg.neg h
  rw [fneg_neg, fneg_zero] at h1
  exact h1

theorem natCastF_zero : natCastF (F := F) 0 = 0 := rfl
theorem natCastF_one : natCastF (F := F) 1 = 1 := rfl
theorem natCastF_succ (n : Nat) : natCastF (F := F) (n + 1) = natCastF n + 1 := by
  change CommField.add (natCastF n) CommField.one = CommField.add (natCastF n) 1
  rw [← fone_eq]

theorem natCastF_add (m n : Nat) : natCastF (F := F) (m + n) = natCastF m + natCastF n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, natCastF_zero, fadd_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, natCastF_succ, ih, natCastF_succ, fadd_assoc]

theorem natCastF_mul (m n : Nat) : natCastF (F := F) (m * n) = natCastF m * natCastF n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, natCastF_zero, fmul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, natCastF_add, ih, natCastF_succ, fleft_distrib, fmul_one]

theorem ftwo_eq : (2 : F) = 1 + 1 := by
  change natCastF 2 = 1 + 1
  rw [natCastF_succ, natCastF_one]

theorem ftwo_mul (a : F) : (2 : F) * a = a + a := by
  rw [ftwo_eq, fright_distrib, fone_mul]

theorem feq_zero_of_add_self_eq_zero {a : F} (h2 : (2 : F) ≠ 0) (h : a + a = 0) : a = 0 := by
  rw [← ftwo_mul] at h
  cases (fmul_eq_zero_iff.mp h) with
  | inl h20 => exact absurd h20 h2
  | inr ha => exact ha

theorem fneg_eq_self_iff {a : F} (h2 : (2 : F) ≠ 0) : -a = a ↔ a = 0 := by
  constructor
  · intro h
    apply feq_zero_of_add_self_eq_zero h2
    calc a + a = (-a) + a := by rw [h]
      _ = 0 := fneg_add_cancel a
  · intro h
    rw [h, fneg_zero]

end CommFieldLemmas

end FieldCore

section FinSumsAndMatrices

open CommFieldLemmas

/-- Sum of `f : Fin n → F` over `0 .. n-1`. -/
def finSum {F : Type} [CommField F] : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Product of `f : Fin n → F` over `0 .. n-1`. -/
def finProd {F : Type} [CommField F] : (n : Nat) → (Fin n → F) → F
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

section SumLemmas

variable {F : Type} [CommField F]

theorem finSum_zero_fn (n : Nat) : finSum n (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih, fzero_add]

theorem finSum_add (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
    unfold finSum
    exact (fzero_add 0).symm
  | succ n ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [fadd_assoc, ← fadd_assoc (finSum n fun i => g i.castSucc) (f ⟨n, _⟩) (g ⟨n, _⟩),
        fadd_comm (finSum n fun i => g i.castSucc) (f ⟨n, _⟩),
        fadd_assoc (f ⟨n, _⟩), ← fadd_assoc]

theorem finSum_smul_left (n : Nat) (c : F) (f : Fin n → F) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
    unfold finSum
    exact (fmul_zero c).symm
  | succ n ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc), fleft_distrib]

theorem finSum_smul_right (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero =>
    unfold finSum
    exact (fzero_mul c).symm
  | succ n ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc), fright_distrib]

theorem finSum_neg (n : Nat) (f : Fin n → F) :
    finSum n (fun i => - f i) = - finSum n f := by
  induction n with
  | zero =>
    unfold finSum
    exact fneg_zero.symm
  | succ n ih =>
    unfold finSum
    rw [ih (fun i => f i.castSucc), fneg_add]

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  have hf : f = g := funext h
  rw [hf]

theorem finSum_const (n : Nat) (c : F) :
    finSum n (fun _ : Fin n => c) = natCastF n * c := by
  induction n with
  | zero =>
    unfold finSum
    rw [natCastF_zero, fzero_mul]
  | succ n ih =>
    unfold finSum
    rw [ih, natCastF_succ, fright_distrib, fone_mul]

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finSum_ite_eq (n : Nat) (k : Fin n) (c : F) :
    finSum n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [finSum_succ]
    by_cases hk : k.val = n
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk_eq
      have h0 : (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else (0 : F)) =
                (fun _ => 0) := by
        funext i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
        simp [hne]
      rw [h0, finSum_zero_fn, fzero_add]
      simp
    · have hk_lt : k.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let k' : Fin n := ⟨k.val, hk_lt⟩
      have h0 : (fun i : Fin n => if i.castSucc = k then c else (0 : F)) =
                (fun i : Fin n => if i = k' then c else 0) := by
        funext i
        by_cases hik : i = k'
        · have hik' : i.castSucc = k := Fin.ext (show i.castSucc.val = k.val from congrArg (Fin.val (n := n)) hik)
          simp only [hik', ite_true]
          simp only [hik, ite_true]
        · have hik' : i.castSucc ≠ k := fun h => hik (Fin.ext (show i.val = k'.val from congrArg (Fin.val (n := n + 1)) h))
          simp only [hik', ite_false]
          simp only [hik, ite_false]
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h
        exact hk (congrArg Fin.val h).symm
      rw [h0, ih k']
      change c + (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k then c else 0) = c
      simp [hlast, fadd_zero]

theorem finSum_succ_first (n : Nat) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f i.succ) := by
  induction n with
  | zero =>
    change finSum 0 (fun i => f i.castSucc) + f ⟨0, Nat.lt_succ_self 0⟩ =
           f 0 + finSum 0 (fun i => f i.succ)
    change 0 + f 0 = f 0 + 0
    rw [fzero_add, fadd_zero]
  | succ n ih =>
    rw [finSum_succ]
    have h1 := ih (fun i => f i.castSucc)
    rw [h1, fadd_assoc]
    rfl

theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin n → F) :
    finSum m (fun i => f (i.cast h)) = finSum n f := by
  subst h
  rfl

theorem finSum_split_add (m k : Nat) (f : Fin (m + k) → F) :
    finSum (m + k) f =
      finSum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m k)⟩) +
      finSum k (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction k with
  | zero =>
    have h0 : finSum (m + 0) f = finSum m (fun i => f (i.cast rfl)) := rfl
    rw [h0]
    have hs : finSum 0 (fun j : Fin 0 => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) = 0 := rfl
    rw [hs, fadd_zero]
    rfl
  | succ k ih =>
    have h_eq : m + (k + 1) = (m + k) + 1 := (Nat.add_assoc m k 1).symm
    have hs : finSum (m + (k + 1)) f = finSum ((m + k) + 1) (fun i => f (i.cast h_eq.symm)) :=
      (finSum_cast h_eq.symm f).symm
    rw [hs, finSum_succ]
    have ih' := ih (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ _)⟩)
    have h_left : finSum (m + k) (fun i => f ((i.castSucc).cast h_eq.symm)) =
        finSum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (k + 1))⟩) +
        finSum k (fun j => f ⟨m + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) m⟩) := by
      have hc : (fun i : Fin (m + k) => f ((i.castSucc).cast h_eq.symm)) =
          (fun i : Fin (m + k) => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ _)⟩) := by
        funext i; rfl
      rw [hc, ih']
    rw [h_left, fadd_assoc]
    rfl

theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = finSum n (fun _ => 0)
    rw [finSum_zero_fn]
  | succ m ih =>
    rw [finSum_succ, ih (fun i j => f i.castSucc j)]
    rw [← finSum_add n (fun j => finSum m (fun i => f i.castSucc j)) (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)]
    apply finSum_congr
    intro j
    rw [finSum_succ]

end SumLemmas

end FinSumsAndMatrices

section MatrixDefinitions

open CommFieldLemmas

abbrev Mat (F : Type) (n : Nat) := Fin n → Fin n → F

def dot {F : Type} [CommField F] (n : Nat) (u v : Fin n → F) : F :=
  finSum n (fun k => u k * v k)

def matMul {F : Type} [CommField F] (n : Nat) (A B : Mat F n) : Mat F n :=
  fun i j => finSum n (fun k => A i k * B k j)

def matTranspose {F : Type} [CommField F] (n : Nat) (A : Mat F n) : Mat F n :=
  fun i j => A j i

def idMat (F : Type) [CommField F] (n : Nat) : Mat F n :=
  fun i j => if i = j then 1 else 0

def allOnesMat (F : Type) [CommField F] (n : Nat) : Mat F n :=
  fun _ _ => 1

/-- Exact definition of a Hadamard-type (H-type) matrix over field `F`: `H * Hᵀ = n • I`. -/
def IsHTypeMatrix (F : Type) [CommField F] (n : Nat) (H : Mat F n) : Prop :=
  ∀ i j : Fin n, dot n (H i) (H j) = if i = j then natCastF n else 0

/-- Nowhere-zero condition (Kojima's original 2019 non-zero entry requirement). -/
def IsNowhereZero (F : Type) [CommField F] (n : Nat) (H : Mat F n) : Prop :=
  ∀ i j : Fin n, H i j ≠ 0

/-- `x` is a square in `F`. -/
def IsSquare (F : Type) [CommField F] (x : F) : Prop :=
  ∃ s : F, s * s = x

section BasicMatrixLemmas

variable {F : Type} [CommField F]

theorem dot_comm (n : Nat) (u v : Fin n → F) : dot n u v = dot n v u := by
  unfold dot
  apply finSum_congr
  intro k
  exact fmul_comm _ _

theorem dot_add_left (n : Nat) (u₁ u₂ v : Fin n → F) :
    dot n (fun k => u₁ k + u₂ k) v = dot n u₁ v + dot n u₂ v := by
  unfold dot
  rw [← finSum_add]
  apply finSum_congr
  intro k
  exact fright_distrib _ _ _

theorem dot_smul_left (n : Nat) (c : F) (u v : Fin n → F) :
    dot n (fun k => c * u k) v = c * dot n u v := by
  unfold dot
  rw [← finSum_smul_left]
  apply finSum_congr
  intro k
  exact fmul_assoc _ _ _

theorem dot_smul_right (n : Nat) (u v : Fin n → F) (c : F) :
    dot n u (fun k => c * v k) = c * dot n u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_ite_left (n : Nat) (k : Fin n) (c : F) (v : Fin n → F) :
    dot n (fun i => if i = k then c else 0) v = c * v k := by
  unfold dot
  have hfn : (fun i : Fin n => (if i = k then c else 0) * v i) =
      (fun i : Fin n => if i = k then c * v k else 0) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi, fzero_mul]
  rw [hfn, finSum_ite_eq]

theorem dot_ite_right (n : Nat) (u : Fin n → F) (k : Fin n) (c : F) :
    dot n u (fun i => if i = k then c else 0) = u k * c := by
  rw [dot_comm, dot_ite_left, fmul_comm]

theorem dot_const_left (n : Nat) (c : F) (v : Fin n → F) :
    dot n (fun _ => c) v = c * finSum n v := by
  unfold dot
  exact finSum_smul_left n c v

theorem dot_const_right (n : Nat) (u : Fin n → F) (c : F) :
    dot n u (fun _ => c) = finSum n u * c := by
  unfold dot
  exact finSum_smul_right n u c

theorem dot_const_const (n : Nat) (a b : F) :
    dot n (fun _ => a) (fun _ => b) = natCastF n * (a * b) := by
  unfold dot
  exact finSum_const n (a * b)

theorem isHType_iff_matMul (n : Nat) (H : Mat F n) :
    IsHTypeMatrix F n H ↔ ∀ i j : Fin n, matMul n H (matTranspose n H) i j = if i = j then natCastF n else 0 := by
  rfl

/-- When `char(F) ∣ n` (i.e. `(n : F) = 0`), the all-1s matrix `J_n` is a nowhere-zero H-type matrix. -/
theorem char_divides_n_all_ones (n : Nat) (hn : (n : F) = 0) :
    IsHTypeMatrix F n (allOnesMat F n) ∧ IsNowhereZero F n (allOnesMat F n) := by
  constructor
  · intro i j
    unfold allOnesMat
    rw [dot_const_const, fmul_one, fmul_one]
    have hnc : natCastF (F := F) n = 0 := hn
    rw [hnc]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  · intro i j
    exact fone_ne_zero

/-- Order 1 H-type matrix `[[1]]` exists over every field and is nowhere-zero. -/
theorem order_one_htype :
    IsHTypeMatrix F 1 (allOnesMat F 1) ∧ IsNowhereZero F 1 (allOnesMat F 1) := by
  constructor
  · intro i j
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hi hj
    unfold allOnesMat
    rw [dot_const_const, fmul_one, fmul_one, natCastF_one]
    simp
  · intro i j
    exact fone_ne_zero

/-- Order 2 Hadamard matrix `[[1, 1], [1, -1]]` is nowhere-zero H-type over every field with `2 ≠ 0`. -/
def mat2 (F : Type) [CommField F] : Mat F 2
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => -1

theorem order_two_htype :
    IsHTypeMatrix F 2 (mat2 F) ∧ IsNowhereZero F 2 (mat2 F) := by
  have di : ∀ (f : Fin 2 → F), finSum 2 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    intro f
    change (0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩ = f ⟨0, by omega⟩ + f ⟨1, by omega⟩
    rw [fzero_add]
  constructor
  · intro i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    unfold dot
    rw [di]
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · simp only [mat2, fmul_one, ite_true]
      exact ftwo_eq.symm
    · simp [mat2, fmul_neg, fmul_one, fadd_neg_cancel]
    · simp [mat2, fmul_one, fadd_neg_cancel]
    · simp only [mat2, fneg_mul_neg, fmul_one, ite_true]
      exact ftwo_eq.symm
  · intro i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · exact fone_ne_zero
    · exact fone_ne_zero
    · exact fone_ne_zero
    · exact fneg_ne_zero fone_ne_zero

end BasicMatrixLemmas

end MatrixDefinitions

section ConstructiveFamilies

open CommFieldLemmas

/-- Affine-circulant matrix `M i j = if i = j then a else b` (i.e. `(a - b) I + b J`). -/
def affMat (F : Type) [CommField F] (n : Nat) (a b : F) : Mat F n :=
  fun i j => if i = j then a else b

section AffMatLemmas

variable {F : Type} [CommField F]

theorem affMat_row_eq (n : Nat) (a b : F) (i j : Fin n) :
    affMat F n a b i j = (if j = i then (a - b) else 0) + b := by
  unfold affMat
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    change a = (a + (-b)) + b
    rw [fadd_assoc, fneg_add_cancel, fadd_zero]
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, hji, ite_false]
    rw [fzero_add]

theorem fadd_swap_mid (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [fadd_assoc a b (c + d), ← fadd_assoc b c d, fadd_comm b c, fadd_assoc c b d, ← fadd_assoc a c (b + d)]

theorem dot_affMat (n : Nat) (a b c d : F) (i j : Fin n) :
    dot n (affMat F n a b i) (affMat F n c d j) =
      (if i = j then (a - b) * (c - d) else 0) +
      (a - b) * d + b * (c - d) + natCastF n * (b * d) := by
  have h1 : (fun k => affMat F n a b i k) = (fun k => (if k = i then a - b else 0) + b) := by
    funext k; exact affMat_row_eq n a b i k
  have h2 : (fun k => affMat F n c d j k) = (fun k => (if k = j then c - d else 0) + d) := by
    funext k; exact affMat_row_eq n c d j k
  have dot_add_right : ∀ u v₁ v₂ : Fin n → F,
      dot n u (fun k => v₁ k + v₂ k) = dot n u v₁ + dot n u v₂ := by
    intro u v₁ v₂
    rw [dot_comm, dot_add_left, dot_comm n u v₁, dot_comm n u v₂]
  have t1 : dot n (fun k => if k = i then a - b else 0) (fun k => if k = j then c - d else 0) =
      if i = j then (a - b) * (c - d) else 0 := by
    rw [dot_ite_left]
    by_cases hij : i = j
    · simp only [hij, ite_true]
    · simp only [hij, ite_false, fmul_zero]
  have t2 : dot n (fun k => if k = i then a - b else 0) (fun _ => d) = (a - b) * d :=
    dot_ite_left n i (a - b) (fun _ => d)
  have t3 : dot n (fun _ => b) (fun k => if k = j then c - d else 0) = b * (c - d) :=
    dot_ite_right n (fun _ => b) j (c - d)
  have t4 : dot n (fun _ => b) (fun _ => d) = natCastF n * (b * d) :=
    dot_const_const n b d
  have h1' : affMat F n a b i = fun k => (if k = i then a - b else 0) + b := h1
  have h2' : affMat F n c d j = fun k => (if k = j then c - d else 0) + d := h2
  rw [h1', h2', dot_add_left, dot_add_right, dot_add_right, t1, t2, t3, t4]
  rw [← fadd_assoc ((if i = j then (a - b) * (c - d) else 0) + (a - b) * d) (b * (c - d)) (natCastF n * (b * d))]

theorem affMat_nowhere_zero {n : Nat} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsNowhereZero F n (affMat F n a b) := by
  intro i j
  unfold affMat
  by_cases hij : i = j
  · simp only [hij, ite_true]; exact ha
  · simp only [hij, ite_false]; exact hb

/-- Algebraic characterization of `affMat` as an H-type matrix:
    `(a - b)^2 = n` and `2(a - b)b + n b^2 = 0`. -/
theorem affMat_isHType_of (n : Nat) (a b : F)
    (hdiag : (a - b) * (a - b) = natCastF n)
    (hoff : (2 : F) * ((a - b) * b) + natCastF n * (b * b) = 0) :
    IsHTypeMatrix F n (affMat F n a b) := by
  intro i j
  rw [dot_affMat]
  have hmid : (a - b) * b + b * (a - b) = (2 : F) * ((a - b) * b) := by
    rw [fmul_comm b (a - b), ← ftwo_mul]
  rw [fadd_assoc (if i = j then (a - b) * (a - b) else 0) ((a - b) * b) (b * (a - b)),
      hmid, fadd_assoc (if i = j then (a - b) * (a - b) else 0) ((2 : F) * ((a - b) * b)) (natCastF n * (b * b)),
      hoff, fadd_zero]
  by_cases hij : i = j
  · simp only [hij, ite_true, hdiag]
  · simp only [hij, ite_false]

/-- Non-standard cyclic H-type construction over any field of odd characteristic
    when `n ≠ 0` is a square `s^2`. Nowhere-zero whenever `n ≠ 2`. -/
theorem nonstd_cyclic_htype (h2 : (2 : F) ≠ 0) (n : Nat) (hn_nz : natCastF (F := F) n ≠ 0)
    (s : F) (hs : s * s = natCastF n) :
    let b := (2 : F) * finv s
    let a := -((natCastF n - (2 : F)) * finv (2 : F) * b)
    IsHTypeMatrix F n (affMat F n a b) ∧ (natCastF (F := F) n ≠ 2 → IsNowhereZero F n (affMat F n a b)) := by
  intro b a
  have hs_nz : s ≠ 0 := by
    intro hs0
    rw [hs0, fzero_mul] at hs
    exact hn_nz hs.symm
  have h2_inv : (2 : F) * finv (2 : F) = 1 := fmul_inv_cancel h2
  have hs_inv : s * finv s = 1 := fmul_inv_cancel hs_nz
  have h_sub : a - b = -s := by
    have ha_def : a = -((natCastF n - (2 : F)) * finv (2 : F) * b) := rfl
    have hnb : (natCastF n - (2 : F)) * finv (2 : F) * b + b = natCastF n * finv s := by
      calc (natCastF n - (2 : F)) * finv (2 : F) * b + b
          = ((natCastF n - (2 : F)) * finv (2 : F) + 1) * b := by
              rw [fright_distrib, fone_mul]
        _ = ((natCastF n + (-(2 : F))) * finv (2 : F) + (2 : F) * finv (2 : F)) * b := by
              rw [← h2_inv]; rfl
        _ = ((natCastF n + (-(2 : F)) + (2 : F)) * finv (2 : F)) * b := by
              rw [← fright_distrib]
        _ = (natCastF n * finv (2 : F)) * ((2 : F) * finv s) := by
              rw [fadd_assoc (natCastF n) (-(2 : F)) (2 : F), fneg_add_cancel, fadd_zero]
        _ = natCastF n * ((finv (2 : F) * (2 : F)) * finv s) := by
              rw [fmul_assoc, fmul_assoc, ← fmul_assoc (finv (2 : F)) (2 : F) (finv s)]
        _ = natCastF n * finv s := by
              rw [fmul_comm (finv (2 : F)) (2 : F), h2_inv, fone_mul]
    calc a - b = -((natCastF n - (2 : F)) * finv (2 : F) * b) + (-b) := rfl
      _ = -((natCastF n - (2 : F)) * finv (2 : F) * b + b) := (fneg_add _ _).symm
      _ = -(natCastF n * finv s) := by rw [hnb]
      _ = -((s * s) * finv s) := by rw [hs]
      _ = -(s * (s * finv s)) := by rw [fmul_assoc]
      _ = -s := by rw [hs_inv, fmul_one]
  have hdiag : (a - b) * (a - b) = natCastF n := by
    rw [h_sub, fneg_mul_neg, hs]
  have hoff : (2 : F) * ((a - b) * b) + natCastF n * (b * b) = 0 := by
    have hb2 : b * b = ((2 : F) * (2 : F)) * (finv s * finv s) := by
      change ((2 : F) * finv s) * ((2 : F) * finv s) = _
      rw [fmul_assoc, ← fmul_assoc (finv s) 2 (finv s), fmul_comm (finv s) 2,
          fmul_assoc 2 (finv s) (finv s), ← fmul_assoc 2 2 (finv s * finv s)]
    have hnb2 : natCastF n * (b * b) = (2 : F) * (2 : F) := by
      rw [hb2, ← hs, ← fmul_assoc (s * s), fmul_comm (s * s) ((2 : F) * (2 : F)),
          fmul_assoc ((2 : F) * (2 : F)) (s * s) (finv s * finv s)]
      have hss : (s * s) * (finv s * finv s) = 1 := by
        calc (s * s) * (finv s * finv s)
            = s * (s * (finv s * finv s)) := fmul_assoc _ _ _
          _ = s * ((s * finv s) * finv s) := by rw [← fmul_assoc s (finv s) (finv s)]
          _ = s * (1 * finv s) := by rw [hs_inv]
          _ = s * finv s := by rw [fone_mul]
          _ = 1 := hs_inv
      rw [hss, fmul_one]
    have h1 : (2 : F) * ((a - b) * b) = -((2 : F) * (2 : F)) := by
      rw [h_sub]
      calc (2 : F) * ((-s) * ((2 : F) * finv s))
          = (2 : F) * (-(s * ((2 : F) * finv s))) := by rw [fneg_mul]
        _ = -((2 : F) * (s * ((2 : F) * finv s))) := by rw [fmul_neg]
        _ = -((2 : F) * ((2 : F) * (s * finv s))) := by
            rw [← fmul_assoc s 2 (finv s), fmul_comm s 2, fmul_assoc 2 s (finv s)]
        _ = -((2 : F) * (2 : F)) := by rw [hs_inv, fmul_one]
    rw [h1, hnb2, fneg_add_cancel]
  constructor
  · exact affMat_isHType_of n a b hdiag hoff
  · intro hn2
    apply affMat_nowhere_zero
    · intro ha0
      have ha_neg : -a = 0 := by rw [ha0, fneg_zero]
      have hprod : ((natCastF n - (2 : F)) * finv (2 : F)) * b = 0 := by
        change -(-((natCastF n - (2 : F)) * finv (2 : F) * b)) = 0 at ha_neg
        rwa [fneg_neg] at ha_neg
      have hb_nz : b ≠ 0 := fmul_ne_zero h2 (finv_ne_zero hs_nz)
      cases fmul_eq_zero_iff.mp hprod with
      | inl h1 =>
        cases fmul_eq_zero_iff.mp h1 with
        | inl hsub0 => exact hn2 (feq_of_sub_eq_zero hsub0)
        | inr hinv2 => exact finv_ne_zero h2 hinv2
      | inr hb0 => exact hb_nz hb0
    · exact fmul_ne_zero h2 (finv_ne_zero hs_nz)

/-- Standard-form cyclic matrix of order `m + 1`: row/col `0` is `1`, inner `m × m` block is `affMat F m a b`. -/
def stdCyclicMat (F : Type) [CommField F] (m : Nat) (a b : F) : Mat F (m + 1) :=
  fun i j =>
    if i.val = 0 then 1
    else if j.val = 0 then 1
    else if i = j then a else b

/-- When `n = m + 1 ≥ 3`, `n = 2` in `F`, and `s^2 = n`,
    `stdCyclicMat F m (-1) (-1 + s)` is a nowhere-zero H-type matrix! -/
theorem std_cyclic_htype (m : Nat) (hm : m ≥ 2)
    (hcast : natCastF (F := F) (m + 1) = 2)
    (s : F) (hs : s * s = natCastF (m + 1)) :
    let a : F := -1
    let b : F := -1 + s
    IsHTypeMatrix F (m + 1) (stdCyclicMat F m a b) ∧ IsNowhereZero F (m + 1) (stdCyclicMat F m a b) := by
  intro a b
  have hs2 : s * s = 2 := by rw [hs, hcast]
  have hm_cast : natCastF (F := F) m = 1 := by
    have h1 : natCastF (F := F) m + 1 = 1 + 1 := by
      rw [← natCastF_succ, hcast, ftwo_eq]
    rw [fadd_comm (natCastF m) 1, fadd_comm (1 : F) 1] at h1
    exact fadd_left_cancel h1
  have hm_sub1 : natCastF (F := F) (m - 1) = 0 := by
    have h_eq : (m - 1) + 1 = m := Nat.sub_add_cancel (by omega)
    have h1 : natCastF (F := F) (m - 1) + 1 = 0 + 1 := by
      rw [← natCastF_succ, h_eq, hm_cast, fzero_add]
    rw [fadd_comm (natCastF (m - 1)) 1, fadd_comm (0 : F) 1] at h1
    exact fadd_left_cancel h1
  have hab_sum : (1 : F) + a + natCastF (m - 1) * b = 0 := by
    rw [hm_sub1, fzero_mul, fadd_zero]
    exact fadd_neg_cancel 1
  have hb_sq : b * b = (1 : F) + (-(2 : F) * s) + 2 := by
    change (-1 + s) * (-1 + s) = (1 : F) + (-(2 : F) * s) + 2
    calc (-1 + s) * (-1 + s)
        = (-1) * (-1) + (-1) * s + (s * (-1) + s * s) := by
            rw [fright_distrib, fleft_distrib, fleft_distrib, fadd_assoc]
      _ = 1 + (-(s + s)) + 2 := by
            rw [fneg_mul_neg, fone_mul, fneg_mul, fone_mul, fmul_neg, fmul_one, hs2,
                fadd_assoc 1 (-s) (-s + 2), ← fadd_assoc (-s) (-s) 2, ← fneg_add s s,
                ← fadd_assoc 1 (-(s + s)) 2]
      _ = (1 : F) + (-(2 : F) * s) + 2 := by
            rw [← ftwo_mul s, ← fneg_mul]
  constructor
  · intro i j
    unfold dot
    rw [finSum_succ_first]
    have hrow0 : ∀ r : Fin (m + 1), r.val = 0 → stdCyclicMat F m a b r = fun _ => 1 := by
      intro r hr; funext k; unfold stdCyclicMat; simp [hr]
    have hrow_pos : ∀ r : Fin (m + 1), r.val ≠ 0 →
        ∀ k : Fin m, stdCyclicMat F m a b r k.succ =
          if r.val - 1 = k.val then a else b := by
      intro r hr k
      unfold stdCyclicMat
      have hk0 : k.succ.val ≠ 0 := by simp
      simp only [hr, hk0, ite_false]
      by_cases hrk : r = k.succ
      · have hval : r.val - 1 = k.val := by
          have := congrArg (Fin.val (n := m + 1)) hrk
          simp at this; omega
        simp [hrk]
      · have hval : r.val - 1 ≠ k.val := by
          intro heq; apply hrk; apply Fin.ext; simp; omega
        simp [hrk, hval]
    have hcol0 : ∀ r : Fin (m + 1), stdCyclicMat F m a b r 0 = 1 := by
      intro r; unfold stdCyclicMat
      by_cases hr : r.val = 0 <;> simp [hr]
    rw [hcol0 i, hcol0 j, fmul_one]
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (by rw [hi0, hj0])
      subst hij
      simp only [ite_true]
      have hf : (fun k : Fin m => stdCyclicMat F m a b i k.succ * stdCyclicMat F m a b i k.succ) =
          (fun _ : Fin m => 1) := by
        funext k; rw [hrow0 i hi0, fmul_one]
      change 1 + finSum m (fun k => stdCyclicMat F m a b i k.succ * stdCyclicMat F m a b i k.succ) = natCastF (m + 1)
      rw [hf, finSum_const, fmul_one, hm_cast, ← ftwo_eq, hcast]
    · have hij : i ≠ j := fun h => hj0 (by rw [← h, hi0])
      simp only [hij, ite_false]
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hf : (fun k : Fin m => stdCyclicMat F m a b i k.succ * stdCyclicMat F m a b j k.succ) =
          (fun k : Fin m => (if k = j' then a else b)) := by
        funext k
        rw [hrow0 i hi0, fone_mul, hrow_pos j hj0 k]
        by_cases hkj : k = j'
        · have hv : j.val - 1 = k.val := by rw [hkj]
          simp [hkj, hv]
        · have hv : j.val - 1 ≠ k.val := fun hv => hkj (Fin.ext hv.symm)
          simp [hkj, hv]
      have hs_j : finSum m (fun k : Fin m => if k = j' then a else b) =
          a + natCastF (m - 1) * b := by
        have hsp : (fun k : Fin m => if k = j' then a else b) =
            (fun k : Fin m => (if k = j' then a - b else 0) + b) := by
          funext k
          by_cases hk : k = j'
          · simp only [hk, ite_true]
            change a = (a + (-b)) + b
            rw [fadd_assoc, fneg_add_cancel, fadd_zero]
          · simp only [hk, ite_false, fzero_add]
        rw [hsp, finSum_add, finSum_ite_eq, finSum_const, hm_cast, fone_mul]
        have hab : (a - b) + b = a := by
          change (a + (-b)) + b = a
          rw [fadd_assoc, fneg_add_cancel, fadd_zero]
        rw [hm_sub1, fzero_mul, fadd_zero, hab]
      rw [hf, hs_j, ← fadd_assoc, hab_sum]
    · have hij : i ≠ j := fun h => hi0 (by rw [h, hj0])
      simp only [hij, ite_false]
      let i' : Fin m := ⟨i.val - 1, by omega⟩
      have hf : (fun k : Fin m => stdCyclicMat F m a b i k.succ * stdCyclicMat F m a b j k.succ) =
          (fun k : Fin m => (if k = i' then a else b)) := by
        funext k
        rw [hrow0 j hj0, fmul_one, hrow_pos i hi0 k]
        by_cases hki : k = i'
        · have hv : i.val - 1 = k.val := by rw [hki]
          simp [hki, hv]
        · have hv : i.val - 1 ≠ k.val := fun hv => hki (Fin.ext hv.symm)
          simp [hki, hv]
      have hs_i : finSum m (fun k : Fin m => if k = i' then a else b) =
          a + natCastF (m - 1) * b := by
        have hsp : (fun k : Fin m => if k = i' then a else b) =
            (fun k : Fin m => (if k = i' then a - b else 0) + b) := by
          funext k
          by_cases hk : k = i'
          · simp only [hk, ite_true]
            change a = (a + (-b)) + b
            rw [fadd_assoc, fneg_add_cancel, fadd_zero]
          · simp only [hk, ite_false, fzero_add]
        rw [hsp, finSum_add, finSum_ite_eq, finSum_const, hm_cast, fone_mul]
        have hab : (a - b) + b = a := by
          change (a + (-b)) + b = a
          rw [fadd_assoc, fneg_add_cancel, fadd_zero]
        rw [hm_sub1, fzero_mul, fadd_zero, hab]
      rw [hf, hs_i, ← fadd_assoc, hab_sum]
    · let i' : Fin m := ⟨i.val - 1, by omega⟩
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hf : (fun k : Fin m => stdCyclicMat F m a b i k.succ * stdCyclicMat F m a b j k.succ) =
          (fun k : Fin m => affMat F m a b i' k * affMat F m a b j' k) := by
        funext k
        rw [hrow_pos i hi0 k, hrow_pos j hj0 k]
        unfold affMat
        by_cases hki : i' = k <;> by_cases hkj : j' = k
        · have hvi : i.val - 1 = k.val := by rw [← hki]
          have hvj : j.val - 1 = k.val := by rw [← hkj]
          simp [hki, hkj, hvi, hvj]
        · have hvi : i.val - 1 = k.val := by rw [← hki]
          have hvj : j.val - 1 ≠ k.val := fun hv => hkj (Fin.ext hv)
          simp [hki, hkj, hvi, hvj]
        · have hvi : i.val - 1 ≠ k.val := fun hv => hki (Fin.ext hv)
          have hvj : j.val - 1 = k.val := by rw [← hkj]
          simp [hki, hkj, hvi, hvj]
        · have hvi : i.val - 1 ≠ k.val := fun hv => hki (Fin.ext hv)
          have hvj : j.val - 1 ≠ k.val := fun hv => hkj (Fin.ext hv)
          simp [hki, hkj, hvi, hvj]
      change 1 + finSum m (fun k => stdCyclicMat F m a b i k.succ * stdCyclicMat F m a b j k.succ) = _
      rw [hf]
      have hdot : finSum m (fun k => affMat F m a b i' k * affMat F m a b j' k) =
          dot m (affMat F m a b i') (affMat F m a b j') := rfl
      rw [hdot, dot_affMat, hm_cast, fone_mul]
      have h_ab2 : (a - b) * (a - b) = 2 := by
        have hab_eq : a - b = -s := by
          change (-1 : F) + (-(-1 + s)) = -s
          rw [fneg_add, fneg_neg, ← fadd_assoc, fneg_add_cancel, fzero_add]
        rw [hab_eq, fneg_mul_neg, hs2]
      have h_cross : (a - b) * b + b * (a - b) = (2 : F) * (a * b) + (-((2 : F) * (b * b))) := by
        have h1 : (a - b) * b = a * b + (-(b * b)) := by
          change (a + (-b)) * b = a * b + (-(b * b))
          rw [fright_distrib, fneg_mul b b]
        rw [fmul_comm b (a - b), h1, ← ftwo_mul, fleft_distrib, fmul_neg]
      have h_2ab : (2 : F) * (a * b) = 2 + (-(2 : F) * s) := by
        change (2 : F) * ((-1) * (-1 + s)) = 2 + (-(2 : F) * s)
        rw [fneg_mul, fone_mul, fneg_add, fneg_neg, fleft_distrib, fmul_one, fmul_neg, fneg_mul]
      have h_cross_b2 : (a - b) * b + b * (a - b) + b * b = (2 : F) * (a * b) + (-(b * b)) := by
        rw [h_cross, fadd_assoc]
        have hbb : (-((2 : F) * (b * b))) + b * b = -(b * b) := by
          rw [ftwo_mul (b * b), fneg_add, fadd_assoc, fneg_add_cancel, fadd_zero]
        rw [hbb]
      by_cases hij : i = j
      · have hij' : i' = j' := Fin.ext (show i'.val = j'.val by
          have := congrArg (Fin.val (n := m + 1)) hij
          dsimp only [i', j']; omega)
        simp only [hij, hij', ite_true, hcast]
        have hsq : ((a - b) * (a - b) + (a - b) * b + b * (a - b) + b * b) = a * a := by
          have hc1 : (a - b) * (a - b) + (a - b) * b = (a - b) * a := by
            rw [← fleft_distrib]
            congr 1; change (a + (-b)) + b = a; rw [fadd_assoc, fneg_add_cancel, fadd_zero]
          have hc2 : b * (a - b) + b * b = b * a := by
            rw [← fleft_distrib]
            congr 1; change (a + (-b)) + b = a; rw [fadd_assoc, fneg_add_cancel, fadd_zero]
          rw [fadd_assoc ((a - b) * (a - b) + (a - b) * b) (b * (a - b)) (b * b),
              hc1, hc2, ← fright_distrib]
          congr 1; change (a + (-b)) + b = a; rw [fadd_assoc, fneg_add_cancel, fadd_zero]
        rw [hsq]
        change (1 : F) + (-1) * (-1) = 2
        rw [fneg_mul_neg, fone_mul, ← ftwo_eq]
      · have hij' : i' ≠ j' := by
          intro heq; apply hij; apply Fin.ext
          have := congrArg (Fin.val (n := m)) heq
          dsimp only [i', j'] at this; omega
        simp only [hij, hij', ite_false, fzero_add]
        rw [h_cross_b2, h_2ab, hb_sq]
        rw [fneg_add, fneg_add,
            fadd_comm (-(1 : F) + -(-(2 : F) * s)) (-(2 : F)),
            fadd_swap_mid 2 (-(2 : F) * s) (-(2 : F)) (-(1 : F) + -(-(2 : F) * s)),
            fadd_neg_cancel, fzero_add, fadd_comm (-(1 : F)) (-(-(2 : F) * s)),
            ← fadd_assoc (-(2 : F) * s) (-(-(2 : F) * s)) (-(1 : F)),
            fadd_neg_cancel, fzero_add, fadd_neg_cancel]
  · intro i j
    unfold stdCyclicMat
    by_cases hi0 : i.val = 0
    · simp only [hi0, ite_true]; exact fone_ne_zero
    · by_cases hj0 : j.val = 0
      · simp only [hi0, hj0, ite_false, ite_true]; exact fone_ne_zero
      · by_cases hij : i = j
        · simp only [hj0, hij, ite_false, ite_true]
          exact fneg_ne_zero fone_ne_zero
        · simp only [hi0, hj0, hij, ite_false]
          intro hb0
          have hs_eq : s = 1 := by
            have h1 : 1 + (-1 + s) = 1 + 0 := congrArg (fun x => 1 + x) hb0
            rw [← fadd_assoc, fadd_neg_cancel, fzero_add, fadd_zero] at h1
            exact h1
          have h12 : (1 : F) = 2 := by
            calc (1 : F) = 1 * 1 := (fmul_one 1).symm
              _ = s * s := by rw [hs_eq]
              _ = 2 := hs2
          have h21 : (2 : F) - 1 = 0 := by rw [← h12, fsub_self]
          have hft : (2 : F) - 1 = (1 + 1 : F) + (-1) := by rw [← ftwo_eq]; rfl
          rw [hft, fadd_assoc, fadd_neg_cancel, fadd_zero] at h21
          exact fone_ne_zero h21

/-- **Complete Constructive Theorem for Square Orders in Odd Characteristic**:
    For ANY field `F` with `2 ≠ 0`, and ANY `n ≥ 1` with `(n : F) ≠ 0`, if `n` is a square in `F`,
    then there exists a **nowhere-zero** H-type matrix of order `n` over `F`. -/
theorem odd_square_implies_nowhere_zero_htype (h2 : (2 : F) ≠ 0) (n : Nat) (hn : n ≥ 1)
    (hn_nz : natCastF (F := F) n ≠ 0) (hsq : IsSquare F (natCastF n)) :
    ∃ H : Mat F n, IsHTypeMatrix F n H ∧ IsNowhereZero F n H := by
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨allOnesMat F 1, order_one_htype⟩
  · by_cases hn2 : n = 2
    · subst hn2
      exact ⟨mat2 F, order_two_htype⟩
    · have hn3 : n ≥ 3 := by omega
      rcases hsq with ⟨s, hs⟩
      by_cases hcast2 : natCastF (F := F) n = 2
      · obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
        subst hm_eq
        have hm2 : m ≥ 2 := by omega
        exact ⟨stdCyclicMat F m (-1) (-1 + s), std_cyclic_htype m hm2 hcast2 s hs⟩
      · have hnc := nonstd_cyclic_htype h2 n hn_nz s hs
        exact ⟨_, hnc.1, hnc.2 hcast2⟩

end AffMatLemmas

end ConstructiveFamilies


section EvenAndGeneralConstructions

open CommFieldLemmas

/-- `2m × 2m` block-circulant matrix `[[B, C], [C, -B]]` where
    `B = affMat F m (x + y) y` and `C = affMat F m (z + w) w`. -/
def blockCircEvenMat (F : Type) [CommField F] (m : Nat) (x z y w : F) : Mat F (m + m) :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        affMat F m (x + y) y ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        affMat F m (z + w) w ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
    else
      if hj : j.val < m then
        affMat F m (z + w) w ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
      else
        -(affMat F m (x + y) y ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩)

section BlockCircLemmas

variable {F : Type} [CommField F]

theorem blockCircEven_nowhere_zero (m : Nat) (x z y w : F)
    (hy : y ≠ 0) (hw : w ≠ 0) (hxy : x + y ≠ 0) (hzw : z + w ≠ 0) :
    IsNowhereZero F (m + m) (blockCircEvenMat F m x z y w) := by
  intro i j
  unfold blockCircEvenMat
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [hi, hj, dite_true]
    exact affMat_nowhere_zero hxy hy ⟨i.val, hi⟩ ⟨j.val, hj⟩
  · simp only [hi, hj, dite_true, dite_false]
    exact affMat_nowhere_zero hzw hw ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
  · simp only [hi, hj, dite_false, dite_true]
    exact affMat_nowhere_zero hzw hw ⟨i.val - m, by omega⟩ ⟨j.val, hj⟩
  · simp only [hi, hj, dite_false]
    exact fneg_ne_zero (affMat_nowhere_zero hxy hy ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩)

theorem blockCircEven_isHType (m : Nat) (hm_nz : natCastF (F := F) m ≠ 0)
    (x z u v : F)
    (hxz : x * x + z * z = natCastF (m + m))
    (huv : u * u + v * v = natCastF (m + m)) :
    let y := (u - x) * finv (natCastF m)
    let w := (v - z) * finv (natCastF m)
    IsHTypeMatrix F (m + m) (blockCircEvenMat F m x z y w) := by
  intro y w i j
  have hm_inv : natCastF (F := F) m * finv (natCastF m) = 1 := fmul_inv_cancel hm_nz
  have h_my : natCastF (F := F) m * y = u - x := by
    change natCastF m * ((u - x) * finv (natCastF m)) = u - x
    rw [fmul_comm (u - x) (finv (natCastF m)), ← fmul_assoc, hm_inv, fone_mul]
  have h_mw : natCastF (F := F) m * w = v - z := by
    change natCastF m * ((v - z) * finv (natCastF m)) = v - z
    rw [fmul_comm (v - z) (finv (natCastF m)), ← fmul_assoc, hm_inv, fone_mul]
  have h_diag_b : (x + y) - y = x := by
    change (x + y) + (-y) = x
    rw [fadd_assoc, fadd_neg_cancel, fadd_zero]
  have h_diag_c : (z + w) - w = z := by
    change (z + w) + (-w) = z
    rw [fadd_assoc, fadd_neg_cancel, fadd_zero]
  -- Helper: (x + m*y)^2 + (z + m*w)^2 = u^2 + v^2 = 2m
  have h_bb_cc : ∀ a b : Fin m,
      dot m (affMat F m (x + y) y a) (affMat F m (x + y) y b) +
      dot m (affMat F m (z + w) w a) (affMat F m (z + w) w b) =
        if a = b then natCastF (m + m) else 0 := by
    intro a b
    rw [dot_affMat, dot_affMat, h_diag_b, h_diag_c]
    -- Expand (d + xy + yx + m yy) + (d' + zw + wz + m ww)
    -- Wait: let's compute (x*y + y*x + m*y*y) + (z*w + w*z + m*w*w) = 0!
    -- Multiply by m: m*(2xy + m y^2 + 2zw + m w^2) = ((x+my)^2 - x^2) + ((z+mw)^2 - z^2) = (u^2 + v^2) - (x^2 + z^2) = 0!
    have hoff_sum : ((x * y + y * x) + natCastF m * (y * y)) +
        ((z * w + w * z) + natCastF m * (w * w)) = 0 := by
      have hm_kill : ∀ t : F, natCastF (F := F) m * t = 0 → t = 0 := by
        intro t ht
        cases fmul_eq_zero_iff.mp ht with
        | inl hm0 => exact absurd hm0 hm_nz
        | inr ht0 => exact ht0
      apply hm_kill
      have h_sub_cancel : ∀ A B : F, (A + B) - A = B := by
        intro A B
        change (A + B) + (-A) = B
        rw [fadd_comm A B, fadd_assoc, fadd_neg_cancel, fadd_zero]
      have h_mul_sq : ∀ A B : F, A * (A * (B * B)) = (A * B) * (A * B) := by
        intro A B
        calc A * (A * (B * B))
            = (A * A) * (B * B) := (fmul_assoc _ _ _).symm
          _ = ((A * A) * B) * B := (fmul_assoc _ _ _).symm
          _ = (A * (A * B)) * B := by rw [fmul_assoc A A B]
          _ = ((A * B) * A) * B := by rw [fmul_comm A (A * B)]
          _ = (A * B) * (A * B) := fmul_assoc _ _ _
      have h_exp1 : natCastF m * ((x * y + y * x) + natCastF m * (y * y)) = u * u - x * x := by
        have hmy : x + natCastF m * y = u := by
          rw [h_my]
          change x + (u + (-x)) = u
          rw [fadd_comm u (-x), ← fadd_assoc, fadd_neg_cancel, fzero_add]
        have hu2 : u * u = x * x + (x * (natCastF m * y) + (natCastF m * y) * x) + (natCastF m * y) * (natCastF m * y) := by
          rw [← hmy, fright_distrib, fleft_distrib, fleft_distrib,
              fadd_assoc (x * x) (x * (natCastF m * y)) ((natCastF m * y) * x + (natCastF m * y) * (natCastF m * y)),
              ← fadd_assoc (x * (natCastF m * y)) ((natCastF m * y) * x) ((natCastF m * y) * (natCastF m * y)),
              ← fadd_assoc]
        have h_eq1 : natCastF m * (x * y + y * x) = x * (natCastF m * y) + (natCastF m * y) * x := by
          rw [fleft_distrib]
          congr 1
          · rw [← fmul_assoc, fmul_comm (natCastF m) x, fmul_assoc]
          · rw [← fmul_assoc]
        rw [fleft_distrib, h_eq1, h_mul_sq, hu2, fadd_assoc (x * x), h_sub_cancel]
      have h_exp2 : natCastF m * ((z * w + w * z) + natCastF m * (w * w)) = v * v - z * z := by
        have hmw : z + natCastF m * w = v := by
          rw [h_mw]
          change z + (v + (-z)) = v
          rw [fadd_comm v (-z), ← fadd_assoc, fadd_neg_cancel, fzero_add]
        have hv2 : v * v = z * z + (z * (natCastF m * w) + (natCastF m * w) * z) + (natCastF m * w) * (natCastF m * w) := by
          rw [← hmw, fright_distrib, fleft_distrib, fleft_distrib,
              fadd_assoc (z * z) (z * (natCastF m * w)) ((natCastF m * w) * z + (natCastF m * w) * (natCastF m * w)),
              ← fadd_assoc (z * (natCastF m * w)) ((natCastF m * w) * z) ((natCastF m * w) * (natCastF m * w)),
              ← fadd_assoc]
        have h_eq1 : natCastF m * (z * w + w * z) = z * (natCastF m * w) + (natCastF m * w) * z := by
          rw [fleft_distrib]
          congr 1
          · rw [← fmul_assoc, fmul_comm (natCastF m) z, fmul_assoc]
          · rw [← fmul_assoc]
        rw [fleft_distrib, h_eq1, h_mul_sq, hv2, fadd_assoc (z * z), h_sub_cancel]
      rw [fleft_distrib, h_exp1, h_exp2]
      change (u * u + (-(x * x))) + (v * v + (-(z * z))) = 0
      rw [fadd_swap_mid (u * u) (-(x * x)) (v * v) (-(z * z)), huv, ← fneg_add, hxz, fadd_neg_cancel]
    have h_regroup : ∀ d₁ d₂ p₁ q₁ r₁ p₂ q₂ r₂ : F,
        (((d₁ + p₁) + q₁) + r₁) + (((d₂ + p₂) + q₂) + r₂) =
        (d₁ + d₂) + (((p₁ + q₁) + r₁) + ((p₂ + q₂) + r₂)) := by
      intro d₁ d₂ p₁ q₁ r₁ p₂ q₂ r₂
      rw [fadd_assoc d₁ p₁ q₁, fadd_assoc d₁ (p₁ + q₁) r₁,
          fadd_assoc d₂ p₂ q₂, fadd_assoc d₂ (p₂ + q₂) r₂,
          fadd_swap_mid d₁ ((p₁ + q₁) + r₁) d₂ ((p₂ + q₂) + r₂)]
    rw [h_regroup, hoff_sum, fadd_zero]
    by_cases hab : a = b
    · simp only [hab, ite_true, hxz]
    · simp only [hab, ite_false, fzero_add]
  -- Also check B*C^T = C*B^T (both affMat are symmetric and commute!)
  have h_bc_cb : ∀ a b : Fin m,
      dot m (affMat F m (x + y) y a) (affMat F m (z + w) w b) =
      dot m (affMat F m (z + w) w a) (affMat F m (x + y) y b) := by
    intro a b
    rw [dot_affMat, dot_affMat, h_diag_b, h_diag_c]
    have hij_sym : (if a = b then x * z else (0 : F)) = (if a = b then z * x else 0) := by
      by_cases hab : a = b
      · simp only [hab, ite_true, fmul_comm]
      · simp only [hab, ite_false]
    have h_mid : x * w + y * z = z * y + w * x := by
      rw [fmul_comm x w, fmul_comm y z, fadd_comm]
    have h_yw : y * w = w * y := fmul_comm y w
    rw [hij_sym, h_yw]
    rw [fadd_assoc (if a = b then z * x else 0) (x * w) (y * z),
        fadd_assoc (if a = b then z * x else 0) (z * y) (w * x), h_mid]
  -- Now split `dot (m + m)` using `finSum_split_add`!
  unfold dot
  rw [finSum_split_add m m]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · -- Top-left block vs Top-left block
    let i' : Fin m := ⟨i.val, hi⟩
    let j' : Fin m := ⟨j.val, hj⟩
    have hl : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩ *
        blockCircEvenMat F m x z y w j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩) =
        (fun k : Fin m => affMat F m (x + y) y i' k * affMat F m (x + y) y j' k) := by
      funext k
      have hk : k.val < m := k.isLt
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_true]
      rfl
    have hr : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩ *
        blockCircEvenMat F m x z y w j ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩) =
        (fun k : Fin m => affMat F m (z + w) w i' k * affMat F m (z + w) w j' k) := by
      funext k
      have hk : ¬(m + k.val < m) := by omega
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_true, dite_false]
      have hmk : (⟨m + k.val - m, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel_left m k.val)
      rw [hmk]
    rw [hl, hr]
    change dot m (affMat F m (x + y) y i') (affMat F m (x + y) y j') +
           dot m (affMat F m (z + w) w i') (affMat F m (z + w) w j') = _
    rw [h_bb_cc i' j']
    by_cases hij : i = j
    · have hij' : i' = j' := Fin.ext (congrArg (Fin.val (n := m + m)) hij)
      simp only [hij, hij', ite_true]
    · have hij' : i' ≠ j' := fun h => hij (Fin.ext (by
        have := congrArg (Fin.val (n := m)) h; exact this))
      simp only [hij, hij', ite_false]
  · -- Top-left vs Bottom-right
    let i' : Fin m := ⟨i.val, hi⟩
    let j' : Fin m := ⟨j.val - m, by omega⟩
    have hl : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩ *
        blockCircEvenMat F m x z y w j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩) =
        (fun k : Fin m => affMat F m (x + y) y i' k * affMat F m (z + w) w j' k) := by
      funext k
      have hk : k.val < m := k.isLt
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_true, dite_false]
      rfl
    have hr : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩ *
        blockCircEvenMat F m x z y w j ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩) =
        (fun k : Fin m => -(affMat F m (z + w) w i' k * affMat F m (x + y) y j' k)) := by
      funext k
      have hk : ¬(m + k.val < m) := by omega
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_true, dite_false]
      have hmk : (⟨m + k.val - m, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel_left m k.val)
      rw [hmk, fmul_neg]
    have hij : i ≠ j := by intro heq; rw [heq] at hi; exact hj hi
    rw [hl, hr, finSum_neg]
    change dot m (affMat F m (x + y) y i') (affMat F m (z + w) w j') +
           -(dot m (affMat F m (z + w) w i') (affMat F m (x + y) y j')) = _
    rw [h_bc_cb i' j', fadd_neg_cancel]
    simp only [hij, ite_false]
  · -- Bottom-right vs Top-left
    let i' : Fin m := ⟨i.val - m, by omega⟩
    let j' : Fin m := ⟨j.val, hj⟩
    have hl : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩ *
        blockCircEvenMat F m x z y w j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩) =
        (fun k : Fin m => affMat F m (z + w) w i' k * affMat F m (x + y) y j' k) := by
      funext k
      have hk : k.val < m := k.isLt
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_true, dite_false]
      rfl
    have hr : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩ *
        blockCircEvenMat F m x z y w j ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩) =
        (fun k : Fin m => -(affMat F m (x + y) y i' k * affMat F m (z + w) w j' k)) := by
      funext k
      have hk : ¬(m + k.val < m) := by omega
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_true, dite_false]
      have hmk : (⟨m + k.val - m, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel_left m k.val)
      rw [hmk, fneg_mul]
    have hij : i ≠ j := by intro heq; rw [← heq] at hj; exact hi hj
    rw [hl, hr, finSum_neg]
    change dot m (affMat F m (z + w) w i') (affMat F m (x + y) y j') +
           -(dot m (affMat F m (x + y) y i') (affMat F m (z + w) w j')) = _
    rw [← h_bc_cb i' j', fadd_neg_cancel]
    simp only [hij, ite_false]
  · -- Bottom-right vs Bottom-right
    let i' : Fin m := ⟨i.val - m, by omega⟩
    let j' : Fin m := ⟨j.val - m, by omega⟩
    have hl : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩ *
        blockCircEvenMat F m x z y w j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right m m)⟩) =
        (fun k : Fin m => affMat F m (z + w) w i' k * affMat F m (z + w) w j' k) := by
      funext k
      have hk : k.val < m := k.isLt
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_true, dite_false]
      rfl
    have hr : (fun k : Fin m => blockCircEvenMat F m x z y w i ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩ *
        blockCircEvenMat F m x z y w j ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩) =
        (fun k : Fin m => affMat F m (x + y) y i' k * affMat F m (x + y) y j' k) := by
      funext k
      have hk : ¬(m + k.val < m) := by omega
      unfold blockCircEvenMat
      simp only [hi, hj, hk, dite_false]
      have hmk : (⟨m + k.val - m, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel_left m k.val)
      rw [hmk, fneg_mul_neg]
    rw [hl, hr, fadd_comm]
    change dot m (affMat F m (x + y) y i') (affMat F m (x + y) y j') +
           dot m (affMat F m (z + w) w i') (affMat F m (z + w) w j') = _
    rw [h_bb_cc i' j']
    by_cases hij : i = j
    · have hij' : i' = j' := Fin.ext (by
        have := congrArg (Fin.val (n := m + m)) hij
        dsimp only [i', j']; omega)
      simp only [hij, hij', ite_true]
    · have hij' : i' ≠ j' := by
        intro heq; apply hij; apply Fin.ext
        have := congrArg (Fin.val (n := m)) heq
        dsimp only [i', j'] at this; omega
      simp only [hij, hij', ite_false]

end BlockCircLemmas

section StructuralConstructions

variable {F : Type} [CommField F]

/-- Kronecker product of `A : Mat F m` and `B : Mat F k` of order `m * k`. -/
def kronMat (F : Type) [CommField F] (m k : Nat) (A : Mat F m) (B : Mat F k) : Mat F (m * k) :=
  fun i j =>
    A ⟨i.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m k))⟩
      ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m k))⟩ *
    B ⟨i.val % k, Nat.mod_lt i.val (by
      cases k with
      | zero =>
        exfalso
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_zero m))
      | succ k' => exact Nat.zero_lt_succ k')⟩
      ⟨j.val % k, Nat.mod_lt j.val (by
      cases k with
      | zero =>
        exfalso
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_zero m))
      | succ k' => exact Nat.zero_lt_succ k')⟩

/-- Helper: reindexing `finSum (m * k)` as double sum `finSum m (fun p => finSum k (fun q => ...))`. -/
theorem finSum_mul_split (m k : Nat) (f : Fin (m * k) → F) :
    finSum (m * k) f =
      finSum m (fun p => finSum k (fun q =>
        f ⟨p.val * k + q.val, by
          have hp := p.isLt
          have hq := q.isLt
          calc p.val * k + q.val < p.val * k + k := Nat.add_lt_add_left hq _
            _ = (p.val + 1) * k := by rw [Nat.succ_mul]
            _ ≤ m * k := Nat.mul_le_mul_right k hp⟩)) := by
  induction m with
  | zero =>
    rw [← finSum_cast (Nat.zero_mul k).symm]
    change 0 = 0
    rfl
  | succ m ih =>
    have hm_eq : (m + 1) * k = m * k + k := Nat.succ_mul m k
    have hs := (finSum_cast hm_eq.symm f).symm
    rw [hs, finSum_split_add (m * k) k]
    have hc : (fun i : Fin (m * k) => f ((Fin.cast hm_eq.symm) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right (m * k) k)⟩)) =
        (fun t : Fin (m * k) => f ⟨t.val, Nat.lt_of_lt_of_le t.isLt (by rw [hm_eq]; exact Nat.le_add_right _ _)⟩) := by
      funext t; rfl
    rw [hc, ih (fun t => f ⟨t.val, Nat.lt_of_lt_of_le t.isLt (by rw [hm_eq]; exact Nat.le_add_right _ _)⟩)]
    rw [finSum_succ m]
    rfl

theorem kron_nowhere_zero {m k : Nat} {A : Mat F m} {B : Mat F k}
    (hA : IsNowhereZero F m A) (hB : IsNowhereZero F k B) :
    IsNowhereZero F (m * k) (kronMat F m k A B) := by
  intro i j
  unfold kronMat
  exact fmul_ne_zero (hA _ _) (hB _ _)

theorem kron_isHType {m k : Nat} {A : Mat F m} {B : Mat F k}
    (hA : IsHTypeMatrix F m A) (hB : IsHTypeMatrix F k B) :
    IsHTypeMatrix F (m * k) (kronMat F m k A B) := by
  cases k with
  | zero =>
    intro i
    exfalso
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_zero m))
  | succ k' =>
    intro i j
    let k := k' + 1
    have hk_pos : 0 < k := Nat.zero_lt_succ k'
    unfold dot
    rw [finSum_mul_split m k]
    let p₁ : Fin m := ⟨i.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m k))⟩
    let p₂ : Fin m := ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm m k))⟩
    let q₁ : Fin k := ⟨i.val % k, Nat.mod_lt i.val hk_pos⟩
    let q₂ : Fin k := ⟨j.val % k, Nat.mod_lt j.val hk_pos⟩
    have h_inner : (fun p : Fin m => finSum k (fun q : Fin k =>
        kronMat F m k A B i ⟨p.val * k + q.val, by
          calc p.val * k + q.val < p.val * k + k := Nat.add_lt_add_left q.isLt _
            _ = (p.val + 1) * k := by rw [Nat.succ_mul]
            _ ≤ m * k := Nat.mul_le_mul_right k p.isLt⟩ *
        kronMat F m k A B j ⟨p.val * k + q.val, by
          calc p.val * k + q.val < p.val * k + k := Nat.add_lt_add_left q.isLt _
            _ = (p.val + 1) * k := by rw [Nat.succ_mul]
            _ ≤ m * k := Nat.mul_le_mul_right k p.isLt⟩)) =
        (fun p : Fin m => (A p₁ p * A p₂ p) * dot k (B q₁) (B q₂)) := by
      funext p
      have h_term : ∀ q : Fin k,
          kronMat F m k A B i ⟨p.val * k + q.val, by
            calc p.val * k + q.val < p.val * k + k := Nat.add_lt_add_left q.isLt _
              _ = (p.val + 1) * k := by rw [Nat.succ_mul]
              _ ≤ m * k := Nat.mul_le_mul_right k p.isLt⟩ *
          kronMat F m k A B j ⟨p.val * k + q.val, by
            calc p.val * k + q.val < p.val * k + k := Nat.add_lt_add_left q.isLt _
              _ = (p.val + 1) * k := by rw [Nat.succ_mul]
              _ ≤ m * k := Nat.mul_le_mul_right k p.isLt⟩ =
          (A p₁ p * A p₂ p) * (B q₁ q * B q₂ q) := by
        intro q
        unfold kronMat
        have hdiv : (p.val * k + q.val) / k = p.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right q.val p.val hk_pos, Nat.div_eq_of_lt q.isLt, Nat.zero_add]
        have hmod : (p.val * k + q.val) % k = q.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
        have hA1 : ∀ h₁ h₂, A ⟨i.val / k, h₁⟩ ⟨(p.val * k + q.val) / k, h₂⟩ = A p₁ p := fun _ _ => by
          congr 1; exact Fin.ext hdiv
        have hA2 : ∀ h₁ h₂, A ⟨j.val / k, h₁⟩ ⟨(p.val * k + q.val) / k, h₂⟩ = A p₂ p := fun _ _ => by
          congr 1; exact Fin.ext hdiv
        have hB1 : ∀ h₁ h₂, B ⟨i.val % k, h₁⟩ ⟨(p.val * k + q.val) % k, h₂⟩ = B q₁ q := fun _ _ => by
          congr 1; exact Fin.ext hmod
        have hB2 : ∀ h₁ h₂, B ⟨j.val % k, h₁⟩ ⟨(p.val * k + q.val) % k, h₂⟩ = B q₂ q := fun _ _ => by
          congr 1; exact Fin.ext hmod
        rw [hA1, hA2, hB1, hB2]
        calc (A p₁ p * B q₁ q) * (A p₂ p * B q₂ q)
            = A p₁ p * (B q₁ q * (A p₂ p * B q₂ q)) := fmul_assoc _ _ _
          _ = A p₁ p * ((B q₁ q * A p₂ p) * B q₂ q) := by rw [← fmul_assoc (B q₁ q)]
          _ = A p₁ p * ((A p₂ p * B q₁ q) * B q₂ q) := by rw [fmul_comm (B q₁ q) (A p₂ p)]
          _ = A p₁ p * (A p₂ p * (B q₁ q * B q₂ q)) := by rw [fmul_assoc (A p₂ p)]
          _ = (A p₁ p * A p₂ p) * (B q₁ q * B q₂ q) := (fmul_assoc _ _ _).symm
      rw [finSum_congr h_term, finSum_smul_left]
      rfl
    rw [finSum_congr (fun p => congrFun h_inner p)]
    rw [finSum_smul_right]
    change dot m (A p₁) (A p₂) * dot k (B q₁) (B q₂) = _
    rw [hA p₁ p₂, hB q₁ q₂]
    by_cases hij : i = j
    · subst hij
      have hp : p₁ = p₂ := rfl
      have hq : q₁ = q₂ := rfl
      simp only [ite_true, hp, hq]
      exact (natCastF_mul m (k' + 1)).symm
    · simp only [hij, ite_false]
      by_cases hp : p₁ = p₂
      · have hq : q₁ ≠ q₂ := by
          intro hq
          apply hij
          apply Fin.ext
          have hd : i.val / k = j.val / k := congrArg (Fin.val (n := m)) hp
          have hm : i.val % k = j.val % k := congrArg (Fin.val (n := k)) hq
          calc i.val = k * (i.val / k) + i.val % k := (Nat.div_add_mod i.val k).symm
            _ = k * (j.val / k) + j.val % k := by rw [hd, hm]
            _ = j.val := Nat.div_add_mod j.val k
        simp only [hp, hq, ite_true, ite_false, fmul_zero]
      · simp only [hp, ite_false, fzero_mul]

/-- Multi-parameter symmetric Householder family `H = s (I_n - (2 / (v · v)) v vᵀ)`. -/
def householderMat (F : Type) [CommField F] (n : Nat) (s : F) (v : Fin n → F) : Mat F n :=
  let c := (2 : F) * finv (dot n v v)
  fun i j => s * ((if i = j then 1 else 0) - c * (v i * v j))

theorem householder_isHType (n : Nat) (s : F) (v : Fin n → F)
    (hs : s * s = natCastF n) (hvv : dot n v v ≠ 0) :
    IsHTypeMatrix F n (householderMat F n s v) := by
  intro i j
  unfold householderMat
  let c := (2 : F) * finv (dot n v v)
  have hcvv : c * dot n v v = 2 := by
    change ((2 : F) * finv (dot n v v)) * dot n v v = 2
    rw [fmul_assoc, finv_mul_cancel hvv, fmul_one]
  have h_c_assoc : ∀ x : F, (2 : F) * (finv (dot n v v) * x) = c * x :=
    fun x => (fmul_assoc (2 : F) (finv (dot n v v)) x).symm
  have hrow : ∀ r : Fin n, (fun k : Fin n => s * ((if r = k then 1 else 0) - c * (v r * v k))) =
      (fun k : Fin n => s * ((if k = r then (1 : F) else 0) + (-(c * v r) * v k))) := by
    intro r
    funext k
    congr 1
    by_cases hrk : r = k
    · subst hrk; simp only [ite_true]
      rw [fsub_eq_add_neg, fneg_mul (c * v r) (v r), fmul_assoc c (v r) (v r)]
    · have hkr : k ≠ r := fun h => hrk h.symm
      simp only [hrk, hkr, ite_false]
      rw [fsub_eq_add_neg, fneg_mul (c * v r) (v k), fmul_assoc c (v r) (v k)]
  change dot n (fun k => s * ((if i = k then 1 else 0) - c * (v i * v k)))
               (fun k => s * ((if j = k then 1 else 0) - c * (v j * v k))) = _
  rw [hrow i, hrow j, dot_smul_left, dot_smul_right]
  have dot_add_right : ∀ u v₁ v₂ : Fin n → F,
      dot n u (fun k => v₁ k + v₂ k) = dot n u v₁ + dot n u v₂ := by
    intro u v₁ v₂
    rw [dot_comm, dot_add_left, dot_comm n u v₁, dot_comm n u v₂]
  rw [dot_add_left, dot_add_right, dot_add_right]
  rw [dot_ite_left, dot_ite_left, dot_ite_right]
  rw [dot_smul_left, dot_smul_right]
  have ht1 : (1 : F) * (if i = j then 1 else 0) = if i = j then 1 else 0 := fone_mul _
  have ht2 : (1 : F) * (-(c * v j) * v i) = -(c * (v i * v j)) := by
    rw [fone_mul, fneg_mul, fmul_assoc, fmul_comm (v j) (v i)]
  have ht3 : (-(c * v i) * v j) * 1 = -(c * (v i * v j)) := by
    rw [fmul_one, fneg_mul, fmul_assoc]
  have ht4 : -(c * v i) * (-(c * v j) * dot n v v) = (2 : F) * (c * (v i * v j)) := by
    rw [fneg_mul (c * v j) (dot n v v), fneg_mul_neg, fmul_assoc c (v j) (dot n v v), fmul_comm (v j) (dot n v v),
        ← fmul_assoc c (dot n v v) (v j), hcvv]
    calc (c * v i) * (2 * v j)
        = c * (v i * (2 * v j)) := fmul_assoc _ _ _
      _ = c * ((2 * v j) * v i) := by rw [fmul_comm (v i) (2 * v j)]
      _ = c * (2 * (v j * v i)) := by rw [fmul_assoc (2 : F) (v j) (v i)]
      _ = (c * 2) * (v j * v i) := (fmul_assoc c 2 (v j * v i)).symm
      _ = (2 * c) * (v i * v j) := by rw [fmul_comm c 2, fmul_comm (v j) (v i)]
      _ = 2 * (c * (v i * v j)) := fmul_assoc 2 c (v i * v j)
  rw [ht1, ht2, ht3, ht4]
  have hcancel : -(c * (v i * v j)) + (-(c * (v i * v j)) + (2 : F) * (c * (v i * v j))) = 0 := by
    rw [← fadd_assoc, ← fneg_add, ← ftwo_mul, fneg_add_cancel]
  rw [fadd_assoc (if i = j then 1 else 0) (-(c * (v i * v j))) (-(c * (v i * v j)) + (2 : F) * (c * (v i * v j))),
      hcancel, fadd_zero]
  rw [← fmul_assoc s s, hs]
  by_cases hij : i = j
  · simp only [hij, ite_true, fmul_one]
  · simp only [hij, ite_false, fmul_zero]

theorem householder_nowhere_zero (h2 : (2 : F) ≠ 0) (n : Nat) (s : F) (v : Fin n → F)
    (hs : s ≠ 0) (hv : ∀ i, v i ≠ 0) (hdiag : ∀ i, (2 : F) * (v i * v i) ≠ dot n v v)
    (hvv : dot n v v ≠ 0) :
    IsNowhereZero F n (householderMat F n s v) := by
  intro i j
  unfold householderMat
  apply fmul_ne_zero hs
  intro hzero
  have heq := feq_of_sub_eq_zero hzero
  by_cases hij : i = j
  · subst hij
    simp only [ite_true] at heq
    have hmul := congrArg (fun x => x * dot n v v) heq
    rw [fone_mul, fmul_assoc (2 : F) (finv (dot n v v)) (v i * v i),
        fmul_comm (finv (dot n v v)) (v i * v i),
        fmul_assoc (2 : F) ((v i * v i) * finv (dot n v v)) (dot n v v),
        fmul_assoc (v i * v i) (finv (dot n v v)) (dot n v v),
        finv_mul_cancel hvv, fmul_one] at hmul
    exact hdiag i hmul.symm
  · simp only [hij, ite_false] at heq
    have hprod_nz : (2 : F) * finv (dot n v v) * (v i * v j) ≠ 0 :=
      fmul_ne_zero (fmul_ne_zero h2 (finv_ne_zero hvv)) (fmul_ne_zero (hv i) (hv j))
    exact hprod_nz heq.symm

/-- Skew-conference asymmetric non-cyclic family `H = α I + β C` where `Cᵀ = -C` and `C Cᵀ = (n-1) I`. -/
def skewConferenceMat (F : Type) [CommField F] (n : Nat) (α β : F) (C : Mat F n) : Mat F n :=
  fun i j => if i = j then α else β * C i j

theorem skewConference_isHType (n : Nat) (α β : F) (C : Mat F n)
    (hC_diag : ∀ i, C i i = 0)
    (hC_skew : ∀ i j, C j i = - C i j)
    (hC_ortho : ∀ i j, dot n (C i) (C j) = if i = j then natCastF (n - 1) else 0)
    (hparam : α * α + natCastF (n - 1) * (β * β) = natCastF n) :
    IsHTypeMatrix F n (skewConferenceMat F n α β C) := by
  intro i j
  have hrow : ∀ r : Fin n, skewConferenceMat F n α β C r =
      (fun k => (if k = r then α else 0) + β * C r k) := by
    intro r
    funext k
    unfold skewConferenceMat
    by_cases hrk : r = k
    · subst hrk; simp only [ite_true, hC_diag r, fmul_zero, fadd_zero]
    · have hkr : k ≠ r := fun h => hrk h.symm
      simp only [hrk, hkr, ite_false, fzero_add]
  have dot_add_right : ∀ u v₁ v₂ : Fin n → F,
      dot n u (fun k => v₁ k + v₂ k) = dot n u v₁ + dot n u v₂ := by
    intro u v₁ v₂
    rw [dot_comm, dot_add_left, dot_comm n u v₁, dot_comm n u v₂]
  rw [hrow i, hrow j, dot_add_left, dot_add_right, dot_add_right]
  rw [dot_ite_left, dot_ite_left, dot_ite_right]
  rw [dot_smul_left, dot_smul_right, hC_ortho i j]
  have h1 : α * (if i = j then α else (0 : F)) = if i = j then α * α else 0 := by
    by_cases hij : i = j
    · simp only [hij, ite_true]
    · simp only [hij, ite_false, fmul_zero]
  have h2 : α * (β * C j i) + (β * C i j) * α = 0 := by
    rw [fmul_comm (β * C i j) α, ← fleft_distrib, hC_skew i j, fmul_neg, fneg_add_cancel, fmul_zero]
  have h3 : β * (β * (if i = j then natCastF (n - 1) else 0)) =
      if i = j then natCastF (n - 1) * (β * β) else 0 := by
    rw [← fmul_assoc]
    by_cases hij : i = j
    · simp only [hij, ite_true, fmul_comm]
    · simp only [hij, ite_false, fmul_zero]
  rw [h1, h3]
  have h4 : (if i = j then α * α else (0 : F)) + α * (β * C j i) +
      ((β * C i j) * α + (if i = j then natCastF (n - 1) * (β * β) else 0)) =
      ((if i = j then α * α else 0) + (if i = j then natCastF (n - 1) * (β * β) else 0)) +
      (α * (β * C j i) + (β * C i j) * α) := by
    rw [fadd_comm ((β * C i j) * α) (if i = j then natCastF (n - 1) * (β * β) else 0),
        fadd_swap_mid (if i = j then α * α else 0) (α * (β * C j i))
          (if i = j then natCastF (n - 1) * (β * β) else 0) ((β * C i j) * α)]
  rw [h4, h2, fadd_zero]
  by_cases hij : i = j
  · simp only [hij, ite_true, hparam]
  · simp only [hij, ite_false, fzero_add]

theorem skewConference_nowhere_zero (n : Nat) (α β : F) (C : Mat F n)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hC_off : ∀ i j, i ≠ j → C i j ≠ 0) :
    IsNowhereZero F n (skewConferenceMat F n α β C) := by
  intro i j
  unfold skewConferenceMat
  by_cases hij : i = j
  · simp only [hij, ite_true]; exact hα
  · simp only [hij, ite_false]; exact fmul_ne_zero hβ (hC_off i j hij)

end StructuralConstructions

end EvenAndGeneralConstructions

section UniversalEvenExistence

open CommFieldLemmas

/-- Finite field enumeration witness (pure Lean 4 core, no Mathlib `Fintype`). -/
structure FiniteFieldData (F : Type) [CommField F] where
  elems : List F
  nodup : elems.Nodup
  complete : ∀ x : F, x ∈ elems

section ListHelpers

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], hnd => hnd
  | a :: t, hnd => by
    have h1 : a ∉ t := (List.nodup_cons.mp hnd).1
    have h2 : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ite_false]
      exact nodup_filter p h2
    · simp only [ite_true]
      refine List.nodup_cons.mpr ⟨fun h => h1 (List.mem_filter.mp h).1, nodup_filter p h2⟩

theorem nodup_singleton {α : Type} (a : α) : ([a] : List α).Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

theorem list_nodup_subset_length {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha_in : a ∈ l₂ := hsub a (List.Mem.head t)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub_t : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hx2 : x ∈ l₂ := hsub x (List.Mem.tail a hx)
      have hne : x ≠ a := fun heq => ha_not_t (heq ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr hx2
    have hlen := list_nodup_subset_length t (l₂.erase a) hnd_t hsub_t
    have herase : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha_in
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_in
    rw [herase] at hlen
    simp only [List.length_cons]
    omega

theorem list_pigeonhole {α : Type} [DecidableEq α]
    (l₁ l₂ u : List α) (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hsub₁ : ∀ x, x ∈ l₁ → x ∈ u) (hsub₂ : ∀ x, x ∈ l₂ → x ∈ u)
    (hlen : u.length < l₁.length + l₂.length) :
    ∃ x, x ∈ l₁ ∧ x ∈ l₂ := by
  by_cases h : ∃ x, x ∈ l₁ ∧ x ∈ l₂
  · exact h
  · exfalso
    have hdisj : ∀ x, x ∈ l₁ → x ∉ l₂ := fun x hx1 hx2 => h ⟨x, hx1, hx2⟩
    have hnd_app : (l₁ ++ l₂).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd₁, hnd₂, fun x hx1 y hx2 heq => hdisj x hx1 (heq ▸ hx2)⟩
    have hsub_app : ∀ x, x ∈ l₁ ++ l₂ → x ∈ u := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl hx1 => exact hsub₁ x hx1
      | inr hx2 => exact hsub₂ x hx2
    have hle := list_nodup_subset_length (l₁ ++ l₂) u hnd_app hsub_app
    rw [List.length_append] at hle
    omega

def listDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ listDedup t then listDedup t else a :: listDedup t

theorem mem_listDedup {α : Type} [DecidableEq α] (l : List α) (x : α) :
    x ∈ listDedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [listDedup]
  | cons a t ih =>
    unfold listDedup
    by_cases ha : a ∈ listDedup t
    · simp only [ha, ite_true, List.mem_cons]
      constructor
      · intro hx; exact Or.inr (ih.mp hx)
      · intro hx
        cases hx with
        | inl heq => rw [heq]; exact ha
        | inr hxt => exact ih.mpr hxt
    · simp only [ha, ite_false, List.mem_cons]
      constructor
      · intro hx
        cases hx with
        | inl heq => exact Or.inl heq
        | inr hxt => exact Or.inr (ih.mp hxt)
      · intro hx
        cases hx with
        | inl heq => exact Or.inl heq
        | inr hxt => exact Or.inr (ih.mpr hxt)

theorem nodup_listDedup {α : Type} [DecidableEq α] (l : List α) : (listDedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    unfold listDedup
    by_cases ha : a ∈ listDedup t
    · simp only [ha, ite_true]; exact ih
    · simp only [ha, ite_false]; exact List.nodup_cons.mpr ⟨ha, ih⟩

/-- Fiber-counting bound: if `f` maps `L` into `A` and each fiber in `L` has size `≤ 2`,
    then `L.length ≤ 2 * A.length`. -/
theorem list_two_to_one_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) :
    ∀ (_ L : List α) (B : List β), L.Nodup → (∀ x, x ∈ L → f x ∈ B) →
      (∀ y, y ∈ B → (L.filter (fun x => f x == y)).length ≤ 2) →
      L.length ≤ 2 * B.length := by
  intro _ L B hnd hmap hfib
  induction B generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons a t =>
      exfalso
      have := hmap a (List.Mem.head t)
      simp at this
  | cons b bs ih =>
    let L_b := L.filter (fun x => f x == b)
    let L_rest := L.filter (fun x => !(f x == b))
    have hsplit : L.length = L_b.length + L_rest.length := by
      clear ih hmap hfib hnd
      induction L with
      | nil => simp [L_b, L_rest]
      | cons a t ihl =>
        dsimp only [L_b, L_rest] at ihl ⊢
        rw [List.filter_cons, List.filter_cons]
        by_cases hb : (f a == b) = true
        · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
          omega
        · have hbf : (f a == b) = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.not_false, ite_true, ite_false, List.length_cons, Bool.false_eq_true]
          omega
    have hnd_rest : L_rest.Nodup := nodup_filter _ hnd
    have hmap_rest : ∀ x, x ∈ L_rest → f x ∈ bs := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have hmem := hmap x hx'.1
      cases List.mem_cons.mp hmem with
      | inl heq =>
        exfalso
        have hbeq : (f x == b) = true := beq_iff_eq.mpr heq
        simp [hbeq] at hx'
      | inr hmem' => exact hmem'
    have hfib_rest : ∀ y, y ∈ bs → (L_rest.filter (fun x => f x == y)).length ≤ 2 := by
      intro y hy
      have hle : (L_rest.filter (fun x => f x == y)).length ≤ (L.filter (fun x => f x == y)).length := by
        clear ih hmap hfib hnd hsplit hnd_rest hmap_rest
        induction L with
        | nil => simp [L_rest]
        | cons a t ihl =>
          dsimp only [L_rest] at ihl ⊢
          rw [List.filter_cons]
          by_cases hnb : (!(f a == b)) = true
          · simp only [hnb, ite_true, List.filter_cons]
            by_cases hyb : (f a == y) = true
            · simp only [hyb, ite_true, List.length_cons]; omega
            · have hybf : (f a == y) = false := Bool.eq_false_iff.mpr hyb
              simp only [hybf, Bool.false_eq_true, ite_false]; exact ihl
          · have hnb_f : (!(f a == b)) = false := Bool.eq_false_iff.mpr hnb
            simp only [hnb_f, Bool.false_eq_true, ite_false, List.filter_cons]
            by_cases hyb : (f a == y) = true
            · simp only [hyb, ite_true, List.length_cons]; omega
            · have hybf : (f a == y) = false := Bool.eq_false_iff.mpr hyb
              simp only [hybf, Bool.false_eq_true, ite_false]; exact ihl
      exact Nat.le_trans hle (hfib y (List.Mem.tail b hy))
    have ih_res := ih L_rest hnd_rest hmap_rest hfib_rest
    have hLb_le : L_b.length ≤ 2 := hfib b (List.Mem.head bs)
    rw [hsplit, List.length_cons]
    omega

end ListHelpers

section FieldPigeonhole

variable {F : Type} [CommField F]

theorem fsub_mul_add_eq (a b : F) : (a - b) * (a + b) = a * a - b * b := by
  change (a + (-b)) * (a + b) = a * a + (-(b * b))
  calc (a + (-b)) * (a + b)
      = a * (a + b) + (-b) * (a + b) := fright_distrib _ _ _
    _ = (a * a + a * b) + ((-b) * a + (-b) * b) := by rw [fleft_distrib, fleft_distrib]
    _ = (a * a + a * b) + (-(a * b) + -(b * b)) := by rw [fneg_mul, fmul_comm b a, fneg_mul]
    _ = a * a + ((a * b + -(a * b)) + -(b * b)) := by
        rw [fadd_assoc (a * a) (a * b) (-(a * b) + -(b * b)), fadd_assoc (a * b) (-(a * b)) (-(b * b))]
    _ = a * a + (-(b * b)) := by rw [fadd_neg_cancel, fzero_add]

theorem eq_or_eq_neg_of_sq_eq {a b : F} (h : a * a = b * b) : a = b ∨ a = -b := by
  have hsub : (a - b) * (a + b) = 0 := by
    rw [fsub_mul_add_eq, h, fsub_self]
  cases fmul_eq_zero_iff.mp hsub with
  | inl h1 => exact Or.inl (feq_of_sub_eq_zero h1)
  | inr h2 =>
    right
    have := fneg_eq_of_add_eq_zero h2
    rw [← this, fneg_neg]

/-- At most 2 elements in any `Nodup` list can have the same square `y`. -/
theorem nodup_sq_le_two (y : F) :
    ∀ L : List F, L.Nodup → (∀ x, x ∈ L → x * x = y) → L.length ≤ 2
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | [_, _], _, _ => by simp
  | a :: b :: c :: _, hnd3, hall3 => by
    exfalso
    have ha : a * a = y := hall3 a (List.Mem.head _)
    have hb : b * b = y := hall3 b (List.Mem.tail _ (List.Mem.head _))
    have hc : c * c = y := hall3 c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hnd_ab : a ≠ b := fun heq => (List.nodup_cons.mp hnd3).1 (heq ▸ List.Mem.head _)
    have hnd_ac : a ≠ c := fun heq => (List.nodup_cons.mp hnd3).1 (heq ▸ List.Mem.tail _ (List.Mem.head _))
    have hnd_bc : b ≠ c := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).1 (heq ▸ List.Mem.head _)
    cases eq_or_eq_neg_of_sq_eq (hb.trans ha.symm) with
    | inl heq => exact hnd_ab heq.symm
    | inr hneg_b =>
      cases eq_or_eq_neg_of_sq_eq (hc.trans ha.symm) with
      | inl heq => exact hnd_ac heq.symm
      | inr hneg_c => exact hnd_bc (hneg_b.trans hneg_c.symm)

theorem filter_sq_le_two (y : F) :
    ∀ L : List F, L.Nodup → (L.filter (fun x => x * x == y)).length ≤ 2 := by
  intro L hnd
  exact nodup_sq_le_two y (L.filter (fun x => x * x == y)) (nodup_filter _ hnd)
    (fun x hx => beq_iff_eq.mp (List.mem_filter.mp hx).2)

/-- At most 2 elements in any `Nodup` list satisfy `n - z*z = y`. -/
theorem filter_sub_sq_le_two (n y : F) :
    ∀ L : List F, L.Nodup → (L.filter (fun z => n - z * z == y)).length ≤ 2 := by
  intro L hnd
  have heq : (L.filter (fun z => n - z * z == y)) = L.filter (fun z => z * z == n - y) := by
    clear hnd
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [List.filter_cons, List.filter_cons]
      have hiff : (n - a * a = y) ↔ (a * a = n - y) := by
        constructor
        · intro h
          rw [← h, fsub_eq_add_neg, fsub_eq_add_neg, fneg_add, fneg_neg, ← fadd_assoc, fadd_neg_cancel, fzero_add]
        · intro h
          rw [h, fsub_eq_add_neg, fsub_eq_add_neg, fneg_add, fneg_neg, ← fadd_assoc, fadd_neg_cancel, fzero_add]
      by_cases h1 : (n - a * a == y) = true
      · have h2 : (a * a == n - y) = true := beq_iff_eq.mpr (hiff.mp (beq_iff_eq.mp h1))
        simp only [h1, h2, ite_true, ih]
      · have h1f : (n - a * a == y) = false := Bool.eq_false_iff.mpr h1
        have h2f : (a * a == n - y) = false := Bool.eq_false_iff.mpr (fun h =>
          h1 (beq_iff_eq.mpr (hiff.mpr (beq_iff_eq.mp h))))
        simp only [h1f, h2f, Bool.false_eq_true, ite_false, ih]
  rw [heq]
  exact filter_sq_le_two (n - y) L hnd

theorem length_filter_ne {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, l.Nodup → a ∈ l → (l.filter (fun x => !(x == a))).length + 1 = l.length
  | [], _, ha => by simp at ha
  | b :: t, hnd, ha => by
    rw [List.filter_cons]
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hb_not : b ∉ t := (List.nodup_cons.mp hnd).1
    by_cases hab : b = a
    · subst hab
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, List.length_cons]
      have heq : t.filter (fun x => !(x == b)) = t := by
        clear hnd hnd_t ha
        induction t with
        | nil => rfl
        | cons c s ihs =>
          rw [List.filter_cons]
          have hcb : c ≠ b := fun h => hb_not (h ▸ List.Mem.head s)
          have hnot_s : b ∉ s := fun h => hb_not (List.Mem.tail c h)
          have hbf : (c == b) = false := beq_false_of_ne hcb
          simp only [hbf, Bool.not_false, ite_true, ihs hnot_s]
      rw [heq]
    · have ha_t : a ∈ t := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hab
        | inr h => exact h
      have hbf : (b == a) = false := beq_false_of_ne hab
      simp only [hbf, Bool.not_false, ite_true, List.length_cons]
      have ih := length_filter_ne a t hnd_t ha_t
      omega

/-- When `n` is a non-square and `n ≠ 0` in a finite field, `x^2 + z^2 = n` has a nonzero solution `x, z ≠ 0`. -/
theorem exists_nonzero_sum_sq_nonsquare (ffd : FiniteFieldData F) (n : F) (hn : n ≠ 0)
    (hnsq : ¬ IsSquare F n) :
    ∃ x z : F, x ≠ 0 ∧ z ≠ 0 ∧ x * x + z * z = n := by
  let L := ffd.elems.filter (fun x => !(x == 0))
  have hndL : L.Nodup := nodup_filter _ ffd.nodup
  have hlenL : L.length + 1 = ffd.elems.length :=
    length_filter_ne (0 : F) ffd.elems ffd.nodup (ffd.complete 0)
  let A := listDedup (L.map (fun x => x * x))
  let B := listDedup (L.map (fun z => n - z * z))
  let U := L.filter (fun y => !(y == n))
  have hndA : A.Nodup := nodup_listDedup _
  have hndB : B.Nodup := nodup_listDedup _
  have hn_in_L : n ∈ L := by
    apply List.mem_filter.mpr
    exact ⟨ffd.complete n, by simp [beq_false_of_ne hn]⟩
  have hlenU : U.length + 1 = L.length := length_filter_ne n L hndL hn_in_L
  have hsubA : ∀ y, y ∈ A → y ∈ U := by
    intro y hy
    have hy1 := (mem_listDedup _ y).mp hy
    rcases List.mem_map.mp hy1 with ⟨x, hxL, hxy⟩
    have hx_nz : x ≠ 0 := by
      have := (List.mem_filter.mp hxL).2
      simpa using this
    have hy_nz : y ≠ 0 := by rw [← hxy]; exact fmul_ne_zero hx_nz hx_nz
    have hy_nen : y ≠ n := fun heq => hnsq ⟨x, hxy.trans heq⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨ffd.complete y, ?_⟩, ?_⟩
    · simp [beq_false_of_ne hy_nz]
    · simp [beq_false_of_ne hy_nen]
  have hsubB : ∀ y, y ∈ B → y ∈ U := by
    intro y hy
    have hy1 := (mem_listDedup _ y).mp hy
    rcases List.mem_map.mp hy1 with ⟨z, hzL, hzy⟩
    have hz_nz : z ≠ 0 := by
      have := (List.mem_filter.mp hzL).2
      simpa using this
    have hy_nz : y ≠ 0 := by
      intro hy0
      rw [hy0] at hzy
      have hzz := feq_of_sub_eq_zero hzy
      exact hnsq ⟨z, hzz.symm⟩
    have hy_nen : y ≠ n := by
      intro hyn
      rw [hyn] at hzy
      have hzz : z * z = 0 := by
        have h1 := congrArg (fun t => t - n) hzy
        change (n + (-(z * z))) + (-n) = n + (-n) at h1
        rw [fadd_comm n (-(z * z)), fadd_assoc, fadd_neg_cancel, fadd_zero] at h1
        have := congrArg Neg.neg h1
        rwa [fneg_neg, fneg_zero] at this
      cases fmul_eq_zero_iff.mp hzz with
      | inl h => exact hz_nz h
      | inr h => exact hz_nz h
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨ffd.complete y, ?_⟩, ?_⟩
    · simp [beq_false_of_ne hy_nz]
    · simp [beq_false_of_ne hy_nen]
  have hL_le_A : L.length ≤ 2 * A.length := by
    apply list_two_to_one_bound (fun x => x * x) L L A hndL
    · intro x hxL; exact (mem_listDedup _ _).mpr (List.mem_map.mpr ⟨x, hxL, rfl⟩)
    · intro y _; exact filter_sq_le_two y L hndL
  have hL_le_B : L.length ≤ 2 * B.length := by
    apply list_two_to_one_bound (fun z => n - z * z) L L B hndL
    · intro z hzL; exact (mem_listDedup _ _).mpr (List.mem_map.mpr ⟨z, hzL, rfl⟩)
    · intro y _; exact filter_sub_sq_le_two n y L hndL
  have hlen_pig : U.length < A.length + B.length := by omega
  rcases list_pigeonhole A B U hndA hndB hsubA hsubB hlen_pig with ⟨y, hyA, hyB⟩
  rcases List.mem_map.mp ((mem_listDedup _ y).mp hyA) with ⟨x, hxL, hxy⟩
  rcases List.mem_map.mp ((mem_listDedup _ y).mp hyB) with ⟨z, hzL, hzy⟩
  have hx_nz : x ≠ 0 := by have := (List.mem_filter.mp hxL).2; simpa using this
  have hz_nz : z ≠ 0 := by have := (List.mem_filter.mp hzL).2; simpa using this
  refine ⟨x, z, hx_nz, hz_nz, ?_⟩
  have h_eq : x * x = n - z * z := hxy.trans hzy.symm
  rw [h_eq]
  change (n + (-(z * z))) + z * z = n
  rw [fadd_assoc, fneg_add_cancel, fadd_zero]

/-- When `|F| ≥ 7` and `2 ≠ 0`, any nonzero `n` is a sum of two nonzero squares `x^2 + z^2 = n`. -/
theorem exists_nonzero_sum_sq_ge7 (ffd : FiniteFieldData F) (h2 : (2 : F) ≠ 0)
    (hlen : ffd.elems.length ≥ 7) (n : F) (hn : n ≠ 0) :
    ∃ x z : F, x ≠ 0 ∧ z ≠ 0 ∧ x * x + z * z = n := by
  by_cases hsq : IsSquare F n
  · rcases hsq with ⟨r, hr⟩
    have hr_nz : r ≠ 0 := by
      intro hr0; rw [hr0, fzero_mul] at hr; exact hn hr.symm
    -- Pick t ∈ ffd.elems avoiding {0, 1, -1} and roots of t^2 + 1 = 0 (at most 2)!
    let roots := ffd.elems.filter (fun t => t * t == (-1 : F))
    have hroots_le : roots.length ≤ 2 := filter_sq_le_two (-1 : F) ffd.elems ffd.nodup
    let bad := [0, 1, (-1 : F)] ++ roots
    have hbad_le : bad.length ≤ 5 := by
      rw [List.length_append]
      simp only [List.length_cons, List.length_nil]
      omega
    have hex_t : ∃ t : F, t ∈ ffd.elems ∧ t ∉ bad := by
      by_cases h : ∃ t, t ∈ ffd.elems ∧ t ∉ bad
      · exact h
      · exfalso
        have hsub : ∀ t, t ∈ ffd.elems → t ∈ bad := by
          intro t ht
          by_cases htb : t ∈ bad
          · exact htb
          · exact absurd ⟨t, ht, htb⟩ h
        have hle := list_nodup_subset_length ffd.elems bad ffd.nodup hsub
        omega
    rcases hex_t with ⟨t, _, ht_not_bad⟩
    have ht0 : t ≠ 0 := fun h0 => ht_not_bad (by simp [bad, h0])
    have ht1 : t ≠ 1 := fun h1 => ht_not_bad (by simp [bad, h1])
    have htm1 : t ≠ -1 := fun hm1 => ht_not_bad (by simp [bad, hm1])
    have ht2_ne : t * t ≠ -1 := by
      intro ht2
      apply ht_not_bad
      apply List.mem_append.mpr
      right
      exact List.mem_filter.mpr ⟨ffd.complete t, beq_iff_eq.mpr ht2⟩
    have hden_nz : (1 : F) + t * t ≠ 0 := by
      intro h0
      apply ht2_ne
      exact (fneg_eq_of_add_eq_zero h0).symm
    have hnum_nz : (1 : F) - t * t ≠ 0 := by
      intro h0
      have h1t : (1 : F) = t * t := feq_of_sub_eq_zero h0
      have h11 : t * t = 1 * 1 := by rw [fmul_one, h1t]
      cases eq_or_eq_neg_of_sq_eq h11 with
      | inl h => exact ht1 h
      | inr h => exact htm1 h
    let x := r * ((1 - t * t) * finv (1 + t * t))
    let z := r * (((2 : F) * t) * finv (1 + t * t))
    refine ⟨x, z, ?_, ?_, ?_⟩
    · exact fmul_ne_zero hr_nz (fmul_ne_zero hnum_nz (finv_ne_zero hden_nz))
    · exact fmul_ne_zero hr_nz (fmul_ne_zero (fmul_ne_zero h2 ht0) (finv_ne_zero hden_nz))
    · -- x^2 + z^2 = r^2 * ((1 - t^2)^2 + (2t)^2) / (1 + t^2)^2 = r^2 = n!
      have hsq_num : (1 - t * t) * (1 - t * t) + ((2 : F) * t) * ((2 : F) * t) =
          (1 + t * t) * (1 + t * t) := by
        -- (1 - s)^2 + 4 s = 1 - 2s + s^2 + 4s = 1 + 2s + s^2 = (1 + s)^2!
        let s := t * t
        have h4t : ((2 : F) * t) * ((2 : F) * t) = ((2 : F) * (2 : F)) * s := by
          calc ((2 : F) * t) * ((2 : F) * t)
              = (2 : F) * (t * ((2 : F) * t)) := fmul_assoc _ _ _
            _ = (2 : F) * ((t * (2 : F)) * t) := by rw [← fmul_assoc t 2 t]
            _ = (2 : F) * (((2 : F) * t) * t) := by rw [fmul_comm t 2]
            _ = (2 : F) * ((2 : F) * (t * t)) := by rw [fmul_assoc 2 t t]
            _ = ((2 : F) * (2 : F)) * (t * t) := (fmul_assoc _ _ _).symm
        have h1ms : (1 - s) * (1 - s) = 1 + (-((2 : F) * s)) + s * s := by
          change (1 + (-s)) * (1 + (-s)) = _
          rw [fright_distrib, fleft_distrib, fleft_distrib, fone_mul, fone_mul, fmul_one, fneg_mul_neg,
              fadd_assoc 1 (-s) (-s + s * s), ← fadd_assoc (-s) (-s) (s * s),
              ← fneg_add s s, ← ftwo_mul s, ← fadd_assoc 1 (-((2 : F) * s)) (s * s)]
        have h1ps : (1 + s) * (1 + s) = 1 + (2 : F) * s + s * s := by
          rw [fright_distrib, fleft_distrib, fleft_distrib, fone_mul, fone_mul, fmul_one,
              fadd_assoc 1 s (s + s * s), ← fadd_assoc s s (s * s), ← ftwo_mul s,
              ← fadd_assoc 1 ((2 : F) * s) (s * s)]
        have h4s : ((2 : F) * (2 : F)) * s = (2 : F) * s + (2 : F) * s := by
          rw [ftwo_mul (2 : F), fright_distrib]
        change (1 - s) * (1 - s) + ((2 : F) * t) * ((2 : F) * t) = (1 + s) * (1 + s)
        rw [h1ms, h4t, h4s, h1ps]
        rw [fadd_assoc 1 (-((2 : F) * s)) (s * s),
            fadd_assoc 1 ((-((2 : F) * s)) + s * s) ((2 : F) * s + (2 : F) * s),
            fadd_comm (-((2 : F) * s)) (s * s),
            fadd_assoc (s * s) (-((2 : F) * s)) ((2 : F) * s + (2 : F) * s),
            ← fadd_assoc (-((2 : F) * s)) ((2 : F) * s) ((2 : F) * s),
            fneg_add_cancel, fzero_add,
            fadd_comm (s * s) ((2 : F) * s), ← fadd_assoc 1 ((2 : F) * s) (s * s)]
      have hden_inv : (1 + t * t) * finv (1 + t * t) = 1 := fmul_inv_cancel hden_nz
      have h_frac : ((1 - t * t) * finv (1 + t * t)) * ((1 - t * t) * finv (1 + t * t)) +
          (((2 : F) * t) * finv (1 + t * t)) * (((2 : F) * t) * finv (1 + t * t)) = 1 := by
        have h_sq_inv : ∀ a : F, (a * finv (1 + t * t)) * (a * finv (1 + t * t)) =
            (a * a) * (finv (1 + t * t) * finv (1 + t * t)) := by
          intro a
          calc (a * finv (1 + t * t)) * (a * finv (1 + t * t))
              = a * (finv (1 + t * t) * (a * finv (1 + t * t))) := fmul_assoc _ _ _
            _ = a * ((finv (1 + t * t) * a) * finv (1 + t * t)) := by rw [← fmul_assoc (finv _)]
            _ = a * ((a * finv (1 + t * t)) * finv (1 + t * t)) := by rw [fmul_comm (finv _) a]
            _ = a * (a * (finv (1 + t * t) * finv (1 + t * t))) := by rw [fmul_assoc a]
            _ = (a * a) * (finv (1 + t * t) * finv (1 + t * t)) := (fmul_assoc _ _ _).symm
        rw [h_sq_inv (1 - t * t), h_sq_inv ((2 : F) * t), ← fright_distrib, hsq_num]
        calc ((1 + t * t) * (1 + t * t)) * (finv (1 + t * t) * finv (1 + t * t))
            = (1 + t * t) * ((1 + t * t) * (finv (1 + t * t) * finv (1 + t * t))) := fmul_assoc _ _ _
          _ = (1 + t * t) * (((1 + t * t) * finv (1 + t * t)) * finv (1 + t * t)) := by
              rw [← fmul_assoc (1 + t * t) (finv (1 + t * t)) (finv (1 + t * t))]
          _ = (1 + t * t) * (1 * finv (1 + t * t)) := by rw [hden_inv]
          _ = (1 + t * t) * finv (1 + t * t) := by rw [fone_mul]
          _ = 1 := hden_inv
      have h_rx : ∀ a : F, (r * a) * (r * a) = (r * r) * (a * a) := by
        intro a
        calc (r * a) * (r * a) = r * (a * (r * a)) := fmul_assoc _ _ _
          _ = r * ((a * r) * a) := by rw [← fmul_assoc a r a]
          _ = r * ((r * a) * a) := by rw [fmul_comm a r]
          _ = r * (r * (a * a)) := by rw [fmul_assoc r a a]
          _ = (r * r) * (a * a) := (fmul_assoc _ _ _).symm
      change (r * ((1 - t * t) * finv (1 + t * t))) * (r * ((1 - t * t) * finv (1 + t * t))) +
             (r * (((2 : F) * t) * finv (1 + t * t))) * (r * (((2 : F) * t) * finv (1 + t * t))) = n
      rw [h_rx, h_rx, ← fleft_distrib, h_frac, fmul_one, hr]
  · exact exists_nonzero_sum_sq_nonsquare ffd n hn hsq

/-- In any finite field with `2 ≠ 0`, `|F|` is odd (`x ↔ -x` pairs nonzero elements). -/
theorem card_odd_of_two_ne_zero (ffd : FiniteFieldData F) (h2 : (2 : F) ≠ 0) :
    ffd.elems.length % 2 = 1 := by
  let L := ffd.elems.filter (fun x => !(x == 0))
  have hndL : L.Nodup := nodup_filter _ ffd.nodup
  have hlenL : L.length + 1 = ffd.elems.length :=
    length_filter_ne (0 : F) ffd.elems ffd.nodup (ffd.complete 0)
  have hL_even : ∀ S : List F, S.Nodup → (∀ x, x ∈ S → x ≠ 0 ∧ -x ∈ S) → S.length % 2 = 0 := by
    intro S
    -- Strong induction on S.length
    have : ∀ k : Nat, ∀ S : List F, S.length ≤ k → S.Nodup → (∀ x, x ∈ S → x ≠ 0 ∧ -x ∈ S) → S.length % 2 = 0 := by
      intro k
      induction k with
      | zero =>
        intro S hle _ _
        have : S.length = 0 := by omega
        rw [this]
      | succ k ih =>
        intro S hle hnd hpair
        cases S with
        | nil => simp
        | cons a t =>
          have ha_info := hpair a (List.Mem.head t)
          have ha_nz : a ≠ 0 := ha_info.1
          have hna_ne : -a ≠ a := fun heq => ha_nz ((fneg_eq_self_iff h2).mp heq)
          have hna_in_t : -a ∈ t := by
            cases List.mem_cons.mp ha_info.2 with
            | inl h => exact absurd h hna_ne
            | inr h => exact h
          let t' := t.filter (fun x => !(x == -a))
          have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
          have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
          have hnd_t' : t'.Nodup := nodup_filter _ hnd_t
          have hlen_t' : t'.length + 1 = t.length := length_filter_ne (-a) t hnd_t hna_in_t
          have hlen_le : t'.length ≤ k := by simp only [List.length_cons] at hle; omega
          have hpair_t' : ∀ x, x ∈ t' → x ≠ 0 ∧ -x ∈ t' := by
            intro x hx
            have hx_t : x ∈ t := (List.mem_filter.mp hx).1
            have hx_ne_na : x ≠ -a := by
              have := (List.mem_filter.mp hx).2
              simpa using this
            have hx_info := hpair x (List.Mem.tail a hx_t)
            refine ⟨hx_info.1, List.mem_filter.mpr ⟨?_, ?_⟩⟩
            · cases List.mem_cons.mp hx_info.2 with
              | inl heq =>
                exfalso
                have := congrArg Neg.neg heq
                rw [fneg_neg] at this
                exact hx_ne_na this
              | inr h => exact h
            · have hnx_ne_na : -x ≠ -a := by
                intro heq
                have hxa : x = a := by
                  have := congrArg Neg.neg heq
                  rwa [fneg_neg, fneg_neg] at this
                exact ha_not_t (hxa ▸ hx_t)
              simp [beq_false_of_ne hnx_ne_na]
          have iht := ih t' hlen_le hnd_t' hpair_t'
          simp only [List.length_cons]
          omega
    exact fun hnd hpair => this S.length S (Nat.le_refl _) hnd hpair
  have hL_pair : ∀ x, x ∈ L → x ≠ 0 ∧ -x ∈ L := by
    intro x hx
    have hx_nz : x ≠ 0 := by have := (List.mem_filter.mp hx).2; simpa using this
    refine ⟨hx_nz, List.mem_filter.mpr ⟨ffd.complete (-x), ?_⟩⟩
    simp [beq_false_of_ne (fneg_ne_zero hx_nz)]
  have hLe := hL_even L hndL hL_pair
  omega

/-- **Complete Universal Even-Order Nowhere-Zero Theorem over ANY Finite Field of Odd Characteristic**:
    For ANY finite field `F` with `2 ≠ 0` and ANY even `n = m + m ≥ 2` with `(m : F) ≠ 0`,
    there exists a **nowhere-zero** H-type matrix of order `m + m` over `F`. -/
theorem even_nowhere_zero_htype_over_finite_field (ffd : FiniteFieldData F) (h2 : (2 : F) ≠ 0)
    (m : Nat) (hm : m ≥ 1) (hm_nz : natCastF (F := F) m ≠ 0) :
    ∃ H : Mat F (m + m), IsHTypeMatrix F (m + m) H ∧ IsNowhereZero F (m + m) H := by
  by_cases hm1 : m = 1
  · subst hm1
    exact ⟨mat2 F, order_two_htype⟩
  · by_cases hm2_cast : natCastF (F := F) m = 2
    · -- Universal `m = 2` (in `F`) solution: `(x,z)=(2,0), (u,v)=(0,2)` -> `y = -1, w = 1, x+y = 1, z+w = 1`!
      have h2m_cast : natCastF (F := F) (m + m) = (2 : F) * 2 := by
        rw [natCastF_add, hm2_cast, ftwo_mul]
      have hxz : (2 : F) * 2 + 0 * 0 = natCastF (m + m) := by
        rw [fzero_mul, fadd_zero, h2m_cast]
      have huv : (0 : F) * 0 + 2 * 2 = natCastF (m + m) := by
        rw [fzero_mul, fzero_add, h2m_cast]
      have hm_inv : (2 : F) * finv (2 : F) = 1 := fmul_inv_cancel h2
      have hy_val : ((0 : F) - 2) * finv (natCastF m) = -1 := by
        rw [hm2_cast]
        change (0 + (-(2 : F))) * finv 2 = -1
        rw [fzero_add, fneg_mul, hm_inv]
      have hw_val : ((2 : F) - 0) * finv (natCastF m) = 1 := by
        rw [hm2_cast]
        change (2 + (-(0 : F))) * finv 2 = 1
        rw [fneg_zero, fadd_zero, hm_inv]
      refine ⟨blockCircEvenMat F m 2 0 (((0 : F) - 2) * finv (natCastF m)) (((2 : F) - 0) * finv (natCastF m)),
              blockCircEven_isHType m hm_nz 2 0 0 2 hxz huv, ?_⟩
      apply blockCircEven_nowhere_zero
      · rw [hy_val]; exact fneg_ne_zero fone_ne_zero
      · rw [hw_val]; exact fone_ne_zero
      · rw [hy_val, ftwo_eq, fadd_assoc, fadd_neg_cancel, fadd_zero]; exact fone_ne_zero
      · rw [hw_val, fzero_add]; exact fone_ne_zero
    · -- Helper: given x, z, u, v with x^2+z^2 = 2m, u^2+v^2 = 2m, and 4 non-degeneracy checks, conclude!
      have from_xzuv : ∀ x z u v : F,
          x * x + z * z = natCastF (m + m) → u * u + v * v = natCastF (m + m) →
          u - x ≠ 0 → v - z ≠ 0 →
          (natCastF m - 1) * x + u ≠ 0 → (natCastF m - 1) * z + v ≠ 0 →
          ∃ H : Mat F (m + m), IsHTypeMatrix F (m + m) H ∧ IsNowhereZero F (m + m) H := by
        intro x z u v hxz huv hux hvz hdx hdz
        refine ⟨blockCircEvenMat F m x z ((u - x) * finv (natCastF m)) ((v - z) * finv (natCastF m)),
                blockCircEven_isHType m hm_nz x z u v hxz huv, ?_⟩
        apply blockCircEven_nowhere_zero
        · exact fmul_ne_zero hux (finv_ne_zero hm_nz)
        · exact fmul_ne_zero hvz (finv_ne_zero hm_nz)
        · intro h0
          apply hdx
          have hm0 := congrArg (fun t => natCastF (F := F) m * t) h0
          rw [fmul_zero, fleft_distrib, fmul_comm (u - x) (finv (natCastF m)),
              ← fmul_assoc (natCastF m) (finv (natCastF m)) (u - x), fmul_inv_cancel hm_nz, fone_mul] at hm0
          have hm1_eq : (natCastF (F := F) m - 1) * x + u = natCastF m * x + (u - x) := by
            change (natCastF m + (-1)) * x + u = natCastF m * x + (u + (-x))
            rw [fright_distrib, fneg_mul, fone_mul, fadd_assoc (natCastF m * x) (-x) u, fadd_comm (-x) u]
          rw [hm1_eq]; exact hm0
        · intro h0
          apply hdz
          have hm0 := congrArg (fun t => natCastF (F := F) m * t) h0
          rw [fmul_zero, fleft_distrib, fmul_comm (v - z) (finv (natCastF m)),
              ← fmul_assoc (natCastF m) (finv (natCastF m)) (v - z), fmul_inv_cancel hm_nz, fone_mul] at hm0
          have hm1_eq : (natCastF (F := F) m - 1) * z + v = natCastF m * z + (v - z) := by
            change (natCastF m + (-1)) * z + v = natCastF m * z + (v + (-z))
            rw [fright_distrib, fneg_mul, fone_mul, fadd_assoc (natCastF m * z) (-z) v, fadd_comm (-z) v]
          rw [hm1_eq]; exact hm0
      by_cases hge7 : ffd.elems.length ≥ 7
      · have h2m_nz : natCastF (F := F) (m + m) ≠ 0 := by
          rw [natCastF_add, ← ftwo_mul]
          exact fmul_ne_zero h2 hm_nz
        rcases exists_nonzero_sum_sq_ge7 ffd h2 hge7 (natCastF (m + m)) h2m_nz with ⟨x, z, hx, hz, hxz⟩
        have huv : (-x) * (-x) + (-z) * (-z) = natCastF (m + m) := by
          rw [fneg_mul_neg, fneg_mul_neg]; exact hxz
        apply from_xzuv x z (-x) (-z) hxz huv
        · intro h0
          have : -(x + x) = 0 := by
            change (-x) + (-x) = 0 at h0
            rwa [← fneg_add] at h0
          have hx2 : x + x = 0 := by have := congrArg Neg.neg this; rwa [fneg_neg, fneg_zero] at this
          exact hx (feq_zero_of_add_self_eq_zero h2 hx2)
        · intro h0
          have : -(z + z) = 0 := by
            change (-z) + (-z) = 0 at h0
            rwa [← fneg_add] at h0
          have hz2 : z + z = 0 := by have := congrArg Neg.neg this; rwa [fneg_neg, fneg_zero] at this
          exact hz (feq_zero_of_add_self_eq_zero h2 hz2)
        · intro h0
          have hm2x : (natCastF (F := F) m - 2) * x = 0 := by
            have h_eq : (natCastF (F := F) m - 1) * x + (-x) = (natCastF m - 2) * x := by
              have hnx : (-x) = (-1 : F) * x := by rw [fneg_mul, fone_mul]
              rw [fsub_eq_add_neg, fsub_eq_add_neg, ftwo_eq, hnx]
              change (natCastF m + (-1)) * x + (-1) * x = (natCastF m + (-(1 + 1))) * x
              rw [← fright_distrib, fadd_assoc (natCastF m) (-1) (-1), ← fneg_add 1 1]
            rw [← h_eq]; exact h0
          cases fmul_eq_zero_iff.mp hm2x with
          | inl h => exact hm2_cast (feq_of_sub_eq_zero h)
          | inr h => exact hx h
        · intro h0
          have hm2z : (natCastF (F := F) m - 2) * z = 0 := by
            have h_eq : (natCastF (F := F) m - 1) * z + (-z) = (natCastF m - 2) * z := by
              have hnz : (-z) = (-1 : F) * z := by rw [fneg_mul, fone_mul]
              rw [fsub_eq_add_neg, fsub_eq_add_neg, ftwo_eq, hnz]
              change (natCastF m + (-1)) * z + (-1) * z = (natCastF m + (-(1 + 1))) * z
              rw [← fright_distrib, fadd_assoc (natCastF m) (-1) (-1), ← fneg_add 1 1]
            rw [← h_eq]; exact h0
          cases fmul_eq_zero_iff.mp hm2z with
          | inl h => exact hm2_cast (feq_of_sub_eq_zero h)
          | inr h => exact hz h
      · -- Small finite fields with `2 ≠ 0` and `|F| < 7`: `|F| = 3` or `|F| = 5`!
        have hodd := card_odd_of_two_ne_zero ffd h2
        have h1m1 : (1 : F) ≠ -1 := fun he => fone_ne_zero ((fneg_eq_self_iff h2).mp he.symm)
        have h3_nd : ([0, 1, (-1 : F)] : List F).Nodup := by
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton _⟩⟩
          · simp [fzero_ne_one, (fneg_ne_zero fone_ne_zero).symm]
          · simp [h1m1]
        have hge3 : ffd.elems.length ≥ 3 := by
          have := list_nodup_subset_length [0, 1, (-1 : F)] ffd.elems h3_nd (fun x _ => ffd.complete x)
          simp at this
          exact this
        have h35 : ffd.elems.length = 3 ∨ ffd.elems.length = 5 := by omega
        rcases h35 with hcard3 | hcard5
        · -- |F| = 3: every element is in [0, 1, -1], and 2 = -1
          have h_all3 : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := by
            intro x
            by_cases hx : x ∈ ([0, 1, (-1 : F)] : List F)
            · simpa using hx
            · exfalso
              have h4_nd : (x :: [0, 1, (-1 : F)]).Nodup := List.nodup_cons.mpr ⟨hx, h3_nd⟩
              have hle := list_nodup_subset_length (x :: [0, 1, (-1 : F)]) ffd.elems h4_nd (fun y _ => ffd.complete y)
              simp at hle
              omega
          have h2_eq_m1 : (2 : F) = -1 := by
            rcases h_all3 (2 : F) with h20 | h21 | h2m1
            · exact absurd h20 h2
            · exfalso
              have h10 : (1 : F) = 0 := by
                have h := congrArg (fun t => t - 1) h21
                rw [fsub_eq_add_neg, fsub_eq_add_neg, ftwo_eq, fadd_assoc 1 1 (-1), fadd_neg_cancel, fadd_zero] at h
                exact h
              exact fone_ne_zero h10
            · exact h2m1
          have hm_eq1 : natCastF (F := F) m = 1 := by
            rcases h_all3 (natCastF m) with hm0 | hm1' | hmm1
            · exact absurd hm0 hm_nz
            · exact hm1'
            · exact absurd (hmm1.trans h2_eq_m1.symm) hm2_cast
          have h2m_eq : natCastF (F := F) (m + m) = 2 := by
            rw [natCastF_add, hm_eq1, ← ftwo_eq]
          have h11 : (1 : F) * 1 + 1 * 1 = natCastF (m + m) := by
            rw [fmul_one, ← ftwo_eq, h2m_eq]
          have hm11 : (-1 : F) * (-1) + (-1) * (-1) = natCastF (m + m) := by
            rw [fneg_mul_neg]; exact h11
          apply from_xzuv 1 1 (-1) (-1) h11 hm11
          · intro h0
            have : (2 : F) = 0 := by
              have := congrArg Neg.neg h0
              change -((-1 : F) + (-1)) = -0 at this
              rwa [fneg_add, fneg_neg, fneg_zero, ← ftwo_eq] at this
            exact h2 this
          · intro h0
            have : (2 : F) = 0 := by
              have := congrArg Neg.neg h0
              change -((-1 : F) + (-1)) = -0 at this
              rwa [fneg_add, fneg_neg, fneg_zero, ← ftwo_eq] at this
            exact h2 this
          · rw [hm_eq1, fsub_self, fzero_mul, fzero_add]; exact fneg_ne_zero fone_ne_zero
          · rw [hm_eq1, fsub_self, fzero_mul, fzero_add]; exact fneg_ne_zero fone_ne_zero
        · -- |F| = 5: 0, 1, -1, 2, -2 are all 5 elements!
          have h2_ne_1 : (2 : F) ≠ 1 := by
            intro h21
            have h10 : (1 : F) = 0 := by
              have h := congrArg (fun t => t - 1) h21
              rw [fsub_eq_add_neg, fsub_eq_add_neg, ftwo_eq, fadd_assoc 1 1 (-1), fadd_neg_cancel, fadd_zero] at h
              exact h
            exact fone_ne_zero h10
          have h2_ne_m1 : (2 : F) ≠ -1 := by
            intro h2m1
            have h30 : (1 : F) + (1 + 1) = 0 := by
              rw [← ftwo_eq, fadd_comm, h2m1, fneg_add_cancel]
            -- If 3 = 0, then {0, 1, -1} is closed under +1, so any a ∉ {0, 1, -1} produces 6 distinct elements!
            have hex_a : ∃ a : F, a ∈ ffd.elems ∧ a ∉ ([0, 1, (-1 : F)] : List F) := by
              by_cases h : ∃ a, a ∈ ffd.elems ∧ a ∉ ([0, 1, (-1 : F)] : List F)
              · exact h
              · exfalso
                have hsub : ∀ x, x ∈ ffd.elems → x ∈ ([0, 1, (-1 : F)] : List F) := by
                  intro x hx
                  by_cases hnx : x ∈ ([0, 1, (-1 : F)] : List F)
                  · exact hnx
                  · exact absurd ⟨x, hx, hnx⟩ h
                have hle := list_nodup_subset_length ffd.elems [0, 1, (-1 : F)] ffd.nodup hsub
                simp at hle; omega
            rcases hex_a with ⟨a, _, ha_not⟩
            have ha0 : a ≠ 0 := fun h => ha_not (by simp [h])
            have ha1 : a ≠ 1 := fun h => ha_not (by simp [h])
            have ham1 : a ≠ -1 := fun h => ha_not (by simp [h])
            have ha1_not : a + 1 ∉ ([0, 1, (-1 : F)] : List F) := by
              intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h0 | h1 | hm1
              · exact ham1 (fneg_eq_of_add_eq_zero (by rw [fadd_comm]; exact h0) |>.symm)
              · exact ha0 (fadd_left_cancel (a := 1) (by rw [fadd_comm 1 a, h1, fadd_zero]))
              · -- a + 1 = -1 => a = -2 = 1!
                have h2e : a = 1 := by
                  have h := congrArg (fun t => t - 1) hm1
                  change (a + 1) + (-1) = (-1) + (-1) at h
                  rw [fadd_assoc, fadd_neg_cancel, fadd_zero, ← fneg_add, ← ftwo_eq, h2m1, fneg_neg] at h
                  exact h
                exact ha1 h2e
            have ham1_not : a - 1 ∉ ([0, 1, (-1 : F)] : List F) := by
              intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h0 | h1 | hm1
              · exact ha1 (feq_of_sub_eq_zero h0)
              · -- a - 1 = 1 => a = 2 = -1!
                have ha2 : a = -1 := by
                  have h := congrArg (fun t => t + 1) h1
                  change (a + (-1)) + 1 = 1 + 1 at h
                  rw [fadd_assoc, fneg_add_cancel, fadd_zero, ← ftwo_eq, h2m1] at h
                  exact h
                exact ham1 ha2
              · exact ha0 (fadd_left_cancel (a := -1) (by rw [fadd_comm (-1) a, ← fsub_eq_add_neg, hm1, fadd_zero]))
            have h3a_nd : ([a, a + 1, a - 1] : List F).Nodup := by
              refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton _⟩⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false]
                rintro (h | h)
                · have : (1 : F) = 0 := fadd_left_cancel (a := a) (by rw [h.symm, fadd_zero]); exact fone_ne_zero this
                · have : (-1 : F) = 0 := fadd_left_cancel (a := a) (by rw [← fsub_eq_add_neg, h.symm, fadd_zero])
                  exact fneg_ne_zero fone_ne_zero this
              · simp only [List.mem_cons, List.not_mem_nil, or_false]
                intro h
                have : (2 : F) = 0 := by
                  have h' := congrArg (fun t => t - a) h
                  change (a + 1) + (-a) = (a + (-1)) + (-a) at h'
                  rw [fadd_comm a 1, fadd_assoc 1 a (-a), fadd_neg_cancel, fadd_zero,
                      fadd_comm a (-1), fadd_assoc (-1) a (-a), fadd_neg_cancel, fadd_zero] at h'
                  have h'' := congrArg (fun t => t + 1) h'
                  rw [fneg_add_cancel, ← ftwo_eq] at h''
                  exact h''
                exact h2 this
            have h6_nd : ([0, 1, (-1 : F)] ++ [a, a + 1, a - 1]).Nodup := by
              rw [List.nodup_append]
              refine ⟨h3_nd, h3a_nd, ?_⟩
              intro x hx y hy heq
              subst heq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl
              · exact ha_not hx
              · exact ha1_not hx
              · exact ham1_not hx
            have hle := list_nodup_subset_length ([0, 1, (-1 : F)] ++ [a, a + 1, a - 1]) ffd.elems h6_nd
              (fun x _ => ffd.complete x)
            simp at hle
            omega
          have h2_ne_m2 : (2 : F) ≠ -2 := fun h => h2 ((fneg_eq_self_iff h2).mp h.symm)
          have hm2_ne_0 : -(2 : F) ≠ 0 := fneg_ne_zero h2
          have hm2_ne_1 : -(2 : F) ≠ 1 := fun h => h2_ne_m1 (by have := congrArg Neg.neg h; rwa [fneg_neg] at this)
          have hm2_ne_m1 : -(2 : F) ≠ -1 := fun h => h2_ne_1 (by have := congrArg Neg.neg h; rwa [fneg_neg, fneg_neg] at this)
          have h5_nd : ([0, 1, (-1 : F), 2, (-2 : F)] : List F).Nodup := by
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_singleton _⟩⟩⟩⟩
            · simp [fzero_ne_one, (fneg_ne_zero fone_ne_zero).symm, h2.symm, hm2_ne_0.symm]
            · simp [h1m1, h2_ne_1.symm, hm2_ne_1.symm]
            · simp [h2_ne_m1.symm, hm2_ne_m1.symm]
            · simp [h2_ne_m2]
          have h_all5 : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2 := by
            intro x
            by_cases hx : x ∈ ([0, 1, (-1 : F), 2, (-2 : F)] : List F)
            · simpa using hx
            · exfalso
              have h6_nd : (x :: [0, 1, (-1 : F), 2, (-2 : F)]).Nodup := List.nodup_cons.mpr ⟨hx, h5_nd⟩
              have hle := list_nodup_subset_length _ ffd.elems h6_nd (fun y _ => ffd.complete y)
              simp at hle; omega
          have h4_eq_m1 : (2 : F) * 2 = -1 := by
            rcases h_all5 ((2 : F) * 2) with h0 | h1 | hm1 | h2e | hm2e
            · exact absurd h0 (fmul_ne_zero h2 h2)
            · -- 2*2 = 1 => (2-1)(2+1) = 0 => 2=1 or 2=-1, both false!
              have h30 : ((2 : F) - 1) * (2 + 1) = 0 := by rw [fsub_mul_add_eq, h1, fmul_one, fsub_self]
              cases fmul_eq_zero_iff.mp h30 with
              | inl h => exact absurd (feq_of_sub_eq_zero h) h2_ne_1
              | inr h => exact absurd (fneg_eq_of_add_eq_zero (by rw [fadd_comm]; exact h)).symm h2_ne_m1
            · exact hm1
            · -- 2*2 = 2 => 2 = 1, false!
              have h21 : (2 : F) = 1 := by
                have := congrArg (fun t => t * finv (2 : F)) h2e
                rwa [fmul_assoc, fmul_inv_cancel h2, fmul_one] at this
              exact absurd h21 h2_ne_1
            · -- 2*2 = -2 => 2 = -1, false!
              have h2m1 : (2 : F) = -1 := by
                have := congrArg (fun t => t * finv (2 : F)) hm2e
                rwa [fmul_assoc, fmul_inv_cancel h2, fmul_one, fneg_mul, fmul_inv_cancel h2] at this
              exact absurd h2m1 h2_ne_m1
          have h5_eq0 : (2 : F) + (2 + 1) = 0 := by
            rw [← fadd_assoc, ← ftwo_mul 2, h4_eq_m1, fneg_add_cancel]
          -- Now case split on natCastF m ∈ {1, -1, -2} (since ≠ 0, ≠ 2)
          rcases h_all5 (natCastF m) with hm0 | hm1' | hmm1 | hm2e | hmm2
          · exact absurd hm0 hm_nz
          · -- m = 1 in F => 2m = 2. Take (1, 1), (-1, -1)
            have h2m : natCastF (F := F) (m + m) = 2 := by rw [natCastF_add, hm1', ← ftwo_eq]
            have h11 : (1 : F) * 1 + 1 * 1 = natCastF (m + m) := by rw [fmul_one, ← ftwo_eq, h2m]
            have hm11 : (-1 : F) * (-1) + (-1) * (-1) = natCastF (m + m) := by rw [fneg_mul_neg]; exact h11
            apply from_xzuv 1 1 (-1) (-1) h11 hm11
            · intro h0; apply h2
              have := congrArg Neg.neg h0
              change -((-1 : F) + (-1)) = -0 at this
              rwa [fneg_add, fneg_neg, fneg_zero, ← ftwo_eq] at this
            · intro h0; apply h2
              have := congrArg Neg.neg h0
              change -((-1 : F) + (-1)) = -0 at this
              rwa [fneg_add, fneg_neg, fneg_zero, ← ftwo_eq] at this
            · rw [hm1', fsub_self, fzero_mul, fzero_add]; exact fneg_ne_zero fone_ne_zero
            · rw [hm1', fsub_self, fzero_mul, fzero_add]; exact fneg_ne_zero fone_ne_zero
          · -- m = -1 in F => 2m = -2 = 2*2 - 1? Wait: -2 = 3 = 4 + 4! Take (2, 2), (-2, -2)!
            have h2m : natCastF (F := F) (m + m) = -2 := by
              rw [natCastF_add, hmm1, ← fneg_add, ← ftwo_eq]
            have h22 : (2 : F) * 2 + (2 : F) * 2 = natCastF (m + m) := by
              -- (-1) + (-1) = -2! Wait: (5 = 0) => (-1) + (-1) = -2!
              rw [h4_eq_m1, ← fneg_add, ← ftwo_eq, h2m]
            have hm22 : (-2 : F) * (-2) + (-2 : F) * (-2) = natCastF (m + m) := by
              rw [fneg_mul_neg]; exact h22
            apply from_xzuv 2 2 (-2) (-2) h22 hm22
            · intro h0; apply h2
              have := congrArg Neg.neg h0
              change -((-2 : F) + (-2)) = -0 at this
              rw [fneg_add, fneg_neg, fneg_zero, ← ftwo_mul, h4_eq_m1] at this
              exact absurd this (fneg_ne_zero fone_ne_zero)
            · intro h0; apply h2
              have := congrArg Neg.neg h0
              change -((-2 : F) + (-2)) = -0 at this
              rw [fneg_add, fneg_neg, fneg_zero, ← ftwo_mul, h4_eq_m1] at this
              exact absurd this (fneg_ne_zero fone_ne_zero)
            · -- (m - 1)*2 + (-2) = (-2)*2 - 2 = -(4) - 2 = 1 - 2 = -1 ≠ 0!
              rw [hmm1]
              have hval : (-1 - 1 : F) * 2 + (-2 : F) = -1 := by
                change ((-1 : F) + (-1)) * 2 + (-2) = -1
                rw [← fneg_add 1 1, ← ftwo_eq, fneg_mul, h4_eq_m1, fneg_neg]
                -- 1 + (-2) = -1!
                have h1m2 : (1 : F) + (-2 : F) = -1 := by
                  rw [ftwo_eq, fneg_add, ← fadd_assoc, fadd_neg_cancel, fzero_add]
                exact h1m2
              rw [hval]; exact fneg_ne_zero fone_ne_zero
            · rw [hmm1]
              have hval : (-1 - 1 : F) * 2 + (-2 : F) = -1 := by
                change ((-1 : F) + (-1)) * 2 + (-2) = -1
                rw [← fneg_add 1 1, ← ftwo_eq, fneg_mul, h4_eq_m1, fneg_neg]
                rw [ftwo_eq, fneg_add, ← fadd_assoc, fadd_neg_cancel, fzero_add]
              rw [hval]; exact fneg_ne_zero fone_ne_zero
          · exact absurd hm2e hm2_cast
          · -- m = -2 in F => 2m = -4 = 1! Take (1, 0), (0, 1)!
            have h2m : natCastF (F := F) (m + m) = 1 := by
              rw [natCastF_add, hmm2, ← fneg_add, ← ftwo_mul, h4_eq_m1, fneg_neg]
            have h10 : (1 : F) * 1 + 0 * 0 = natCastF (m + m) := by rw [fmul_one, fzero_mul, fadd_zero, h2m]
            have h01 : (0 : F) * 0 + 1 * 1 = natCastF (m + m) := by rw [fmul_one, fzero_mul, fzero_add, h2m]
            apply from_xzuv 1 0 0 1 h10 h01
            · intro h0; exact fneg_ne_zero fone_ne_zero (by change 0 + (-1 : F) = 0 at h0; rwa [fzero_add] at h0)
            · intro h0; exact fone_ne_zero (by change 1 + (-0 : F) = 0 at h0; rwa [fneg_zero, fadd_zero] at h0)
            · rw [hmm2, fmul_one, fadd_zero]
              intro h0
              -- -2 - 1 = 0 => -2 = 1, contradiction!
              have hm21 : (-2 : F) = 1 := by
                have h := congrArg (fun t => t + 1) h0
                change ((-2 : F) + (-1)) + 1 = 0 + 1 at h
                rwa [fadd_assoc, fneg_add_cancel, fadd_zero, fzero_add] at h
              exact hm2_ne_1 hm21
            · rw [hmm2, fmul_zero, fzero_add]; exact fone_ne_zero

end FieldPigeonhole

end UniversalEvenExistence

section DeterminantObstruction

open CommFieldLemmas

section MatrixAlgebra

variable {F : Type} [CommField F]

theorem idMat_isHType (n : Nat) (hn1 : natCastF (F := F) n = 1) : IsHTypeMatrix F n (idMat F n) := by
  intro i j
  unfold dot idMat
  have h1 : (fun k : Fin n => (if i = k then (1 : F) else 0) * (if j = k then 1 else 0)) =
            (fun k : Fin n => if k = i then (if i = j then 1 else 0) else 0) := by
    funext k
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, fone_mul]
      by_cases hij : k = j
      · subst hij
        simp only [ite_true]
      · have hji : j ≠ k := fun h => hij h.symm
        simp only [hij, hji, ite_false]
    · have hik : i ≠ k := fun h => hki h.symm
      simp only [hki, hik, ite_false, fzero_mul]
  rw [h1, finSum_ite_eq, hn1]

theorem matMul_id_left (n : Nat) (A : Mat F n) : matMul n (idMat F n) A = A := by
  funext i j
  unfold matMul idMat
  have h1 : (fun k : Fin n => (if i = k then (1 : F) else 0) * A k j) =
            (fun k : Fin n => if k = i then A i j else 0) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp only [ite_true, fone_mul]
    · have hik : i ≠ k := fun h => hki h.symm; simp only [hki, hik, ite_false, fzero_mul]
  rw [h1, finSum_ite_eq]

theorem matMul_id_right (n : Nat) (A : Mat F n) : matMul n A (idMat F n) = A := by
  funext i j
  unfold matMul idMat
  have h1 : (fun k : Fin n => A i k * (if k = j then (1 : F) else 0)) =
            (fun k : Fin n => if k = j then A i j else 0) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp only [ite_true, fmul_one]
    · simp only [hkj, ite_false, fmul_zero]
  rw [h1, finSum_ite_eq]

theorem matMul_assoc (n : Nat) (A B C : Mat F n) :
    matMul n (matMul n A B) C = matMul n A (matMul n B C) := by
  funext i j
  unfold matMul
  have h1 : finSum n (fun k => finSum n (fun r => A i r * B r k) * C k j) =
            finSum n (fun k => finSum n (fun r => (A i r * B r k) * C k j)) := by
    apply finSum_congr; intro k
    rw [← finSum_smul_right]
  have h2 : finSum n (fun r => A i r * finSum n (fun k => B r k * C k j)) =
            finSum n (fun r => finSum n (fun k => A i r * (B r k * C k j))) := by
    apply finSum_congr; intro r
    rw [← finSum_smul_left]
  rw [h1, h2, finSum_comm]
  apply finSum_congr; intro r
  apply finSum_congr; intro k
  exact fmul_assoc _ _ _

theorem matTranspose_id (n : Nat) : matTranspose n (idMat F n) = idMat F n := by
  funext i j
  unfold matTranspose idMat
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp [hij, hji]

theorem matTranspose_transpose (n : Nat) (A : Mat F n) :
    matTranspose n (matTranspose n A) = A := rfl

theorem matTranspose_matMul (n : Nat) (A B : Mat F n) :
    matTranspose n (matMul n A B) = matMul n (matTranspose n B) (matTranspose n A) := by
  funext i j
  unfold matTranspose matMul
  apply finSum_congr; intro k
  exact fmul_comm _ _

theorem isHType_iff_matMul_transpose (n : Nat) (H : Mat F n) :
    IsHTypeMatrix F n H ↔
      matMul n H (matTranspose n H) = (fun i j => if i = j then natCastF n else 0) := by
  constructor
  · intro hH
    funext i j
    exact hH i j
  · intro hM i j
    exact congrFun (congrFun hM i) j

end MatrixAlgebra

section DetDefAndProperties

variable {F : Type} [CommField F]

def signPow (k : Nat) : F :=
  if k % 2 == 0 then 1 else -1

theorem signPow_zero : (signPow 0 : F) = 1 := rfl

theorem signPow_succ (k : Nat) : (signPow (k + 1) : F) = - signPow k := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : k % 2 = 1 := by omega
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h0, h1, fneg_neg]

theorem signPow_mul_self (k : Nat) : (signPow k : F) * signPow k = 1 := by
  unfold signPow
  by_cases h : k % 2 == 0
  · simp [h, fmul_one]
  · simp [h, fneg_mul_neg, fmul_one]

def skipIdx (n : Nat) (skip : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < skip.val then ⟨j.val, Nat.lt_trans h skip.isLt⟩
  else j.succ

theorem skipIdx_lt {n : Nat} {skip : Fin (n + 1)} {j : Fin n} (h : j.val < skip.val) :
    (skipIdx n skip j).val = j.val := by
  unfold skipIdx
  simp [h]

theorem skipIdx_ge {n : Nat} {skip : Fin (n + 1)} {j : Fin n} (h : skip.val ≤ j.val) :
    (skipIdx n skip j).val = j.val + 1 := by
  unfold skipIdx
  have hnot : ¬ (j.val < skip.val) := Nat.not_lt_of_ge h
  simp [hnot]

theorem skipIdx_comm {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) (hk : k.val < j.val) (c : Fin n) :
    skipIdx (n + 1) j (skipIdx n k c) =
      skipIdx (n + 1) ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (n + 1))⟩
        (skipIdx n ⟨j.val - 1, by omega⟩ c) := by
  apply Fin.ext
  by_cases h1 : c.val < k.val
  · have h2 : c.val < j.val - 1 := by omega
    have h3 : (skipIdx n k c).val < j.val := by rw [skipIdx_lt h1]; omega
    rw [skipIdx_lt h3, skipIdx_lt h1]
    have h4 : (skipIdx n ⟨j.val - 1, by omega⟩ c).val < k.val := by rw [skipIdx_lt h2]; exact h1
    rw [skipIdx_lt h4, skipIdx_lt h2]
  · have hck : k.val ≤ c.val := Nat.le_of_not_lt h1
    by_cases h2 : c.val < j.val - 1
    · have h3 : (skipIdx n k c).val < j.val := by rw [skipIdx_ge hck]; omega
      rw [skipIdx_lt h3, skipIdx_ge hck]
      have h4 : k.val ≤ (skipIdx n ⟨j.val - 1, by omega⟩ c).val := by rw [skipIdx_lt h2]; exact hck
      rw [skipIdx_ge h4, skipIdx_lt h2]
    · have hcj : j.val - 1 ≤ c.val := Nat.le_of_not_lt h2
      have h3 : j.val ≤ (skipIdx n k c).val := by rw [skipIdx_ge hck]; omega
      rw [skipIdx_ge h3, skipIdx_ge hck]
      have h4 : k.val ≤ (skipIdx n ⟨j.val - 1, by omega⟩ c).val := by rw [skipIdx_ge hcj]; omega
      rw [skipIdx_ge h4, skipIdx_ge hcj]

def minor {n : Nat} (A : Mat F (n + 1)) (col : Fin (n + 1)) : Mat F n :=
  fun i j => A i.succ (skipIdx n col j)

def det : {n : Nat} → Mat F n → F
  | 0, _ => 1
  | n + 1, A => finSum (n + 1) (fun j => signPow j.val * A 0 j * det (minor A j))

omit [CommField F] in
theorem minor_eq_if_row {n : Nat} (A B : Mat F (n + 1)) (h : ∀ i : Fin n, A i.succ = B i.succ)
    (col : Fin (n + 1)) : minor A col = minor B col := by
  funext i j
  unfold minor
  exact congrFun (h i) (skipIdx n col j)

theorem det_id (n : Nat) : det (idMat F n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold det
    have h0 : ∀ j : Fin (n + 1),
        signPow j.val * idMat F (n + 1) 0 j * det (minor (idMat F (n + 1)) j) =
        if j = 0 then 1 else 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hm : minor (idMat F (n + 1)) 0 = idMat F n := by
          funext a b
          unfold minor idMat skipIdx
          have hnot : ¬ b.val < (0 : Fin (n + 1)).val := Nat.not_lt_zero _
          simp only [hnot, dite_false]
          by_cases hab : a = b
          · subst hab; simp
          · have habs : a.succ ≠ b.succ := fun heq => hab (Fin.ext (by
              have := congrArg Fin.val heq; simp at this; exact this))
            simp [hab, habs]
        have h00 : idMat F (n + 1) 0 0 = 1 := rfl
        have hv0 : (0 : Fin (n + 1)).val = 0 := rfl
        rw [hm, ih, h00, hv0, signPow_zero, fone_mul, fone_mul]
        simp
      · have h0j : idMat F (n + 1) 0 j = 0 := by
          unfold idMat
          have hne : (0 : Fin (n + 1)) ≠ j := fun heq => hj heq.symm
          simp [hne]
        rw [h0j, fmul_zero, fzero_mul]
        simp [hj]
    rw [finSum_congr h0, finSum_ite_eq]

def replaceRow {n : Nat} (A : Mat F n) (r : Fin n) (v : Fin n → F) : Mat F n :=
  fun i => if i = r then v else A i

omit [CommField F] in
theorem replaceRow_same {n : Nat} (A : Mat F n) (r : Fin n) : replaceRow A r (A r) = A := by
  funext i j
  unfold replaceRow
  by_cases hir : i = r
  · subst hir; simp
  · simp [hir]

theorem det_row_add {n : Nat} (A : Mat F n) (r : Fin n) (u v : Fin n → F) :
    det (replaceRow A r (fun j => u j + v j)) =
      det (replaceRow A r u) + det (replaceRow A r v) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    unfold det
    rw [← finSum_add]
    apply finSum_congr
    intro j
    by_cases hr0 : r = 0
    · subst hr0
      have hm1 : minor (replaceRow A 0 (fun j => u j + v j)) j = minor A j := by
        apply minor_eq_if_row; intro i; unfold replaceRow; simp [Fin.succ_ne_zero]
      have hm2 : minor (replaceRow A 0 u) j = minor A j := by
        apply minor_eq_if_row; intro i; unfold replaceRow; simp [Fin.succ_ne_zero]
      have hm3 : minor (replaceRow A 0 v) j = minor A j := by
        apply minor_eq_if_row; intro i; unfold replaceRow; simp [Fin.succ_ne_zero]
      have hr_uv : replaceRow A 0 (fun j => u j + v j) 0 j = u j + v j := by unfold replaceRow; simp
      have hr_u : replaceRow A 0 u 0 j = u j := by unfold replaceRow; simp
      have hr_v : replaceRow A 0 v 0 j = v j := by unfold replaceRow; simp
      rw [hm1, hm2, hm3, hr_uv, hr_u, hr_v, fleft_distrib, fright_distrib]
    · obtain ⟨r', hr'⟩ : ∃ r' : Fin n, r = r'.succ := by
        refine ⟨⟨r.val - 1, by have := Fin.pos_iff_ne_zero.mpr hr0; omega⟩, ?_⟩
        apply Fin.ext; simp; have := Fin.pos_iff_ne_zero.mpr hr0; omega
      subst hr'
      have h0eq : ∀ w : Fin (n + 1) → F, replaceRow A r'.succ w 0 j = A 0 j := by
        intro w; unfold replaceRow; have hne : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm; simp [hne]
      have hm_rep : ∀ w : Fin (n + 1) → F,
          minor (replaceRow A r'.succ w) j = replaceRow (minor A j) r' (fun c => w (skipIdx n j c)) := by
        intro w; funext i c; unfold minor replaceRow
        by_cases hir : i = r'
        · subst hir; simp
        · have his : i.succ ≠ r'.succ := fun heq => hir (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this))
          simp [hir, his]
      rw [h0eq, h0eq, h0eq, hm_rep, hm_rep, hm_rep, ih (minor A j) r']
      rw [fleft_distrib]

theorem det_row_smul {n : Nat} (A : Mat F n) (r : Fin n) (c : F) (v : Fin n → F) :
    det (replaceRow A r (fun j => c * v j)) = c * det (replaceRow A r v) := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    unfold det
    rw [← finSum_smul_left]
    apply finSum_congr
    intro j
    by_cases hr0 : r = 0
    · subst hr0
      have hm1 : minor (replaceRow A 0 (fun j => c * v j)) j = minor A j := by
        apply minor_eq_if_row; intro i; unfold replaceRow; simp [Fin.succ_ne_zero]
      have hm2 : minor (replaceRow A 0 v) j = minor A j := by
        apply minor_eq_if_row; intro i; unfold replaceRow; simp [Fin.succ_ne_zero]
      have h01 : replaceRow A 0 (fun j => c * v j) 0 j = c * v j := by unfold replaceRow; simp
      have h02 : replaceRow A 0 v 0 j = v j := by unfold replaceRow; simp
      rw [hm1, hm2, h01, h02]
      calc signPow j.val * (c * v j) * det (minor A j)
          = (signPow j.val * (c * v j)) * det (minor A j) := rfl
        _ = (c * (signPow j.val * v j)) * det (minor A j) := by
            rw [← fmul_assoc (signPow j.val) c (v j), fmul_comm (signPow j.val) c, fmul_assoc c (signPow j.val) (v j)]
        _ = c * (signPow j.val * v j * det (minor A j)) := fmul_assoc _ _ _
    · obtain ⟨r', hr'⟩ : ∃ r' : Fin n, r = r'.succ := by
        refine ⟨⟨r.val - 1, by have := Fin.pos_iff_ne_zero.mpr hr0; omega⟩, ?_⟩
        apply Fin.ext; simp; have := Fin.pos_iff_ne_zero.mpr hr0; omega
      subst hr'
      have h0eq : ∀ w : Fin (n + 1) → F, replaceRow A r'.succ w 0 j = A 0 j := by
        intro w; unfold replaceRow; have hne : (0 : Fin (n + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm; simp [hne]
      have hm_rep : ∀ w : Fin (n + 1) → F,
          minor (replaceRow A r'.succ w) j = replaceRow (minor A j) r' (fun col => w (skipIdx n j col)) := by
        intro w; funext i col; unfold minor replaceRow
        by_cases hir : i = r'
        · subst hir; simp
        · have his : i.succ ≠ r'.succ := fun heq => hir (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this))
          simp [hir, his]
      rw [h0eq, h0eq, hm_rep, hm_rep, ih (minor A j) r']
      calc signPow j.val * A 0 j * (c * det (replaceRow (minor A j) r' fun col => v (skipIdx n j col)))
          = ((signPow j.val * A 0 j) * c) * det (replaceRow (minor A j) r' fun col => v (skipIdx n j col)) :=
            (fmul_assoc _ _ _).symm
        _ = (c * (signPow j.val * A 0 j)) * det (replaceRow (minor A j) r' fun col => v (skipIdx n j col)) := by
            rw [fmul_comm (signPow j.val * A 0 j) c]
        _ = c * (signPow j.val * A 0 j * det (replaceRow (minor A j) r' fun col => v (skipIdx n j col))) :=
            fmul_assoc _ _ _

theorem det_zero_row {n : Nat} (A : Mat F n) (r : Fin n) (hr : ∀ j, A r j = 0) : det A = 0 := by
  have h1 : A = replaceRow A r (fun j => (0 : F) * A r j) := by
    funext i j
    unfold replaceRow
    by_cases hir : i = r
    · subst hir; simp [hr j, fzero_mul]
    · simp [hir]
  rw [h1, det_row_smul, fzero_mul]

theorem finSum_antisym_pairs (m : Nat) (g : Fin (m + 1) → Fin m → F)
    (hanti : ∀ (j : Fin (m + 1)) (k : Fin m) (hk : k.val < j.val),
      g j k + g ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩
        ⟨j.val - 1, by omega⟩ = 0) :
    finSum (m + 1) (fun j => finSum m (fun k => g j k)) = 0 := by
  induction m with
  | zero =>
    unfold finSum
    change (0 : F) + 0 = 0
    exact fzero_add 0
  | succ m ih =>
    rw [finSum_succ]
    have hsplit : finSum (m + 1) (fun j => finSum (m + 1) (fun k => g j.castSucc k)) =
        finSum (m + 1) (fun j => finSum m (fun k => g j.castSucc k.castSucc)) +
        finSum (m + 1) (fun j => g j.castSucc ⟨m, Nat.lt_succ_self m⟩) := by
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [finSum_succ]
    rw [hsplit]
    have h_ih : finSum (m + 1) (fun j => finSum m (fun k => g j.castSucc k.castSucc)) = 0 := by
      apply ih (fun j k => g j.castSucc k.castSucc)
      intro j k hk
      exact hanti j.castSucc k.castSucc hk
    rw [h_ih, fzero_add, ← finSum_add]
    have h0 : ∀ j : Fin (m + 1),
        g j.castSucc ⟨m, Nat.lt_succ_self m⟩ + g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j = 0 := by
      intro j
      have h := hanti ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ j j.isLt
      rw [fadd_comm] at h
      exact h
    rw [finSum_congr h0, finSum_zero_fn]

theorem det_adj_eq_zero {n : Nat} (A : Mat F (n + 2)) (r : Fin (n + 1))
    (heq : A ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩ = A r.succ) :
    det A = 0 := by
  induction n with
  | zero =>
    have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
    subst hr0
    unfold det
    change (0 + (signPow 0 * A 0 0 * (0 + signPow 0 * minor A 0 0 0 * 1))) +
        (signPow 1 * A 0 1 * (0 + signPow 0 * minor A 1 0 0 * 1)) = 0
    have hm0 : minor A 0 0 0 = A 1 1 := rfl
    have hm1 : minor A 1 0 0 = A 1 0 := rfl
    have ha0 : A 0 0 = A 1 0 := congrFun heq 0
    have ha1 : A 0 1 = A 1 1 := congrFun heq 1
    rw [hm0, hm1, ha0, ha1, fzero_add, fzero_add, fzero_add]
    have hs0 : (signPow 0 : F) = 1 := signPow_zero
    have hs1 : (signPow 1 : F) = -1 := by rw [show (1 : Nat) = 0 + 1 from rfl, signPow_succ, signPow_zero]
    simp only [hs0, hs1, fone_mul, fmul_one, fneg_mul]
    rw [fmul_comm (A 1 1) (A 1 0), fadd_neg_cancel]
  | succ n ih =>
    by_cases hr0 : r.val = 0
    · have hr_eq : r = 0 := Fin.ext hr0
      subst hr_eq
      unfold det
      have det_succ_eq : ∀ {m : Nat} (B : Mat F (m + 1)),
          det B = finSum (m + 1) (fun k => signPow k.val * B 0 k * det (minor B k)) := fun _ => rfl
      have hexp : ∀ j : Fin (n + 3),
          signPow j.val * A 0 j * det (minor A j) =
          finSum (n + 2) (fun k =>
            (signPow j.val * signPow k.val) * (A 0 j * A 1 (skipIdx (n + 2) j k)) *
              det (minor (minor A j) k)) := by
        intro j
        rw [det_succ_eq (minor A j), ← finSum_smul_left]
        apply finSum_congr; intro k
        have hm0 : minor A j 0 k = A 1 (skipIdx (n + 2) j k) := rfl
        rw [hm0]
        calc (signPow j.val * A 0 j) * (signPow k.val * A 1 (skipIdx (n + 2) j k) * det (minor (minor A j) k))
            = ((signPow j.val * A 0 j) * (signPow k.val * A 1 (skipIdx (n + 2) j k))) * det (minor (minor A j) k) :=
              (fmul_assoc _ _ _).symm
          _ = ((signPow j.val * signPow k.val) * (A 0 j * A 1 (skipIdx (n + 2) j k))) * det (minor (minor A j) k) := by
              rw [fmul_assoc (signPow j.val) (A 0 j), fmul_comm (A 0 j) (signPow k.val * _),
                  fmul_assoc (signPow k.val) (A 1 (skipIdx (n + 2) j k)) (A 0 j),
                  fmul_comm (A 1 (skipIdx (n + 2) j k)) (A 0 j), ← fmul_assoc]
      rw [finSum_congr hexp]
      apply finSum_antisym_pairs (n + 2)
      intro j k hk
      let j' : Fin (n + 3) := ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (n + 2))⟩
      let k' : Fin (n + 2) := ⟨j.val - 1, by omega⟩
      have hmin : minor (minor A j) k = minor (minor A j') k' := by
        funext a b
        unfold minor
        congr 1
        exact skipIdx_comm j k hk b
      have hsk1 : skipIdx (n + 2) j k = j' := by
        apply Fin.ext; rw [skipIdx_lt hk]
      have hsk2 : skipIdx (n + 2) j' k' = j := by
        apply Fin.ext
        have hge : j'.val ≤ k'.val := by show k.val ≤ j.val - 1; omega
        rw [skipIdx_ge hge]
        show (j.val - 1) + 1 = j.val
        omega
      have ha_eq : A 0 j * A 1 (skipIdx (n + 2) j k) = A 0 j' * A 1 (skipIdx (n + 2) j' k') := by
        rw [hsk1, hsk2]
        have h0j : A 0 j = A 1 j := congrFun heq j
        have h0j' : A 0 j' = A 1 j' := congrFun heq j'
        rw [h0j, h0j', fmul_comm]
      have hsgn : (signPow j'.val : F) * signPow k'.val = - (signPow j.val * signPow k.val) := by
        have hjv : j.val = k'.val + 1 := by show j.val = (j.val - 1) + 1; omega
        have hj'v : j'.val = k.val := rfl
        rw [hjv, hj'v, signPow_succ, fneg_mul, fneg_neg, fmul_comm]
      rw [hmin, ha_eq, hsgn, fneg_mul, fneg_mul, fadd_neg_cancel]
    · have hr_pos : 0 < r.val := Nat.pos_of_ne_zero hr0
      let r' : Fin (n + 1) := ⟨r.val - 1, by omega⟩
      unfold det
      have h0 : ∀ j : Fin (n + 3),
          signPow j.val * A 0 j * det (minor A j) = 0 := by
        intro j
        have hm : det (minor A j) = 0 := by
          apply ih (minor A j) r'
          funext c
          unfold minor
          have hr1 : (⟨r'.val, Nat.lt_trans r'.isLt (Nat.lt_succ_self (n + 1))⟩ : Fin (n + 2)).succ =
              ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 2))⟩ := by
            apply Fin.ext; simp [r']; omega
          have hr2 : r'.succ.succ = r.succ := by
            apply Fin.ext; simp [r']; omega
          rw [hr1, hr2]
          exact congrFun heq (skipIdx (n + 2) j c)
        rw [hm, fmul_zero]
      rw [finSum_congr h0, finSum_zero_fn]

def swapRows {n : Nat} (r₁ r₂ : Fin n) (A : Mat F n) : Mat F n :=
  fun i => if i = r₁ then A r₂ else if i = r₂ then A r₁ else A i

omit [CommField F] in
theorem replaceRow_replaceRow_ne {n : Nat} (A : Mat F n) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂)
    (u v : Fin n → F) :
    replaceRow (replaceRow A r₁ u) r₂ v = replaceRow (replaceRow A r₂ v) r₁ u := by
  funext i j
  unfold replaceRow
  by_cases hi1 : i = r₁ <;> by_cases hi2 : i = r₂
  · exact absurd (hi1.symm.trans hi2) hne
  · simp [hi1, hne]
  · simp [hi2, hne.symm]
  · simp [hi1, hi2]

omit [CommField F] in
theorem replaceRow_idem {n : Nat} (A : Mat F n) (r : Fin n) (u v : Fin n → F) :
    replaceRow (replaceRow A r u) r v = replaceRow A r v := by
  funext i j
  unfold replaceRow
  by_cases hir : i = r <;> simp [hir]

omit [CommField F] in
theorem swapRows_eq_replace {n : Nat} (A : Mat F n) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    swapRows r₁ r₂ A = replaceRow (replaceRow A r₁ (A r₂)) r₂ (A r₁) := by
  funext i j
  unfold swapRows replaceRow
  by_cases hi1 : i = r₁
  · rw [hi1]; simp [hne]
  · by_cases hi2 : i = r₂
    · rw [hi2]; simp [hne.symm]
    · simp [hi1, hi2]

theorem det_bilinear_cancel {n : Nat} (A : Mat F n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂)
    (h_same_adj : ∀ (u : Fin n → F),
      det (replaceRow (replaceRow A r₁ u) r₂ u) = 0) :
    det (swapRows r₁ r₂ A) = - det A := by
  let u := A r₁
  let v := A r₂
  let uv : Fin n → F := fun j => u j + v j
  have h0 : det (replaceRow (replaceRow A r₁ uv) r₂ uv) = 0 := h_same_adj uv
  rw [det_row_add, replaceRow_replaceRow_ne _ hne uv u, replaceRow_replaceRow_ne _ hne uv v,
      det_row_add, det_row_add,
      replaceRow_replaceRow_ne _ hne.symm u u, h_same_adj u, fzero_add,
      replaceRow_replaceRow_ne _ hne.symm v v, h_same_adj v, fadd_zero] at h0
  have hA : replaceRow (replaceRow A r₂ u) r₁ v = swapRows r₁ r₂ A := by
    rw [replaceRow_replaceRow_ne _ hne.symm u v, ← swapRows_eq_replace A hne]
  have hA2 : replaceRow (replaceRow A r₂ v) r₁ u = A := by
    have h1 : replaceRow A r₂ (A r₂) = A := replaceRow_same A r₂
    rw [show v = A r₂ from rfl, h1, show u = A r₁ from rfl, replaceRow_same A r₁]
  rw [hA, hA2, fadd_comm] at h0
  exact (fneg_eq_of_add_eq_zero h0).symm

theorem det_swap_adj {n : Nat} (A : Mat F (n + 2)) (r : Fin (n + 1)) :
    det (swapRows ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩ r.succ A) = - det A := by
  let r0 : Fin (n + 2) := ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩
  have hne : r0 ≠ r.succ := fun h => by have := congrArg Fin.val h; simp [r0] at this
  apply det_bilinear_cancel A r0 r.succ hne
  intro u
  apply det_adj_eq_zero _ r
  funext j
  unfold replaceRow
  have hr0_eq : (⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩ : Fin (n + 2)) = r0 := rfl
  simp only [hr0_eq, hne, ite_false, ite_true]

theorem det_eq_rows_zero_lt {n : Nat} :
    ∀ (d : Nat) (A : Mat F n) (r₁ r₂ : Fin n),
      r₁.val < r₂.val → r₂.val - r₁.val = d + 1 → A r₁ = A r₂ → det A = 0
  | 0, A, r₁, r₂, hlt, hd, heq => by
    cases n with
    | zero => exact Fin.elim0 r₁
    | succ n =>
      cases n with
      | zero => have := r₁.isLt; have := r₂.isLt; omega
      | succ n =>
        let r : Fin (n + 1) := ⟨r₁.val, by have := r₂.isLt; omega⟩
        apply det_adj_eq_zero A r
        have h1 : (⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self (n + 1))⟩ : Fin (n + 2)) = r₁ :=
          Fin.ext rfl
        have h2 : r.succ = r₂ := Fin.ext (by simp [r]; omega)
        rw [h1, h2]
        exact heq
  | d + 1, A, r₁, r₂, hlt, hd, heq => by
    cases n with
    | zero => exact Fin.elim0 r₁
    | succ n =>
      cases n with
      | zero => have := r₁.isLt; have := r₂.isLt; omega
      | succ n =>
        let rm : Fin (n + 1) := ⟨r₂.val - 1, by have := r₂.isLt; omega⟩
        let rm0 : Fin (n + 2) := ⟨rm.val, Nat.lt_trans rm.isLt (Nat.lt_succ_self (n + 1))⟩
        have hrm_succ : rm.succ = r₂ := Fin.ext (by simp [rm]; omega)
        have hsw := det_swap_adj A rm
        rw [hrm_succ] at hsw
        have hz : det (swapRows rm0 r₂ A) = 0 := by
          apply det_eq_rows_zero_lt d (swapRows rm0 r₂ A) r₁ rm0
          · simp [rm0, rm]; omega
          · simp [rm0, rm]; omega
          · unfold swapRows
            have h1 : r₁ ≠ rm0 := fun h => by
              have := congrArg Fin.val h; simp [rm0, rm] at this; omega
            have h2 : r₁ ≠ r₂ := fun h => by
              have := congrArg Fin.val h; omega
            simp [h1, h2, heq]
        rw [hz] at hsw
        have hneg := congrArg Neg.neg hsw
        rw [fneg_zero, fneg_neg] at hneg
        exact hneg.symm

theorem det_eq_rows_zero {n : Nat} (A : Mat F n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂)
    (heq : A r₁ = A r₂) : det A = 0 := by
  by_cases hlt : r₁.val < r₂.val
  · exact det_eq_rows_zero_lt (r₂.val - r₁.val - 1) A r₁ r₂ hlt (by omega) heq
  · have hlt2 : r₂.val < r₁.val := by
      have hne_v : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
      omega
    exact det_eq_rows_zero_lt (r₁.val - r₂.val - 1) A r₂ r₁ hlt2 (by omega) heq.symm

theorem det_swap_rows {n : Nat} (A : Mat F n) (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) :
    det (swapRows r₁ r₂ A) = - det A := by
  apply det_bilinear_cancel A r₁ r₂ hne
  intro u
  apply det_eq_rows_zero _ r₁ r₂ hne
  unfold replaceRow
  simp [hne]

end DetDefAndProperties

section JordanElimAndMainDet

inductive ElemOp (F : Type) [CommField F] (n : Nat) : Type where
  | swap (i j : Fin n) (hij : i ≠ j)
  | addMul (i j : Fin n) (hij : i ≠ j) (c : F)
  | scale (i : Fin n) (c : F) (hc : c ≠ 0)

variable {F : Type} [CommField F]

def applyOp {n : Nat} (op : ElemOp F n) (A : Mat F n) : Mat F n :=
  match op with
  | .swap i j _ => swapRows i j A
  | .addMul i j _ c => replaceRow A i (fun col => A i col + c * A j col)
  | .scale i c _ => replaceRow A i (fun col => c * A i col)

def applyOps {n : Nat} : List (ElemOp F n) → Mat F n → Mat F n
  | [], A => A
  | op :: ops, A => applyOps ops (applyOp op A)

def opFactor {n : Nat} (op : ElemOp F n) : F :=
  match op with
  | .swap _ _ _ => -1
  | .addMul _ _ _ _ => 1
  | .scale _ c _ => c

def opsFactor {n : Nat} : List (ElemOp F n) → F
  | [] => 1
  | op :: ops => opsFactor ops * opFactor op

theorem opFactor_ne_zero {n : Nat} (op : ElemOp F n) : opFactor op ≠ 0 := by
  cases op with
  | swap _ _ _ => exact fneg_ne_zero fone_ne_zero
  | addMul _ _ _ _ => exact fone_ne_zero
  | scale _ _ hc => exact hc

theorem opsFactor_ne_zero {n : Nat} (ops : List (ElemOp F n)) : opsFactor ops ≠ 0 := by
  induction ops with
  | nil => exact fone_ne_zero
  | cons op ops ih => exact fmul_ne_zero ih (opFactor_ne_zero op)

theorem applyOps_append {n : Nat} (ops₁ ops₂ : List (ElemOp F n)) (A : Mat F n) :
    applyOps (ops₁ ++ ops₂) A = applyOps ops₂ (applyOps ops₁ A) := by
  induction ops₁ generalizing A with
  | nil => rfl
  | cons op ops₁ ih => exact ih (applyOp op A)

theorem det_applyOp {n : Nat} (op : ElemOp F n) (A : Mat F n) :
    det (applyOp op A) = opFactor op * det A := by
  cases op with
  | swap i j hij =>
    unfold applyOp opFactor
    rw [det_swap_rows A i j hij, fneg_mul, fone_mul]
  | addMul i j hij c =>
    unfold applyOp opFactor
    have heq : replaceRow A i (fun col => A i col + c * A j col) =
        replaceRow (replaceRow A i (A i)) i (fun col => A i col + c * A j col) :=
      (replaceRow_idem A i (A i) _).symm
    rw [det_row_add, det_row_smul]
    have h1 : replaceRow A i (A i) = A := replaceRow_same A i
    have hz : det (replaceRow A i (A j)) = 0 := by
      apply det_eq_rows_zero _ i j hij
      unfold replaceRow
      simp [hij.symm]
    rw [h1, hz, fmul_zero, fadd_zero, fone_mul]
  | scale i c hc =>
    unfold applyOp opFactor
    rw [det_row_smul, replaceRow_same]

theorem det_applyOps {n : Nat} (ops : List (ElemOp F n)) (A : Mat F n) :
    det (applyOps ops A) = opsFactor ops * det A := by
  induction ops generalizing A with
  | nil => unfold applyOps opsFactor; rw [fone_mul]
  | cons op ops ih =>
    unfold applyOps opsFactor
    rw [ih (applyOp op A), det_applyOp, fmul_assoc]

theorem applyOp_matMul {n : Nat} (op : ElemOp F n) (A B : Mat F n) :
    applyOp op (matMul n A B) = matMul n (applyOp op A) B := by
  cases op with
  | swap r₁ r₂ hij =>
    funext i col
    unfold applyOp swapRows matMul
    by_cases hi1 : i = r₁
    · simp [hi1]
    · by_cases hi2 : i = r₂
      · simp [hi2, hij.symm]
      · simp [hi1, hi2]
  | addMul i₀ j₀ hij c =>
    funext i col
    unfold applyOp replaceRow matMul
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      have hfn : (fun k : Fin n => (A i k + c * A j₀ k) * B k col) =
          (fun k : Fin n => A i k * B k col + c * (A j₀ k * B k col)) := by
        funext k
        rw [fright_distrib, fmul_assoc]
      rw [hfn, finSum_add, finSum_smul_left]
    · simp [hi]
  | scale i₀ c hc =>
    funext i col
    unfold applyOp replaceRow matMul
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      have hfn : (fun k : Fin n => (c * A i k) * B k col) =
          (fun k : Fin n => c * (A i k * B k col)) := by
        funext k; exact fmul_assoc _ _ _
      rw [hfn, finSum_smul_left]
    · simp [hi]

theorem applyOps_matMul {n : Nat} (ops : List (ElemOp F n)) (A B : Mat F n) :
    applyOps ops (matMul n A B) = matMul n (applyOps ops A) B := by
  induction ops generalizing A with
  | nil => rfl
  | cons op ops ih =>
    unfold applyOps
    rw [applyOp_matMul, ih]

def elemMat {n : Nat} (op : ElemOp F n) : Mat F n :=
  applyOp op (idMat F n)

theorem applyOps_eq_matMul_elem {n : Nat} (ops : List (ElemOp F n)) (A : Mat F n) :
    applyOps ops A = matMul n (applyOps ops (idMat F n)) A := by
  rw [← applyOps_matMul ops (idMat F n) A, matMul_id_left]

-- Find a nonzero index in a vector `Fin n → F`
def findNonzeroAux : (k : Nat) → {n : Nat} → (k ≤ n) → (Fin n → F) → Option (Fin n)
  | 0, _, _, _ => none
  | k + 1, _, hk, v =>
    if v ⟨k, hk⟩ == 0 then findNonzeroAux k (Nat.le_of_lt hk) v
    else some ⟨k, hk⟩

theorem findNonzeroAux_none :
    ∀ (k : Nat) {n : Nat} (hk : k ≤ n) (v : Fin n → F),
      findNonzeroAux k hk v = none → ∀ j : Fin n, j.val < k → v j = 0
  | 0, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, n, hk, v, hnone, j, hj => by
    unfold findNonzeroAux at hnone
    by_cases hv : (v ⟨k, hk⟩ == 0) = true
    · simp only [hv, ite_true] at hnone
      by_cases hjk : j.val = k
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
        rw [hj_eq]
        exact beq_iff_eq.mp hv
      · have hj_lt : j.val < k := by omega
        exact findNonzeroAux_none k (Nat.le_of_lt hk) v hnone j hj_lt
    · have hvf : (v ⟨k, hk⟩ == 0) = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ite_false] at hnone
      cases hnone

theorem findNonzeroAux_some :
    ∀ (k : Nat) {n : Nat} (hk : k ≤ n) (v : Fin n → F) (q : Fin n),
      findNonzeroAux k hk v = some q → v q ≠ 0
  | 0, _, _, _, _, h => by cases h
  | k + 1, n, hk, v, q, hsome => by
    unfold findNonzeroAux at hsome
    by_cases hv : (v ⟨k, hk⟩ == 0) = true
    · simp only [hv, ite_true] at hsome
      exact findNonzeroAux_some k (Nat.le_of_lt hk) v q hsome
    · have hvf : (v ⟨k, hk⟩ == 0) = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ite_false] at hsome
      cases hsome
      intro h0
      exact hv (beq_iff_eq.mpr h0)

def clearColOps (k : Nat) {n : Nat} (hk : k ≤ n) (rFin q : Fin n) (M : Mat F n) :
    List (ElemOp F n) :=
  match k with
  | 0 => []
  | k + 1 =>
    let iFin : Fin n := ⟨k, hk⟩
    if h : iFin = rFin then clearColOps k (Nat.le_of_lt hk) rFin q M
    else ElemOp.addMul iFin rFin h (-(M iFin q)) :: clearColOps k (Nat.le_of_lt hk) rFin q M

theorem clearColOps_congr (k : Nat) {n : Nat} (hk : k ≤ n) (rFin q : Fin n) (M₁ M₂ : Mat F n)
    (heq : ∀ a : Fin n, a.val < k → M₁ a q = M₂ a q) :
    clearColOps k hk rFin q M₁ = clearColOps k hk rFin q M₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold clearColOps
    by_cases h : (⟨k, hk⟩ : Fin n) = rFin
    · simp only [h, dite_true]
      exact ih (Nat.le_of_lt hk) (fun a ha => heq a (Nat.lt_succ_of_lt ha))
    · simp only [h, dite_false]
      have ha : M₁ ⟨k, hk⟩ q = M₂ ⟨k, hk⟩ q := heq ⟨k, hk⟩ (Nat.lt_succ_self k)
      rw [ha, ih (Nat.le_of_lt hk) (fun a ha' => heq a (Nat.lt_succ_of_lt ha'))]

theorem applyOps_clearColOps (k : Nat) {n : Nat} (hk : k ≤ n) (rFin q : Fin n) (M : Mat F n) :
    ∀ i col : Fin n,
      applyOps (clearColOps k hk rFin q M) M i col =
        if i.val < k ∧ i ≠ rFin then M i col + (-(M i q)) * M rFin col else M i col := by
  induction k generalizing M with
  | zero =>
    intro i col
    change M i col = if i.val < 0 ∧ i ≠ rFin then M i col + (-(M i q)) * M rFin col else M i col
    simp [Nat.not_lt_zero]
  | succ k ih =>
    intro i col
    let iFin : Fin n := ⟨k, hk⟩
    have hc_eq : clearColOps (k + 1) hk rFin q M =
        if h : iFin = rFin then clearColOps k (Nat.le_of_lt hk) rFin q M
        else ElemOp.addMul iFin rFin h (-(M iFin q)) :: clearColOps k (Nat.le_of_lt hk) rFin q M := rfl
    by_cases h : iFin = rFin
    · have hpos : clearColOps (k + 1) hk rFin q M = clearColOps k (Nat.le_of_lt hk) rFin q M := by
        rw [hc_eq]; simp only [h, dite_true]
      rw [hpos, ih (Nat.le_of_lt hk) M i col]
      by_cases hi1 : i.val < k ∧ i ≠ rFin
      · have hi2 : i.val < k + 1 ∧ i ≠ rFin := ⟨Nat.lt_succ_of_lt hi1.1, hi1.2⟩
        simp [hi1, hi2]
      · have hi2 : ¬ (i.val < k + 1 ∧ i ≠ rFin) := by
          intro h2; apply hi1; refine ⟨?_, h2.2⟩
          have hne_k : i.val ≠ k := fun heq => h2.2 ((Fin.ext heq).trans h)
          omega
        simp [hi1, hi2]
    · have hneg : clearColOps (k + 1) hk rFin q M =
          ElemOp.addMul iFin rFin h (-(M iFin q)) :: clearColOps k (Nat.le_of_lt hk) rFin q M := by
        rw [hc_eq]; simp only [h, dite_false]
      rw [hneg]
      unfold applyOps
      let M' := applyOp (ElemOp.addMul iFin rFin h (-(M iFin q))) M
      have hM' : ∀ a b : Fin n, M' a b = if a = iFin then M iFin b + (-(M iFin q)) * M rFin b else M a b := by
        intro a b
        unfold M' applyOp replaceRow
        by_cases ha : a = iFin
        · subst ha; simp
        · simp [ha]
      have hcongr : clearColOps k (Nat.le_of_lt hk) rFin q M = clearColOps k (Nat.le_of_lt hk) rFin q M' := by
        apply clearColOps_congr k (Nat.le_of_lt hk) rFin q M M'
        intro a ha
        have hne : a ≠ iFin := fun heq => Nat.ne_of_lt ha (congrArg Fin.val heq)
        exact (hM' a q).symm ▸ (by simp [hne])
      have hM'r : M' rFin = M rFin := by
        funext b; rw [hM' rFin b]; have hr_ne : rFin ≠ iFin := fun heq => h heq.symm; simp [hr_ne]
      rw [hcongr, ih (Nat.le_of_lt hk) M' i col, hM'r]
      by_cases hik : i.val < k
      · have hi_ne : i ≠ iFin := fun heq => Nat.ne_of_lt hik (congrArg Fin.val heq)
        have hm'i : M' i col = M i col := by rw [hM' i col]; simp [hi_ne]
        have hm'iq : M' i q = M i q := by rw [hM' i q]; simp [hi_ne]
        by_cases hir : i ≠ rFin
        · have h1 : i.val < k ∧ i ≠ rFin := ⟨hik, hir⟩
          have h2 : i.val < k + 1 ∧ i ≠ rFin := ⟨Nat.lt_succ_of_lt hik, hir⟩
          simp [h1, h2, hm'i, hm'iq]
        · simp [hir, hm'i]
      · by_cases hik_eq : i.val = k
        · have hi_eq : i = iFin := Fin.ext hik_eq
          rw [hi_eq]
          have h1' : ¬ (iFin.val < k) := by show ¬ (k < k); omega
          have h2 : iFin.val < k + 1 ∧ iFin ≠ rFin := ⟨Nat.lt_succ_self k, h⟩
          simp [h1', h2, hM' iFin col]
        · have h1 : ¬ (i.val < k ∧ i ≠ rFin) := fun h' => hik h'.1
          have h2 : ¬ (i.val < k + 1 ∧ i ≠ rFin) := fun h' => by omega
          have hi_ne : i ≠ iFin := fun heq => hik_eq (congrArg Fin.val heq)
          simp [h1, h2, hM' i col, hi_ne]

theorem jordanRows (n : Nat) (A : Mat F n) :
    ∀ (r : Nat), r ≤ n →
      ∃ ops : List (ElemOp F n),
        let M := applyOps ops A
        (∃ i : Fin n, ∀ j : Fin n, M i j = 0) ∨
        (∃ p : Fin r → Fin n,
          (∀ a b : Fin r, a ≠ b → p a ≠ p b) ∧
          (∀ (i : Fin n) (a : Fin r), M i (p a) = if i.val == a.val then 1 else 0))
  | 0, _ => ⟨[], Or.inr ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩⟩
  | r + 1, hr => by
    rcases jordanRows n A r (Nat.le_of_lt hr) with ⟨ops₀, hzero | ⟨p, hp_inj, hp_col⟩⟩
    · exact ⟨ops₀, Or.inl hzero⟩
    · let M := applyOps ops₀ A
      let rFin : Fin n := ⟨r, hr⟩
      cases hnz : findNonzeroAux n (Nat.le_refl n) (M rFin) with
      | none =>
        refine ⟨ops₀, Or.inl ⟨rFin, fun j => ?_⟩⟩
        exact findNonzeroAux_none n (Nat.le_refl n) (M rFin) hnz j j.isLt
      | some q =>
        have hMq : M rFin q ≠ 0 := findNonzeroAux_some n (Nat.le_refl n) (M rFin) q hnz
        have hq_new : ∀ a : Fin r, p a ≠ q := by
          intro a heq
          have hz : M rFin (p a) = 0 := by
            change applyOps ops₀ A rFin (p a) = 0
            rw [hp_col rFin a]
            have hne : (rFin.val == a.val) = false := beq_false_of_ne (by show r ≠ a.val; omega)
            simp [hne]
          rw [heq] at hz
          exact hMq hz
        let c₀ := finv (M rFin q)
        have hc₀ : c₀ ≠ 0 := finv_ne_zero hMq
        let op1 := ElemOp.scale rFin c₀ hc₀
        let M₁ := applyOp op1 M
        have hM₁_def : ∀ i col : Fin n,
            M₁ i col = if i = rFin then c₀ * M rFin col else M i col := by
          intro i col
          unfold M₁ applyOp op1 replaceRow
          by_cases hir : i = rFin
          · subst hir; simp
          · simp [hir]
        have hM₁q : M₁ rFin q = 1 := by
          rw [hM₁_def rFin q]; simp [c₀, finv_mul_cancel hMq]
        have hM₁_old : ∀ (i : Fin n) (a : Fin r), M₁ i (p a) = if i.val == a.val then 1 else 0 := by
          intro i a
          rw [hM₁_def i (p a)]
          by_cases hir : i = rFin
          · rw [hir]
            have h0 : M rFin (p a) = 0 := by
              change applyOps ops₀ A rFin (p a) = 0
              rw [hp_col rFin a]
              have hne : (rFin.val == a.val) = false := beq_false_of_ne (by show r ≠ a.val; omega)
              simp [hne]
            simp only [ite_true, h0, fmul_zero]
            have hne : (rFin.val == a.val) = false := beq_false_of_ne (by show r ≠ a.val; omega)
            simp [hne]
          · simp only [hir, ite_false]
            exact hp_col i a
        let cops := clearColOps n (Nat.le_refl n) rFin q M₁
        let M₂ := applyOps cops M₁
        have hM₂_def : ∀ i col : Fin n,
            M₂ i col = if i ≠ rFin then M₁ i col + (-(M₁ i q)) * M₁ rFin col else M₁ i col := by
          intro i col
          change applyOps (clearColOps n (Nat.le_refl n) rFin q M₁) M₁ i col = _
          rw [applyOps_clearColOps n (Nat.le_refl n) rFin q M₁ i col]
          simp [i.isLt]
        refine ⟨ops₀ ++ (op1 :: cops), Or.inr ?_⟩
        let p' : Fin (r + 1) → Fin n := fun a =>
          if h : a.val < r then p ⟨a.val, h⟩ else q
        refine ⟨p', ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.val < r <;> by_cases hb : b.val < r
          · simp only [p', ha, hb, dite_true]
            apply hp_inj
            intro heq
            apply hab
            apply Fin.ext
            exact congrArg (Fin.val (n := r)) heq
          · simp only [p', ha, hb, dite_true, dite_false]
            exact hq_new ⟨a.val, ha⟩
          · simp only [p', ha, hb, dite_false, dite_true]
            exact (hq_new ⟨b.val, hb⟩).symm
          · exfalso; apply hab; apply Fin.ext; omega
        · intro i a
          change applyOps (ops₀ ++ (op1 :: cops)) A i (p' a) = _
          rw [applyOps_append]
          change M₂ i (p' a) = _
          by_cases ha : a.val < r
          · simp only [p', ha, dite_true]
            rw [hM₂_def i (p ⟨a.val, ha⟩)]
            by_cases hir : i = rFin
            · simp [hir, hM₁_old]
            · simp only [hir, ne_eq, not_false_eq_true, ite_true]
              have hrpa : M₁ rFin (p ⟨a.val, ha⟩) = 0 := by
                rw [hM₁_old rFin ⟨a.val, ha⟩]
                have hne : (rFin.val == a.val) = false := beq_false_of_ne (by show r ≠ a.val; omega)
                simp [hne]
              rw [hrpa, fmul_zero, fadd_zero, hM₁_old i ⟨a.val, ha⟩]
          · have ha_eq : a.val = r := by have := a.isLt; omega
            simp only [p', ha, dite_false]
            rw [hM₂_def i q]
            by_cases hir : i = rFin
            · rw [hir]
              simp only [ne_eq, not_true_eq_false, ite_false, hM₁q]
              have heq : (rFin.val == a.val) = true := beq_iff_eq.mpr (by show r = a.val; omega)
              simp [heq]
            · simp only [hir, ne_eq, not_false_eq_true, ite_true, hM₁q, fmul_one, fadd_neg_cancel]
              have hne_val : i.val ≠ r := fun he => hir (Fin.ext he)
              have hne : (i.val == a.val) = false := beq_false_of_ne (by omega)
              simp [hne]

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (finList n).map Fin.castSucc

theorem mem_finList (n : Nat) : ∀ x : Fin n, x ∈ finList n := by
  induction n with
  | zero => intro x; exact Fin.elim0 x
  | succ n ih =>
    intro x
    unfold finList
    by_cases hx : x.val = n
    · have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hx
      rw [hxeq]
      exact List.Mem.head _
    · have hlt : x.val < n := by omega
      right
      apply List.mem_map.mpr
      refine ⟨⟨x.val, hlt⟩, ih _, Fin.ext rfl⟩

theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj f hinj t (List.nodup_cons.mp hnd).2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    exact (List.nodup_cons.mp hnd).1 ((hinj b a hfab) ▸ hb)

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    unfold finList
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
      exact Nat.ne_of_lt y.isLt (congrArg Fin.val hy)
    · exact nodup_map_inj Fin.castSucc
        (fun a b hab => by
          apply Fin.ext
          have hval := congrArg (Fin.val (n := n + 1)) hab
          exact hval)
        (finList n) ih

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finList; simp [ih]

theorem fin_inj_surj (n : Nat) (p : Fin n → Fin n) (hp : ∀ a b, a ≠ b → p a ≠ p b)
    (y : Fin n) : ∃ x : Fin n, p x = y := by
  by_cases hex : ∃ x : Fin n, p x = y
  · exact hex
  · exfalso
    let L := (finList n).map p
    let U := (finList n).filter (fun z => !(z == y))
    have hndL : L.Nodup := by
      have hinj : ∀ a b, p a = p b → a = b := by
        intro a b hab
        by_cases hne : a = b
        · exact hne
        · exact absurd hab (hp a b hne)
      have hnd_map : ∀ (l : List (Fin n)), l.Nodup → (l.map p).Nodup := by
        intro l hnd
        induction l with
        | nil => exact List.nodup_nil
        | cons a t iht =>
          rw [List.map_cons]
          refine List.nodup_cons.mpr ⟨?_, iht (List.nodup_cons.mp hnd).2⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
          exact (List.nodup_cons.mp hnd).1 ((hinj b a hfab) ▸ hb)
      exact hnd_map (finList n) (nodup_finList n)
    have hsub : ∀ z, z ∈ L → z ∈ U := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨x, _, hxz⟩
      apply List.mem_filter.mpr
      refine ⟨mem_finList n z, ?_⟩
      have hzy : z ≠ y := fun heq => hex ⟨x, hxz.trans heq⟩
      simp [beq_false_of_ne hzy]
    have hle := list_nodup_subset_length L U hndL hsub
    have hlenL : L.length = n := by simp [L, length_finList]
    have hlenU : U.length + 1 = (finList n).length :=
      length_filter_ne y (finList n) (nodup_finList n) (mem_finList n y)
    rw [length_finList] at hlenU
    omega

theorem sortPivotRows (n : Nat) (A : Mat F n) :
    ∀ (k : Nat), k ≤ n → ∀ (p : Fin n → Fin n),
      (∀ a b, a ≠ b → p a ≠ p b) →
      (∀ i j : Fin n, A i (p j) = if i = j then 1 else 0) →
      (∀ i : Fin n, i.val < k → p i = i) →
      ∃ ops : List (ElemOp F n),
        ∃ p' : Fin n → Fin n,
          (∀ a b, a ≠ b → p' a ≠ p' b) ∧
          (∀ i j : Fin n, applyOps ops A i (p' j) = if i = j then 1 else 0) ∧
          (∀ i : Fin n, p' i = i) := by
  intro k
  induction hrem : n - k generalizing k A with
  | zero =>
    intro hk p hp_inj hp_col hp_fix
    refine ⟨[], p, hp_inj, hp_col, fun i => hp_fix i (by have := i.isLt; omega)⟩
  | succ rem ih =>
    intro hk p hp_inj hp_col hp_fix
    have hk_lt : k < n := by omega
    let kFin : Fin n := ⟨k, hk_lt⟩
    rcases fin_inj_surj n p hp_inj kFin with ⟨j, hjk⟩
    by_cases heq : j = kFin
    · have hp_fix' : ∀ i : Fin n, i.val < k + 1 → p i = i := by
        intro i hi
        by_cases hik : i.val = k
        · have hik_eq : i = kFin := Fin.ext hik
          rw [hik_eq, ← heq, hjk, heq]
        · exact hp_fix i (by omega)
      exact ih (A := A) (k + 1) (by omega) hk_lt p hp_inj hp_col hp_fix'
    · have hj_ge : k ≤ j.val := by
        by_cases hlt : j.val < k
        · exfalso
          have := hp_fix j hlt
          rw [hjk] at this
          exact heq this.symm
        · omega
      have hkj : kFin ≠ j := fun h => heq h.symm
      let op := ElemOp.swap (F := F) kFin j hkj
      let A' := applyOp op A
      let p' : Fin n → Fin n := fun x => if x = kFin then p j else if x = j then p kFin else p x
      have hp'_inj : ∀ a b, a ≠ b → p' a ≠ p' b := by
        intro a b hab heqp
        dsimp only [p'] at heqp
        by_cases ha1 : a = kFin <;> by_cases hb1 : b = kFin
        · exact hab (ha1.trans hb1.symm)
        · by_cases hb2 : b = j
          · simp only [ha1, hb2, heq, ite_true, ite_false] at heqp
            exact hp_inj j kFin heq heqp
          · simp only [ha1, hb1, hb2, ite_true, ite_false] at heqp
            exact hp_inj j b (fun h => hb2 h.symm) heqp
        · by_cases ha2 : a = j
          · simp only [hb1, ha2, heq, ite_true, ite_false] at heqp
            exact hp_inj kFin j hkj heqp
          · simp only [ha1, hb1, ha2, ite_true, ite_false] at heqp
            exact hp_inj a j (fun h => ha2 h) heqp
        · by_cases ha2 : a = j <;> by_cases hb2 : b = j
          · exact hab (ha2.trans hb2.symm)
          · simp only [hb1, ha2, hb2, heq, ite_true, ite_false] at heqp
            exact hp_inj kFin b (fun h => hb1 h.symm) heqp
          · simp only [ha1, ha2, hb2, heq, ite_true, ite_false] at heqp
            exact hp_inj a kFin ha1 heqp
          · simp only [ha1, hb1, ha2, hb2, ite_false] at heqp
            exact hp_inj a b hab heqp
      have hp'_col : ∀ i x : Fin n, A' i (p' x) = if i = x then 1 else 0 := by
        intro i x
        change swapRows kFin j A i (p' x) = _
        unfold swapRows
        dsimp only [p']
        by_cases hi1 : i = kFin
        · rw [hi1]; simp only [ite_true]
          by_cases hx1 : x = kFin
          · rw [hx1]; simp only [ite_true]; rw [hp_col j j]; simp
          · by_cases hx2 : x = j
            · rw [hx2]; simp only [heq, ite_true, ite_false]; rw [hp_col j kFin]; simp [heq, hkj]
            · simp only [hx1, hx2, ite_false]; rw [hp_col j x]; simp [show j ≠ x from fun h => hx2 h.symm, show kFin ≠ x from fun h => hx1 h.symm]
        · by_cases hi2 : i = j
          · rw [hi2]; simp only [heq, ite_true, ite_false]
            by_cases hx1 : x = kFin
            · rw [hx1]; simp only [ite_true]; rw [hp_col kFin j]; simp [heq, hkj]
            · by_cases hx2 : x = j
              · rw [hx2]; simp only [heq, ite_true, ite_false]; rw [hp_col kFin kFin]; simp
              · simp only [hx1, hx2, ite_false]; rw [hp_col kFin x]; simp [show kFin ≠ x from fun h => hx1 h.symm, show j ≠ x from fun h => hx2 h.symm]
          · simp only [hi1, hi2, ite_false]
            by_cases hx1 : x = kFin
            · rw [hx1]; simp only [ite_true]; rw [hp_col i j]; simp [hi2, hi1]
            · by_cases hx2 : x = j
              · rw [hx2]; simp only [heq, ite_true, ite_false]; rw [hp_col i kFin]; simp [hi1, hi2]
              · simp only [hx1, hx2, ite_false]; exact hp_col i x
      have hp'_fix : ∀ i : Fin n, i.val < k + 1 → p' i = i := by
        intro i hi
        by_cases hik : i.val = k
        · have hik_eq : i = kFin := Fin.ext hik
          rw [hik_eq]
          simp only [p', ite_true]
          exact hjk
        · have hi_lt : i.val < k := by omega
          have hi1 : i ≠ kFin := fun h => Nat.ne_of_lt hi_lt (congrArg Fin.val h)
          have hi2 : i ≠ j := fun h => by have := congrArg Fin.val h; omega
          simp only [p', hi1, hi2, ite_false]
          exact hp_fix i hi_lt
      rcases ih (A := A') (k + 1) (by omega) hk_lt p' hp'_inj hp'_col hp'_fix with ⟨ops_rest, p_fin, hp_fin_inj, hp_fin_col, hp_fin_fix⟩
      exact ⟨op :: ops_rest, p_fin, hp_fin_inj, hp_fin_col, hp_fin_fix⟩

theorem jordanElim (n : Nat) (A : Mat F n) :
    ∃ ops : List (ElemOp F n),
      applyOps ops A = idMat F n ∨
      (∃ i : Fin n, ∀ j : Fin n, applyOps ops A i j = 0) := by
  rcases jordanRows n A n (Nat.le_refl n) with ⟨ops₁, hzero | ⟨p, hp_inj, hp_col⟩⟩
  · exact ⟨ops₁, Or.inr hzero⟩
  · have hp_col' : ∀ i j : Fin n, applyOps ops₁ A i (p j) = if i = j then 1 else 0 := by
      intro i j
      rw [hp_col i j]
      by_cases hij : i = j
      · simp [hij]
      · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        simp [hij, hne]
    rcases sortPivotRows n (applyOps ops₁ A) 0 (Nat.zero_le n) p hp_inj hp_col'
        (fun i hi => absurd hi (Nat.not_lt_zero _)) with ⟨ops₂, p', _, hp'_col, hp'_fix⟩
    refine ⟨ops₁ ++ ops₂, Or.inl ?_⟩
    rw [applyOps_append]
    funext i j
    have h1 := hp'_col i j
    rw [hp'_fix j] at h1
    exact h1

theorem det_mul {n : Nat} (A B : Mat F n) : det (matMul n A B) = det A * det B := by
  rcases jordanElim n A with ⟨ops, h_id | ⟨i₀, h_zero⟩⟩
  · have h1 : applyOps ops (matMul n A B) = B := by
      rw [applyOps_matMul, h_id, matMul_id_left]
    have hdet1 := det_applyOps ops (matMul n A B)
    rw [h1] at hdet1
    have hdetA := det_applyOps ops A
    rw [h_id, det_id] at hdetA
    have hmul : opsFactor ops * det (matMul n A B) = opsFactor ops * (det A * det B) := by
      rw [← hdet1, ← fmul_assoc, ← hdetA, fone_mul]
    have hnz : opsFactor ops ≠ 0 := opsFactor_ne_zero ops
    have hcan := congrArg (fun t => finv (opsFactor ops) * t) hmul
    rwa [← fmul_assoc, finv_mul_cancel hnz, fone_mul, ← fmul_assoc, finv_mul_cancel hnz, fone_mul] at hcan
  · have hR_zero : det (applyOps ops A) = 0 := det_zero_row _ i₀ h_zero
    have hRB_zero : det (applyOps ops (matMul n A B)) = 0 := by
      rw [applyOps_matMul]
      apply det_zero_row _ i₀
      intro j
      unfold matMul
      have h0 : (fun k : Fin n => applyOps ops A i₀ k * B k j) = (fun _ => 0) := by
        funext k; rw [h_zero k, fzero_mul]
      rw [h0, finSum_zero_fn]
    have hdetA := det_applyOps ops A
    rw [hR_zero] at hdetA
    have hdetAB := det_applyOps ops (matMul n A B)
    rw [hRB_zero] at hdetAB
    have hnz := opsFactor_ne_zero ops
    have hA0 : det A = 0 := by
      cases fmul_eq_zero_iff.mp hdetA.symm with
      | inl h => exact absurd h hnz
      | inr h => exact h
    have hAB0 : det (matMul n A B) = 0 := by
      cases fmul_eq_zero_iff.mp hdetAB.symm with
      | inl h => exact absurd h hnz
      | inr h => exact h
    rw [hAB0, hA0, fzero_mul]

theorem det_matTranspose_elemMat {n : Nat} (op : ElemOp F n) :
    det (matTranspose n (elemMat op)) = det (elemMat op) := by
  have id_symm : ∀ a b : Fin n, idMat F n b a = idMat F n a b := by
    intro a b; unfold idMat
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := fun e => h e.symm; simp [h, h']
  cases op with
  | swap i j hij =>
    have hsym : matTranspose n (elemMat (ElemOp.swap (F := F) i j hij)) = elemMat (ElemOp.swap i j hij) := by
      funext a b
      unfold matTranspose elemMat applyOp swapRows idMat
      by_cases ha1 : a = i
      · rw [ha1]; simp only [ite_true]
        by_cases hb1 : b = i
        · rw [hb1]; simp
        · by_cases hb2 : b = j
          · rw [hb2]; simp [hij.symm]
          · simp [hb1, hb2, show j ≠ b from fun h => hb2 h.symm]
      · by_cases ha2 : a = j
        · rw [ha2]; simp only [hij.symm, ite_true, ite_false]
          by_cases hb1 : b = i
          · rw [hb1]; simp
          · by_cases hb2 : b = j
            · rw [hb2]; simp [hij.symm]
            · simp [hb1, hb2, show i ≠ b from fun h => hb1 h.symm]
        · simp only [ha1, ha2, ite_false]
          by_cases hb1 : b = i
          · rw [hb1]; simp [ha1, show j ≠ a from fun h => ha2 h.symm]
          · by_cases hb2 : b = j
            · rw [hb2]; simp [hij.symm, show i ≠ a from fun h => ha1 h.symm, ha2]
            · simp only [hb1, hb2, ite_false, show (b = a) ↔ (a = b) from ⟨Eq.symm, Eq.symm⟩]
    rw [hsym]
  | scale i c hc =>
    have hsym : matTranspose n (elemMat (ElemOp.scale (F := F) i c hc)) = elemMat (ElemOp.scale i c hc) := by
      funext a b
      unfold matTranspose elemMat applyOp replaceRow idMat
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha]; simp [hb, show i ≠ b from fun h => hb h.symm, fmul_zero]
      · rw [hb]; simp [ha, show i ≠ a from fun h => ha h.symm, fmul_zero]
      · simp only [ha, hb, ite_false, show (b = a) ↔ (a = b) from ⟨Eq.symm, Eq.symm⟩]
    rw [hsym]
  | addMul i j hij c =>
    have htr : matTranspose n (elemMat (ElemOp.addMul (F := F) i j hij c)) =
        elemMat (ElemOp.addMul j i hij.symm c) := by
      funext a b
      unfold matTranspose elemMat applyOp replaceRow idMat
      by_cases ha : a = j <;> by_cases hb : b = i
      · rw [ha, hb]; simp [hij, hij.symm, fzero_add, fmul_one]
      · rw [ha]; simp only [ite_true, hb, ite_false]
        by_cases hbj : b = j
        · rw [hbj]; simp only [ite_true, hij, ite_false, fmul_zero, fadd_zero]
        · simp [hbj, show j ≠ b from fun h => hbj h.symm, show i ≠ b from fun h => hb h.symm, fmul_zero, fadd_zero]
      · rw [hb]; simp only [ha, ite_false, ite_true]
        by_cases hai : a = i
        · rw [hai]; simp [hij.symm, fmul_zero, fadd_zero]
        · simp [hai, show i ≠ a from fun h => hai h.symm, show j ≠ a from fun h => ha h.symm, fmul_zero, fadd_zero]
      · simp only [ha, hb, ite_false]
        by_cases hai : a = i <;> by_cases hbj : b = j
        · rw [hai, hbj]; simp [hij, hij.symm]
        · rw [hai]; simp [hb, show i ≠ b from fun h => hb h.symm]
        · rw [hbj]; simp [ha, show j ≠ a from fun h => ha h.symm]
        · simp only [show (b = a) ↔ (a = b) from ⟨Eq.symm, Eq.symm⟩]
    rw [htr]
    unfold elemMat
    rw [det_applyOp, det_applyOp]
    rfl

theorem det_matTranspose_applyOps_id {n : Nat} (ops : List (ElemOp F n)) :
    det (matTranspose n (applyOps ops (idMat F n))) = det (applyOps ops (idMat F n)) := by
  induction ops with
  | nil => unfold applyOps; rw [matTranspose_id]
  | cons op ops ih =>
    unfold applyOps
    have hmul : applyOps ops (applyOp op (idMat F n)) =
        matMul n (applyOps ops (idMat F n)) (elemMat op) := by
      unfold elemMat
      rw [← applyOps_matMul ops (idMat F n) (applyOp op (idMat F n)), matMul_id_left]
    rw [hmul, matTranspose_matMul, det_mul, det_mul, ih, det_matTranspose_elemMat, fmul_comm]

theorem det_transpose {n : Nat} (A : Mat F n) : det (matTranspose n A) = det A := by
  rcases jordanElim n A with ⟨ops, h_id | ⟨i₀, h_zero⟩⟩
  · let P := applyOps ops (idMat F n)
    have hPA : matMul n P A = idMat F n := by
      rw [← applyOps_eq_matMul_elem, h_id]
    have hAPt : matMul n (matTranspose n A) (matTranspose n P) = idMat F n := by
      rw [← matTranspose_matMul, hPA, matTranspose_id]
    have hd1 : det P * det A = 1 := by
      rw [← det_mul, hPA, det_id]
    have hd2 : det (matTranspose n A) * det P = 1 := by
      rw [← det_matTranspose_applyOps_id ops]
      change det (matTranspose n A) * det (matTranspose n P) = 1
      rw [← det_mul, hAPt, det_id]
    have hP_nz : det P ≠ 0 := by
      intro h0
      rw [h0, fzero_mul] at hd1
      exact fzero_ne_one hd1
    have hEq : det (matTranspose n A) * det P = det A * det P := by
      rw [hd2, fmul_comm (det A) (det P), hd1]
    have hcan := congrArg (fun t => t * finv (det P)) hEq
    rwa [fmul_assoc, fmul_inv_cancel hP_nz, fmul_one, fmul_assoc, fmul_inv_cancel hP_nz, fmul_one] at hcan
  · have hA0 : det A = 0 := by
      have hd := det_applyOps ops A
      rw [det_zero_row _ i₀ h_zero] at hd
      cases fmul_eq_zero_iff.mp hd.symm with
      | inl h => exact absurd h (opsFactor_ne_zero ops)
      | inr h => exact h
    rcases jordanElim n (matTranspose n A) with ⟨ops2, h_id2 | ⟨i₁, h_zero2⟩⟩
    · let P2 := applyOps ops2 (idMat F n)
      have hP2At : matMul n P2 (matTranspose n A) = idMat F n := by
        rw [← applyOps_eq_matMul_elem, h_id2]
      have hAP2t : matMul n A (matTranspose n P2) = idMat F n := by
        change matMul n (matTranspose n (matTranspose n A)) (matTranspose n P2) = idMat F n
        rw [← matTranspose_matMul, hP2At, matTranspose_id]
      have hd1 : det A * det (matTranspose n P2) = 1 := by
        rw [← det_mul, hAP2t, det_id]
      rw [hA0, fzero_mul] at hd1
      exact absurd hd1 fzero_ne_one
    · have hAt0 : det (matTranspose n A) = 0 := by
        have hd := det_applyOps ops2 (matTranspose n A)
        rw [det_zero_row _ i₁ h_zero2] at hd
        cases fmul_eq_zero_iff.mp hd.symm with
        | inl h => exact absurd h (opsFactor_ne_zero ops2)
        | inr h => exact h
      rw [hA0, hAt0]

def fpow (x : F) : Nat → F
  | 0 => 1
  | k + 1 => x * fpow x k

theorem fpow_add (x : F) (a b : Nat) : fpow x (a + b) = fpow x a * fpow x b := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    change fpow x b = 1 * fpow x b
    rw [fone_mul]
  | succ a ih =>
    rw [Nat.succ_add]
    change x * fpow x (a + b) = (x * fpow x a) * fpow x b
    rw [ih, fmul_assoc]

theorem fpow_ne_zero {x : F} (hx : x ≠ 0) (k : Nat) : fpow x k ≠ 0 := by
  induction k with
  | zero => exact fone_ne_zero
  | succ k ih => exact fmul_ne_zero hx ih

theorem det_scalar_id (c : F) (n : Nat) :
    det (fun i j : Fin n => if i = j then c else 0) = fpow c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold det fpow
    have hfn : ∀ j : Fin (n + 1),
        signPow j.val * (if (0 : Fin (n + 1)) = j then c else 0) *
          det (minor (fun i j : Fin (n + 1) => if i = j then c else 0) j) =
        if j = 0 then c * fpow c n else 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hm : minor (fun i j : Fin (n + 1) => if i = j then c else 0) 0 =
            (fun i j : Fin n => if i = j then c else 0) := by
          funext a b
          unfold minor skipIdx
          have hnot : ¬ b.val < (0 : Fin (n + 1)).val := Nat.not_lt_zero _
          simp only [hnot, dite_false]
          by_cases hab : a = b
          · subst hab; simp
          · have habs : a.succ ≠ b.succ := fun heq => hab (Fin.ext (by
                have := congrArg Fin.val heq; simp at this; exact this))
            simp [hab, habs]
        have hv0 : (0 : Fin (n + 1)).val = 0 := rfl
        rw [hm, ih, hv0, signPow_zero, fone_mul]
        simp
      · have hne : (0 : Fin (n + 1)) ≠ j := fun h => hj h.symm
        simp [hj, hne, fmul_zero, fzero_mul]
    rw [finSum_congr hfn, finSum_ite_eq]

/-- **Universal Odd-Order Determinant Obstruction**:
    Over ANY field `F`, if `n = 2k + 1` is odd, `n ≠ 0` in `F`, and an order-`n` H-type
    matrix exists over `F`, then `n` MUST be a square in `F`. -/
theorem odd_htype_implies_square (n : Nat) (hodd : n % 2 = 1) (hn : natCastF (F := F) n ≠ 0)
    (H : Mat F n) (hH : IsHTypeMatrix F n H) :
    IsSquare F (natCastF (F := F) n) := by
  have hmul : matMul n H (matTranspose n H) = (fun i j => if i = j then natCastF n else 0) :=
    (isHType_iff_matMul_transpose n H).mp hH
  have hdet : det H * det H = fpow (natCastF (F := F) n) n := by
    have h1 := congrArg det hmul
    rw [det_mul, det_transpose, det_scalar_id] at h1
    exact h1
  let k := n / 2
  have hn_eq : n = k + (k + 1) := by omega
  have hpow_split : fpow (natCastF (F := F) n) n =
      fpow (natCastF (F := F) n) k * (natCastF n * fpow (natCastF (F := F) n) k) := by
    have h1 : fpow (natCastF (F := F) n) n = fpow (natCastF (F := F) n) (k + (k + 1)) :=
      congrArg (fpow (natCastF (F := F) n)) hn_eq
    rw [h1, fpow_add]
    rfl
  rw [hpow_split] at hdet
  -- det(H)^2 = fpow n k * (n * fpow n k) = (fpow n k)^2 * n
  let pk := fpow (natCastF (F := F) n) k
  have hpk_nz : pk ≠ 0 := fpow_ne_zero hn k
  let r := det H * finv pk
  refine ⟨r, ?_⟩
  have hrr : r * r = (det H * det H) * (finv pk * finv pk) := by
    calc (det H * finv pk) * (det H * finv pk)
        = det H * (finv pk * (det H * finv pk)) := fmul_assoc _ _ _
      _ = det H * ((finv pk * det H) * finv pk) := by rw [← fmul_assoc (finv pk) (det H) (finv pk)]
      _ = det H * ((det H * finv pk) * finv pk) := by rw [fmul_comm (finv pk) (det H)]
      _ = det H * (det H * (finv pk * finv pk)) := by rw [fmul_assoc (det H) (finv pk) (finv pk)]
      _ = (det H * det H) * (finv pk * finv pk) := (fmul_assoc _ _ _).symm
  rw [hrr, hdet]
  change (pk * (natCastF n * pk)) * (finv pk * finv pk) = natCastF n
  calc (pk * (natCastF n * pk)) * (finv pk * finv pk)
      = ((natCastF n * pk) * pk) * (finv pk * finv pk) := by rw [fmul_comm pk (natCastF n * pk)]
    _ = (natCastF n * (pk * pk)) * (finv pk * finv pk) := by rw [fmul_assoc (natCastF n) pk pk]
    _ = natCastF n * ((pk * pk) * (finv pk * finv pk)) := fmul_assoc _ _ _
    _ = natCastF n * ((pk * finv pk) * (pk * finv pk)) := by
        have hpfinv : (pk * pk) * (finv pk * finv pk) = (pk * finv pk) * (pk * finv pk) := by
          calc (pk * pk) * (finv pk * finv pk)
              = pk * (pk * (finv pk * finv pk)) := fmul_assoc _ _ _
            _ = pk * ((pk * finv pk) * finv pk) := by rw [← fmul_assoc pk (finv pk) (finv pk)]
            _ = pk * (finv pk * (pk * finv pk)) := by rw [fmul_comm (pk * finv pk) (finv pk)]
            _ = (pk * finv pk) * (pk * finv pk) := (fmul_assoc _ _ _).symm
        rw [hpfinv]
    _ = natCastF n * (1 * 1) := by rw [fmul_inv_cancel hpk_nz]
    _ = natCastF n := by rw [fmul_one, fmul_one]

end JordanElimAndMainDet

end DeterminantObstruction

section Char2AndHartleyClassification

open CommFieldLemmas

section Char2General

variable {F : Type} [CommField F]

theorem natCastF_two_mul_char2 (h2 : (2 : F) = 0) (k : Nat) :
    natCastF (F := F) (2 * k) = 0 := by
  have h2c : natCastF (F := F) 2 = (2 : F) := by rw [ftwo_eq, natCastF_succ, natCastF_one]
  rw [natCastF_mul, h2c, h2, fzero_mul]

theorem natCastF_odd_char2 (h2 : (2 : F) = 0) (k : Nat) :
    natCastF (F := F) (2 * k + 1) = 1 := by
  rw [natCastF_add, natCastF_two_mul_char2 h2 k, natCastF_one, fzero_add]

theorem fadd_self_char2 (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  rw [← ftwo_mul, h2, fzero_mul]

theorem fneg_eq_self_char2 (h2 : (2 : F) = 0) (x : F) : -x = x :=
  fneg_eq_of_add_eq_zero (fadd_self_char2 h2 x)

/-- Over ANY characteristic-2 field, every even order admits `J_n` as a nowhere-zero H-type matrix. -/
theorem char2_even_all_ones (h2 : (2 : F) = 0) (m : Nat) :
    IsHTypeMatrix F (2 * m) (allOnesMat F (2 * m)) ∧
    IsNowhereZero F (2 * m) (allOnesMat F (2 * m)) :=
  char_divides_n_all_ones (2 * m) (natCastF_two_mul_char2 h2 m)

/-- Over ANY characteristic-2 field, `I_n` is an H-type matrix (with zeros for `n ≥ 2`) for every odd `n`. -/
theorem char2_odd_id (h2 : (2 : F) = 0) (n : Nat) (hodd : n % 2 = 1) :
    IsHTypeMatrix F n (idMat F n) := by
  have hn_eq : n = 2 * (n / 2) + 1 := by omega
  have hn1 : natCastF (F := F) n = 1 := by
    rw [hn_eq, natCastF_odd_char2 h2 (n / 2)]
  exact idMat_isHType n hn1

def char2Householder (F : Type) [CommField F] (n : Nat) (u : Fin n → F) : Mat F n :=
  fun i j => (if i = j then 1 else 0) + u i * u j

theorem char2Householder_isHType (h2 : (2 : F) = 0) (n : Nat) (hodd : n % 2 = 1)
    (u : Fin n → F) (huu : dot n u u = 0) :
    IsHTypeMatrix F n (char2Householder F n u) := by
  have hn_eq : n = 2 * (n / 2) + 1 := by omega
  have hn1 : natCastF (F := F) n = 1 := by rw [hn_eq, natCastF_odd_char2 h2 (n / 2)]
  intro i j
  have dot_add_right : ∀ a b c : Fin n → F,
      dot n a (fun k => b k + c k) = dot n a b + dot n a c := by
    intro a b c; rw [dot_comm, dot_add_left, dot_comm n a b, dot_comm n a c]
  change dot n (fun k => (if i = k then (1 : F) else 0) + u i * u k)
               (fun k => (if j = k then (1 : F) else 0) + u j * u k) =
         if i = j then natCastF n else 0
  have hL : (fun k : Fin n => (if i = k then (1 : F) else 0) + u i * u k) =
      (fun k => (if k = i then 1 else 0) + u i * u k) := by
    funext k; by_cases h : k = i
    · subst h; simp
    · simp [h, show i ≠ k from fun e => h e.symm]
  have hR : (fun k : Fin n => (if j = k then (1 : F) else 0) + u j * u k) =
      (fun k => (if k = j then 1 else 0) + u j * u k) := by
    funext k; by_cases h : k = j
    · subst h; simp
    · simp [h, show j ≠ k from fun e => h e.symm]
  rw [hL, hR, dot_add_left, dot_add_right, dot_add_right,
      dot_ite_left, dot_ite_left, dot_ite_right, dot_smul_left, dot_smul_right, huu,
      fmul_zero, fmul_zero, fadd_zero]
  have h2_term : (1 : F) * (u j * u i) + (u i * u j) * 1 = 0 := by
    rw [fone_mul, fmul_one, fmul_comm (u j) (u i), fadd_self_char2 h2]
  have h3 : ((if i = j then (1 : F) else 0) + (1 : F) * (u j * u i)) + (u i * u j) * 1 =
      (if i = j then 1 else 0) + ((1 : F) * (u j * u i) + (u i * u j) * 1) := fadd_assoc _ _ _
  rw [fone_mul, h3, h2_term, fadd_zero, hn1]

/-- **Universal Odd-Order Nowhere-Zero Existence over ALL Characteristic-2 Fields of Size > 4**:
    Whenever `F` has char 2 and `∃ α, α ≠ 0 ∧ α ≠ 1 ∧ α^2 + α + 1 ≠ 0` (i.e. `|F| > 4`,
    covering every `GF(2^k)` for `k ≥ 3`), every odd `n ≥ 3` has a nowhere-zero H-type matrix! -/
theorem char2_gt4_nowhere_zero (h2 : (2 : F) = 0)
    (α : F) (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hα_gf4 : α * α + α + 1 ≠ 0)
    (k : Nat) :
    ∃ H : Mat F (2 * k + 3),
      IsHTypeMatrix F (2 * k + 3) H ∧ IsNowhereZero F (2 * k + 3) H := by
  let m := 2 * k + 1
  let u : Fin (2 * k + 3) → F := fun i =>
    if i.val < m then α else if i.val = m then α * α else α + α * α
  have huu : dot (2 * k + 3) u u = 0 := by
    unfold dot
    have hsplit : finSum (2 * k + 3) (fun i => u i * u i) =
        finSum (m + 2) (fun i => u i * u i) := rfl
    rw [hsplit, finSum_split_add m 2]
    have hleft : finSum m (fun i : Fin m =>
        u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m 2)⟩ *
        u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m 2)⟩) = α * α := by
      have hfn : (fun i : Fin m =>
          u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m 2)⟩ *
          u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m 2)⟩) =
          (fun _ : Fin m => α * α) := by
        funext i
        have hi : i.val < m := i.isLt
        simp [u, hi]
      rw [hfn, finSum_const, natCastF_odd_char2 h2 k, fone_mul]
    have hright : finSum 2 (fun j : Fin 2 =>
        u ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩ *
        u ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) =
        (α * α) * (α * α) + (α + α * α) * (α + α * α) := by
      change (0 + u ⟨m + 0, by omega⟩ * u ⟨m + 0, by omega⟩) +
          u ⟨m + 1, by omega⟩ * u ⟨m + 1, by omega⟩ = _
      have hu0 : u ⟨m + 0, by omega⟩ = α * α := by
        have heq : m + 0 = m := by omega
        simp [u, heq]
      have hu1 : u ⟨m + 1, by omega⟩ = α + α * α := by
        have hnot1 : ¬ (m + 1 < m) := by omega
        simp [u, hnot1]
      rw [hu0, hu1, fzero_add]
    have hsq_sum : (α + α * α) * (α + α * α) = α * α + (α * α) * (α * α) := by
      rw [fright_distrib, fleft_distrib, fleft_distrib, fmul_comm (α * α) α,
          fadd_assoc (α * α) (α * (α * α)) (α * (α * α) + (α * α) * (α * α)),
          ← fadd_assoc (α * (α * α)) (α * (α * α)) ((α * α) * (α * α)),
          fadd_self_char2 h2, fzero_add]
    rw [hleft, hright, hsq_sum,
        fadd_comm ((α * α) * (α * α)) (α * α + (α * α) * (α * α)),
        fadd_assoc (α * α) ((α * α) * (α * α)) ((α * α) * (α * α)),
        fadd_self_char2 h2, fadd_zero, fadd_self_char2 h2]
  have hu_nz : ∀ i : Fin (2 * k + 3), u i ≠ 0 := by
    intro i
    dsimp only [u]
    by_cases h1 : i.val < m
    · simp [h1, hα0]
    · by_cases h2' : i.val = m
      · simp [h2', fmul_ne_zero hα0 hα0]
      · simp only [h1, h2', ite_false]
        intro h0
        have hαm : α = α * α := by
          have := fneg_eq_of_add_eq_zero h0
          rwa [fneg_eq_self_char2 h2] at this
        have hsub : α * (1 + α) = 0 := by
          rw [fleft_distrib, fmul_one, ← hαm, fadd_self_char2 h2]
        cases fmul_eq_zero_iff.mp hsub with
        | inl h => exact hα0 h
        | inr h =>
          have hneg : α = -1 := (fneg_eq_of_add_eq_zero h).symm
          rw [fneg_eq_self_char2 h2] at hneg
          exact hα1 hneg
  have hu_ne1 : ∀ i : Fin (2 * k + 3), u i ≠ 1 := by
    intro i
    dsimp only [u]
    by_cases h1 : i.val < m
    · simp [h1, hα1]
    · by_cases h2' : i.val = m
      · intro hsq1
        have hsq' : α * α = 1 := by
          have hnot : ¬ (m < m) := Nat.lt_irrefl m
          simpa [h2', hnot] using hsq1
        have h0 : (1 + α) * (1 + α) = 0 := by
          rw [fright_distrib, fleft_distrib, fleft_distrib, fone_mul, fone_mul, fmul_one,
              fadd_assoc 1 α (α + α * α), ← fadd_assoc α α (α * α), fadd_self_char2 h2,
              fzero_add, hsq', fadd_self_char2 h2]
        cases fmul_eq_zero_iff.mp h0 with
        | inl h | inr h =>
          have hneg := fneg_eq_of_add_eq_zero h
          rw [fneg_eq_self_char2 h2] at hneg
          exact hα1 hneg.symm
      · simp only [h1, h2', ite_false]
        intro h1'
        apply hα_gf4
        rw [fadd_comm (α * α) α, h1', fadd_self_char2 h2]
  refine ⟨char2Householder F (2 * k + 3) u, ?_, ?_⟩
  · exact char2Householder_isHType h2 (2 * k + 3) (by omega) u huu
  · intro i j
    unfold char2Householder
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      intro h0
      have hsq : u i * u i = 1 := by
        have := fneg_eq_of_add_eq_zero h0
        rw [fneg_eq_self_char2 h2] at this
        exact this.symm
      have h10 : (1 + u i) * (1 + u i) = 0 := by
        rw [fright_distrib, fleft_distrib, fleft_distrib, fone_mul, fone_mul, fmul_one,
            fadd_assoc 1 (u i) (u i + u i * u i), ← fadd_assoc (u i) (u i) (u i * u i),
            fadd_self_char2 h2, fzero_add, hsq, fadd_self_char2 h2]
      cases fmul_eq_zero_iff.mp h10 with
      | inl h | inr h =>
        have hneg := fneg_eq_of_add_eq_zero h
        rw [fneg_eq_self_char2 h2] at hneg
        exact hu_ne1 i hneg.symm
    · simp only [hij, ite_false, fzero_add]
      exact fmul_ne_zero (hu_nz i) (hu_nz j)

end Char2General

section ExplicitGF2AndGF4

inductive GF2 : Type where
  | z : GF2
  | o : GF2
  deriving DecidableEq, Repr

def gf2Add : GF2 → GF2 → GF2
  | .z, x => x
  | x, .z => x
  | .o, .o => .z

def gf2Mul : GF2 → GF2 → GF2
  | .o, x => x
  | x, .o => x
  | .z, _ => .z

instance : CommField GF2 where
  zero := GF2.z
  one := GF2.o
  add := gf2Add
  mul := gf2Mul
  neg := id
  inv := fun x => x
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_ne_one := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a; exact absurd rfl ha; rfl
  decEq := inferInstance

theorem gf2_odd_ge3_no_nowhere_zero (n : Nat) (hodd : n % 2 = 1) (hge : n ≥ 3) (H : Mat GF2 n) :
    ¬ (IsHTypeMatrix GF2 n H ∧ IsNowhereZero GF2 n H) := by
  rintro ⟨hH, hnz⟩
  have hall : ∀ i j : Fin n, H i j = GF2.o := by
    intro i j
    cases h : H i j
    · exact absurd h (hnz i j)
    · rfl
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  have hne : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
  have hdot := hH r0 r1
  simp only [hne, ite_false] at hdot
  have hdot1 : dot n (H r0) (H r1) = natCastF (F := GF2) n := by
    unfold dot
    have hfn : (fun k : Fin n => H r0 k * H r1 k) = (fun _ : Fin n => GF2.o) := by
      funext k; rw [hall r0 k, hall r1 k]; rfl
    have h1 : (GF2.o : GF2) = 1 := rfl
    rw [hfn, finSum_const, h1, fmul_one]
  have h2 : (2 : GF2) = 0 := rfl
  have hn_eq : n = 2 * (n / 2) + 1 := by omega
  have hn1 : natCastF (F := GF2) n = GF2.o := by
    rw [hn_eq, natCastF_odd_char2 h2 (n / 2)]; rfl
  rw [hdot1, hn1] at hdot
  cases hdot

inductive GF4 : Type where
  | z : GF4
  | o : GF4
  | w : GF4
  | w2 : GF4
  deriving DecidableEq, Repr

def gf4Add : GF4 → GF4 → GF4
  | .z, x => x
  | x, .z => x
  | .o, .o => .z
  | .w, .w => .z
  | .w2, .w2 => .z
  | .o, .w => .w2
  | .w, .o => .w2
  | .o, .w2 => .w
  | .w2, .o => .w
  | .w, .w2 => .o
  | .w2, .w => .o

def gf4Mul : GF4 → GF4 → GF4
  | .z, _ => .z
  | _, .z => .z
  | .o, x => x
  | x, .o => x
  | .w, .w => .w2
  | .w2, .w2 => .w
  | .w, .w2 => .o
  | .w2, .w => .o

def gf4Inv : GF4 → GF4
  | .z => .z
  | .o => .o
  | .w => .w2
  | .w2 => .w

instance : CommField GF4 where
  zero := GF4.z
  one := GF4.o
  add := gf4Add
  mul := gf4Mul
  neg := id
  inv := gf4Inv
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_ne_one := by intro h; cases h
  mul_inv_cancel := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl; rfl
  decEq := inferInstance

theorem gf4_char2 : (2 : GF4) = 0 := rfl

section GF4NonExistence35

def gf4Eq : GF4 → GF4 → Bool
  | .z, .z => true
  | .o, .o => true
  | .w, .w => true
  | .w2, .w2 => true
  | _, _ => false

theorem gf4Eq_true_iff (a b : GF4) : gf4Eq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [gf4Eq]

def gf4NZ : List GF4 := [GF4.o, GF4.w, GF4.w2]

theorem mem_gf4NZ (x : GF4) (hx : x ≠ GF4.z) : x ∈ gf4NZ := by
  cases x
  · exact absurd rfl hx
  · simp [gf4NZ]
  · simp [gf4NZ]
  · simp [gf4NZ]

def dotListGF4 : List GF4 → List GF4 → GF4
  | a :: as, b :: bs => gf4Add (gf4Mul a b) (dotListGF4 as bs)
  | _, _ => GF4.z

def myFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: myFilter p xs else myFilter p xs

theorem mem_myFilter {α : Type} (p : α → Bool) (x : α) :
    ∀ l : List α, x ∈ myFilter p l ↔ x ∈ l ∧ p x = true
  | [] => by simp [myFilter]
  | a :: t => by
    unfold myFilter
    by_cases hp : p a = true
    · simp only [hp, ite_true, List.mem_cons, mem_myFilter p x t]
      constructor
      · rintro (rfl | ⟨hx, hpx⟩)
        · exact ⟨Or.inl rfl, hp⟩
        · exact ⟨Or.inr hx, hpx⟩
      · rintro ⟨rfl | hx, hpx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hpx⟩
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ite_false, List.mem_cons, mem_myFilter p x t]
      constructor
      · rintro ⟨hx, hpx⟩; exact ⟨Or.inr hx, hpx⟩
      · rintro ⟨rfl | hx, hpx⟩
        · exact absurd hpx (by rw [hpf]; decide)
        · exact ⟨hx, hpx⟩

def hasCliqueStep (f : List (List GF4) → Bool) : List (List GF4) → Bool
  | [] => false
  | v :: vs => f (myFilter (fun w => gf4Eq (dotListGF4 v w) GF4.z) vs) || hasCliqueStep f vs

def hasOrthoClique : Nat → List (List GF4) → Bool
  | 0, _ => true
  | k + 1, L => hasCliqueStep (hasOrthoClique k) L

theorem nodup_erase_local {α : Type} [BEq α] [LawfulBEq α] (v : α) :
    ∀ {l : List α}, l.Nodup → (l.erase v).Nodup
  | [], hnd => hnd
  | a :: t, hnd => by
    rw [List.erase_cons]
    have ha_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hav : (a == v) = true
    · simp only [hav, ite_true]; exact hnd_t
    · have havf : (a == v) = false := Bool.eq_false_iff.mpr hav
      simp only [havf, Bool.false_eq_true, ite_false]
      exact List.nodup_cons.mpr ⟨fun hm => ha_t (List.mem_of_mem_erase hm), nodup_erase_local v hnd_t⟩

theorem not_mem_erase_local {α : Type} [BEq α] [LawfulBEq α] (v : α) :
    ∀ {l : List α}, l.Nodup → v ∉ l.erase v
  | [], _ => List.not_mem_nil
  | a :: t, hnd => by
    rw [List.erase_cons]
    have ha_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hav : (a == v) = true
    · simp only [hav, ite_true]
      exact (beq_iff_eq.mp hav) ▸ ha_t
    · have havf : (a == v) = false := Bool.eq_false_iff.mpr hav
      simp only [havf, Bool.false_eq_true, ite_false, List.mem_cons]
      rintro (heq | hm)
      · exact hav (beq_iff_eq.mpr heq.symm)
      · exact not_mem_erase_local v hnd_t hm

theorem hasOrthoClique_sound :
    ∀ (k : Nat) (L S : List (List GF4)),
      S.length = k → S.Nodup →
      (∀ x, x ∈ S → x ∈ L) →
      (∀ x y, x ∈ S → y ∈ S → x ≠ y → dotListGF4 x y = GF4.z) →
      hasOrthoClique k L = true
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, L, S, hlen, hnd, hsub, hortho => by
    induction L with
    | nil =>
      cases S with
      | nil => simp at hlen
      | cons x _ => exact absurd (hsub x (List.Mem.head _)) List.not_mem_nil
    | cons v vs ihL =>
      unfold hasOrthoClique hasCliqueStep
      by_cases hv : v ∈ S
      · apply Bool.or_eq_true_iff.mpr; left
        let S' := S.erase v
        have hlen' : S'.length = k := by
          have h1 : S'.length = S.length - 1 := List.length_erase_of_mem hv
          omega
        have hnd' : S'.Nodup := nodup_erase_local v hnd
        have hsub' : ∀ x, x ∈ S' → x ∈ myFilter (fun w => gf4Eq (dotListGF4 v w) GF4.z) vs := by
          intro x hx
          have hxS : x ∈ S := List.mem_of_mem_erase hx
          have hne : x ≠ v := by
            intro hxv
            have hnot : v ∉ S.erase v := not_mem_erase_local v hnd
            rw [hxv] at hx
            exact absurd hx hnot
          have hmem_L := hsub x hxS
          have hmem_vs : x ∈ vs := by
            cases List.mem_cons.mp hmem_L with
            | inl h => exact absurd h hne
            | inr h => exact h
          exact (mem_myFilter _ x vs).mpr ⟨hmem_vs, (gf4Eq_true_iff _ _).mpr (hortho v x hv hxS hne.symm)⟩
        have hortho' : ∀ x y, x ∈ S' → y ∈ S' → x ≠ y → dotListGF4 x y = GF4.z :=
          fun x y hx hy hne => hortho x y (List.mem_of_mem_erase hx) (List.mem_of_mem_erase hy) hne
        exact hasOrthoClique_sound k (myFilter (fun w => gf4Eq (dotListGF4 v w) GF4.z) vs) S' hlen' hnd' hsub' hortho'
      · apply Bool.or_eq_true_iff.mpr; right
        have hsub' : ∀ x, x ∈ S → x ∈ vs := by
          intro x hx
          cases List.mem_cons.mp (hsub x hx) with
          | inl heq => exact absurd (heq ▸ hx) hv
          | inr h => exact h
        exact ihL hsub'

def consAll (x : GF4) : List (List GF4) → List (List GF4)
  | [] => []
  | xs :: xss => (x :: xs) :: consAll x xss

theorem mem_consAll (x : GF4) (xs : List GF4) :
    ∀ L : List (List GF4), xs ∈ L → (x :: xs) ∈ consAll x L
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    unfold consAll
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact List.Mem.head _
    | inr htl => exact List.Mem.tail _ (mem_consAll x xs ys htl)

def appendAll : List GF4 → List (List GF4) → List (List GF4)
  | [], _ => []
  | x :: xs, base => consAll x base ++ appendAll xs base

theorem mem_appendAll_spec (a : GF4) (t : List GF4) (base : List (List GF4)) :
    ∀ xs : List GF4, a ∈ xs → t ∈ base →
      ∀ l : List GF4, l = a :: t → l ∈ appendAll xs base := by
  intro xs ha ht l rfl
  induction xs with
  | nil => exact absurd ha List.not_mem_nil
  | cons y ys ih =>
    unfold appendAll
    apply List.mem_append.mpr
    cases List.mem_cons.mp ha with
    | inl hae => rw [← hae]; exact Or.inl (mem_consAll a t base ht)
    | inr htl => exact Or.inr (ih htl)

def allNZLists : Nat → List (List GF4)
  | 0 => [[]]
  | n + 1 => appendAll gf4NZ (allNZLists n)

theorem mem_allNZLists :
    ∀ (n : Nat) (l : List GF4), l.length = n → (∀ x, x ∈ l → x ≠ GF4.z) → l ∈ allNZLists n
  | 0, [], _, _ => List.Mem.head _
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, [], hlen, _ => by simp at hlen
  | n + 1, a :: t, hlen, hnz => by
    unfold allNZLists
    exact mem_appendAll_spec a t (allNZLists n) gf4NZ (mem_gf4NZ a (hnz a (List.Mem.head t)))
      (mem_allNZLists n t (by simp at hlen; exact hlen) (fun x hx => hnz x (List.Mem.tail a hx)))
      (a :: t) rfl

def validGF4Rows (n : Nat) : List (List GF4) :=
  myFilter (fun r => gf4Eq (dotListGF4 r r) GF4.o) (allNZLists n)

theorem validGF4Rows_spec3 : hasOrthoClique 3 (validGF4Rows 3) = false := rfl

theorem validGF4Rows_spec5 : hasOrthoClique 5 (validGF4Rows 5) = false := rfl

def finVecToList : {n : Nat} → (Fin n → GF4) → List GF4
  | 0, _ => []
  | n + 1, v => finVecToList (fun i : Fin n => v i.castSucc) ++ [v ⟨n, Nat.lt_succ_self n⟩]

theorem length_finVecToList : ∀ {n : Nat} (v : Fin n → GF4), (finVecToList v).length = n
  | 0, _ => rfl
  | n + 1, v => by
    unfold finVecToList
    rw [List.length_append, length_finVecToList (fun i : Fin n => v i.castSucc)]
    simp

theorem mem_finVecToList : ∀ {n : Nat} (v : Fin n → GF4) (x : GF4),
    x ∈ finVecToList v → ∃ j : Fin n, v j = x
  | 0, _, _, h => by simp [finVecToList] at h
  | n + 1, v, x, h => by
    unfold finVecToList at h
    cases List.mem_append.mp h with
    | inl hl =>
      rcases mem_finVecToList (fun i : Fin n => v i.castSucc) x hl with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
    | inr hr =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact ⟨⟨n, Nat.lt_succ_self n⟩, hr.symm⟩

theorem dotListGF4_append (l₁ l₂ : List GF4) (a b : GF4) (h : l₁.length = l₂.length) :
    dotListGF4 (l₁ ++ [a]) (l₂ ++ [b]) = gf4Add (dotListGF4 l₁ l₂) (gf4Mul a b) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      change gf4Add (gf4Mul a b) GF4.z = gf4Add GF4.z (gf4Mul a b)
      cases gf4Mul a b <;> rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append]
      unfold dotListGF4
      rw [ih ys (by simp at h; exact h)]
      change (gf4Mul x y : GF4) + (dotListGF4 xs ys + gf4Mul a b) =
             ((gf4Mul x y : GF4) + dotListGF4 xs ys) + gf4Mul a b
      exact (fadd_assoc _ _ _).symm

theorem dotListGF4_finVecToList : ∀ {n : Nat} (u v : Fin n → GF4),
    dotListGF4 (finVecToList u) (finVecToList v) = dot n u v
  | 0, _, _ => rfl
  | n + 1, u, v => by
    unfold finVecToList dot
    rw [finSum_succ]
    rw [dotListGF4_append _ _ _ _ ((length_finVecToList _).trans (length_finVecToList _).symm)]
    rw [dotListGF4_finVecToList (fun i : Fin n => u i.castSucc) (fun i : Fin n => v i.castSucc)]
    rfl

theorem gf4_no_htype_of_spec (n : Nat) (hn_spec : hasOrthoClique n (validGF4Rows n) = false)
    (hn1 : natCastF (F := GF4) n = GF4.o) (H : Mat GF4 n) :
    ¬ (IsHTypeMatrix GF4 n H ∧ IsNowhereZero GF4 n H) := by
  rintro ⟨hH, hnz⟩
  let S : List (List GF4) := (finList n).map (fun i => finVecToList (H i))
  have hlen : S.length = n := by simp [S, length_finList]
  have hsub : ∀ x, x ∈ S → x ∈ validGF4Rows n := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    unfold validGF4Rows
    apply (mem_myFilter _ _ _).mpr
    constructor
    · apply mem_allNZLists n _ (length_finVecToList (H i))
      intro y hy
      rcases mem_finVecToList (H i) y hy with ⟨j, rfl⟩
      exact hnz i j
    · apply (gf4Eq_true_iff _ _).mpr
      rw [dotListGF4_finVecToList]
      have hii := hH i i
      simp only [ite_true, hn1] at hii
      exact hii
  have h_row_inj : ∀ i j : Fin n, finVecToList (H i) = finVecToList (H j) → i = j := by
    intro i j heq
    by_cases hij : i = j
    · exact hij
    · exfalso
      have h0 : dotListGF4 (finVecToList (H i)) (finVecToList (H j)) = GF4.z := by
        rw [dotListGF4_finVecToList]
        have := hH i j
        simp [hij] at this
        exact this
      rw [← heq, dotListGF4_finVecToList] at h0
      have hii := hH i i
      simp only [ite_true, hn1] at hii
      rw [hii] at h0
      cases h0
  have hnd : S.Nodup :=
    nodup_map_inj (fun i => finVecToList (H i)) h_row_inj (finList n) (nodup_finList n)
  have hortho : ∀ x y, x ∈ S → y ∈ S → x ≠ y → dotListGF4 x y = GF4.z := by
    intro x y hx hy hne
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (congrArg (fun r => finVecToList (H r)) h)
    rw [dotListGF4_finVecToList]
    have := hH i j
    simp [hij] at this
    exact this
  have htrue := hasOrthoClique_sound n (validGF4Rows n) S hlen hnd hsub hortho
  rw [hn_spec] at htrue
  cases htrue

/-- Over `GF(4)`, NO nowhere-zero H-type matrix of order `3` exists. -/
theorem gf4_n3_no_nowhere_zero (H : Mat GF4 3) :
    ¬ (IsHTypeMatrix GF4 3 H ∧ IsNowhereZero GF4 3 H) :=
  gf4_no_htype_of_spec 3 validGF4Rows_spec3 (natCastF_odd_char2 gf4_char2 1) H

/-- Over `GF(4)`, NO nowhere-zero H-type matrix of order `5` exists. -/
theorem gf4_n5_no_nowhere_zero (H : Mat GF4 5) :
    ¬ (IsHTypeMatrix GF4 5 H ∧ IsNowhereZero GF4 5 H) :=
  gf4_no_htype_of_spec 5 validGF4Rows_spec5 (natCastF_odd_char2 gf4_char2 2) H

end GF4NonExistence35

section GF4OddGe7

def gf4FromNat : Nat → GF4
  | 0 => GF4.z
  | 1 => GF4.o
  | 2 => GF4.w
  | _ => GF4.w2

def m7Table : List (List Nat) :=
  [ [0, 0, 0, 0, 0, 2, 3],
    [0, 0, 1, 2, 3, 3, 2],
    [0, 2, 3, 1, 0, 3, 2],
    [2, 3, 1, 2, 3, 0, 0],
    [3, 2, 3, 1, 2, 0, 0],
    [0, 3, 1, 0, 1, 1, 3],
    [0, 1, 0, 1, 2, 2, 1] ]

def getListNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getListNat xs k

def getMatNat : List (List Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | r :: _, 0, j => getListNat r j
  | _ :: rs, i + 1, j => getMatNat rs i j

def M7 : Mat GF4 7 := fun i j => gf4FromNat (getMatNat m7Table i.val j.val)

def u7 : Fin 7 → GF4 := fun i =>
  if i.val = 5 then GF4.w else if i.val = 6 then GF4.w2 else GF4.o

def matAllBool7 (p : Fin 7 → Fin 7 → Bool) : Bool :=
  (finList 7).all (fun i => (finList 7).all (fun j => p i j))

theorem matAllBool7_sound (p : Fin 7 → Fin 7 → Bool) (h : matAllBool7 p = true) :
    ∀ i j : Fin 7, p i j = true := by
  intro i j
  unfold matAllBool7 at h
  have hi := List.all_eq_true.mp h i (mem_finList 7 i)
  exact List.all_eq_true.mp hi j (mem_finList 7 j)

theorem M7_ortho_check :
    matAllBool7 (fun i j => dot 7 (M7 i) (M7 j) == if i = j then GF4.o else GF4.z) = true := rfl

theorem M7_ortho : ∀ i j : Fin 7, dot 7 (M7 i) (M7 j) = if i = j then GF4.o else GF4.z := by
  intro i j
  exact beq_iff_eq.mp (matAllBool7_sound _ M7_ortho_check i j)

theorem u7_dot_zero : dot 7 u7 u7 = GF4.z := rfl

theorem u7_nz : ∀ i : Fin 7, u7 i ≠ GF4.z := by
  intro i
  have h : (finList 7).all (fun t => !(u7 t == GF4.z)) = true := rfl
  have hi := List.all_eq_true.mp h i (mem_finList 7 i)
  intro h0
  simp [h0] at hi

def utM7 (j : Fin 7) : GF4 := finSum 7 (fun t => u7 t * M7 t j)

theorem utM7_nz : ∀ j : Fin 7, utM7 j ≠ GF4.z := by
  intro j
  have h : (finList 7).all (fun t => !(utM7 t == GF4.z)) = true := rfl
  have hj := List.all_eq_true.mp h j (mem_finList 7 j)
  intro h0
  simp [h0] at hj

theorem H7_nz_check :
    matAllBool7 (fun i j => !((M7 i j + u7 i * utM7 j) == GF4.z)) = true := rfl

theorem H7_nz : ∀ i j : Fin 7, M7 i j + u7 i * utM7 j ≠ GF4.z := by
  intro i j
  have h := matAllBool7_sound _ H7_nz_check i j
  intro h0
  simp [h0] at h

def gf4BlockD (k : Nat) : Mat GF4 (7 + 2 * k) := fun i j =>
  if h : i.val < 7 ∧ j.val < 7 then M7 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
  else if i.val < 7 ∨ j.val < 7 then GF4.z
  else if i = j then GF4.o else GF4.z

def gf4VecU (k : Nat) : Fin (7 + 2 * k) → GF4 := fun i =>
  if h : i.val < 7 then u7 ⟨i.val, h⟩ else GF4.w

def gf4HGe7 (k : Nat) : Mat GF4 (7 + 2 * k) :=
  matMul (7 + 2 * k) (char2Householder GF4 (7 + 2 * k) (gf4VecU k)) (gf4BlockD k)

theorem gf4BlockD_isHType (k : Nat) :
    IsHTypeMatrix GF4 (7 + 2 * k) (gf4BlockD k) := by
  have gz : GF4.z = (0 : GF4) := rfl
  have go : GF4.o = (1 : GF4) := rfl
  intro i j
  have hn1 : natCastF (F := GF4) (7 + 2 * k) = 1 := by
    have heq : 7 + 2 * k = 2 * (3 + k) + 1 := by omega
    rw [heq, natCastF_odd_char2 gf4_char2 (3 + k)]
  rw [hn1]
  unfold dot
  rw [finSum_split_add 7 (2 * k)]
  by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
  · have hright : finSum (2 * k) (fun t : Fin (2 * k) =>
        gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
        gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) = 0 := by
      have h0 : (fun t : Fin (2 * k) =>
          gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
          gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) = (fun _ => (0 : GF4)) := by
        funext t
        unfold gf4BlockD
        have hnot : ¬ (i.val < 7 ∧ 7 + t.val < 7) := fun h => by omega
        have hor : i.val < 7 ∨ 7 + t.val < 7 := Or.inl hi
        simp only [hnot, hor, dite_false, ite_true, gz, fzero_mul]
      rw [h0, finSum_zero_fn]
    have hleft : finSum 7 (fun t : Fin 7 =>
        gf4BlockD k i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
        gf4BlockD k j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩) =
        dot 7 (M7 ⟨i.val, hi⟩) (M7 ⟨j.val, hj⟩) := by
      unfold dot
      apply finSum_congr; intro t
      unfold gf4BlockD
      have h1 : i.val < 7 ∧ t.val < 7 := ⟨hi, t.isLt⟩
      have h2 : j.val < 7 ∧ t.val < 7 := ⟨hj, t.isLt⟩
      simp only [h1, h2]
      rfl
    rw [hleft, hright, fadd_zero, M7_ortho]
    by_cases hij : i = j
    · subst hij; simp [go]
    · have hij' : (⟨i.val, hi⟩ : Fin 7) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (congrArg (Fin.val (n := 7)) h))
      simp [hij, hij', gz]
  · have hleft : finSum 7 (fun t : Fin 7 =>
        gf4BlockD k i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
        gf4BlockD k j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩) = 0 := by
      have h0 : (fun t : Fin 7 =>
          gf4BlockD k i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
          gf4BlockD k j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩) = (fun _ => (0 : GF4)) := by
        funext t; unfold gf4BlockD
        have hnot : ¬ (j.val < 7 ∧ t.val < 7) := fun h => hj h.1
        have hor : j.val < 7 ∨ t.val < 7 := Or.inr t.isLt
        simp only [hnot, hor, dite_false, ite_true, gz, fmul_zero]
      rw [h0, finSum_zero_fn]
    have hright : finSum (2 * k) (fun t : Fin (2 * k) =>
        gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
        gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) = 0 := by
      have h0 : (fun t : Fin (2 * k) =>
          gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
          gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) = (fun _ => (0 : GF4)) := by
        funext t; unfold gf4BlockD
        have hnot : ¬ (i.val < 7 ∧ 7 + t.val < 7) := fun h => by omega
        have hor : i.val < 7 ∨ 7 + t.val < 7 := Or.inl hi
        simp only [hnot, hor, dite_false, ite_true, gz, fzero_mul]
      rw [h0, finSum_zero_fn]
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    rw [hleft, hright, fadd_zero]
    simp [hne]
  · have hleft : finSum 7 (fun t : Fin 7 =>
        gf4BlockD k i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
        gf4BlockD k j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩) = 0 := by
      have h0 : (fun t : Fin 7 =>
          gf4BlockD k i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
          gf4BlockD k j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩) = (fun _ => (0 : GF4)) := by
        funext t; unfold gf4BlockD
        have hnot : ¬ (i.val < 7 ∧ t.val < 7) := fun h => hi h.1
        have hor : i.val < 7 ∨ t.val < 7 := Or.inr t.isLt
        simp only [hnot, hor, dite_false, ite_true, gz, fzero_mul]
      rw [h0, finSum_zero_fn]
    have hright : finSum (2 * k) (fun t : Fin (2 * k) =>
        gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
        gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) = 0 := by
      have h0 : (fun t : Fin (2 * k) =>
          gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
          gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) = (fun _ => (0 : GF4)) := by
        funext t; unfold gf4BlockD
        have hnot : ¬ (j.val < 7 ∧ 7 + t.val < 7) := fun h => by omega
        have hor : j.val < 7 ∨ 7 + t.val < 7 := Or.inl hj
        simp only [hnot, hor, dite_false, ite_true, gz, fmul_zero]
      rw [h0, finSum_zero_fn]
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    rw [hleft, hright, fadd_zero]
    simp [hne]
  · have hleft : finSum 7 (fun t : Fin 7 =>
        gf4BlockD k i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
        gf4BlockD k j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩) = 0 := by
      have h0 : (fun t : Fin 7 =>
          gf4BlockD k i ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
          gf4BlockD k j ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩) = (fun _ => (0 : GF4)) := by
        funext t; unfold gf4BlockD
        have hnot : ¬ (i.val < 7 ∧ t.val < 7) := fun h => hi h.1
        have hor : i.val < 7 ∨ t.val < 7 := Or.inr t.isLt
        simp only [hnot, hor, dite_false, ite_true, gz, fzero_mul]
      rw [h0, finSum_zero_fn]
    have hright : finSum (2 * k) (fun t : Fin (2 * k) =>
        gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
        gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) =
        if i = j then 1 else 0 := by
      let i' : Fin (2 * k) := ⟨i.val - 7, by omega⟩
      have hi'_val : i'.val = i.val - 7 := rfl
      have hfn : (fun t : Fin (2 * k) =>
          gf4BlockD k i ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
          gf4BlockD k j ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩) =
          (fun t : Fin (2 * k) => if t = i' then (if i = j then 1 else 0) else 0) := by
        funext t
        unfold gf4BlockD
        have hnot1 : ¬ (i.val < 7 ∧ 7 + t.val < 7) := fun h => hi h.1
        have hnot2 : ¬ (j.val < 7 ∧ 7 + t.val < 7) := fun h => hj h.1
        have hor1 : ¬ (i.val < 7 ∨ 7 + t.val < 7) := fun h => by cases h with | inl a => exact hi a | inr b => omega
        have hor2 : ¬ (j.val < 7 ∨ 7 + t.val < 7) := fun h => by cases h with | inl a => exact hj a | inr b => omega
        simp only [hnot1, hnot2, hor1, hor2, dite_false, ite_false, gz, go]
        by_cases hti : t = i'
        · subst hti
          have hval : (⟨7 + i'.val, Nat.add_lt_add_left i'.isLt 7⟩ : Fin (7 + 2 * k)).val = 7 + i'.val := rfl
          have heq : i = ⟨7 + i'.val, Nat.add_lt_add_left i'.isLt 7⟩ := Fin.ext (by rw [hval]; omega)
          simp only [← heq, ite_true, fone_mul]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · have hval : (⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ : Fin (7 + 2 * k)).val = 7 + t.val := rfl
          have hne : i ≠ ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ := fun e =>
            hti (Fin.ext (by have hve := congrArg (Fin.val (n := 7 + 2 * k)) e; rw [hval] at hve; omega))
          simp [hti, hne, fzero_mul]
      rw [hfn, finSum_ite_eq]
    rw [hleft, hright, fzero_add]

theorem gf4VecU_dot_zero (k : Nat) : dot (7 + 2 * k) (gf4VecU k) (gf4VecU k) = 0 := by
  have gz : GF4.z = (0 : GF4) := rfl
  unfold dot
  rw [finSum_split_add 7 (2 * k)]
  have hleft : finSum 7 (fun i : Fin 7 =>
      gf4VecU k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 7 (2 * k))⟩ *
      gf4VecU k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 7 (2 * k))⟩) = 0 := by
    have hfn : (fun i : Fin 7 =>
        gf4VecU k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 7 (2 * k))⟩ *
        gf4VecU k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right 7 (2 * k))⟩) =
        (fun i : Fin 7 => u7 i * u7 i) := by
      funext i; unfold gf4VecU; simp [i.isLt]
    rw [hfn, ← gz]
    exact u7_dot_zero
  have hright : finSum (2 * k) (fun j : Fin (2 * k) =>
      gf4VecU k ⟨7 + j.val, Nat.add_lt_add_left j.isLt 7⟩ *
      gf4VecU k ⟨7 + j.val, Nat.add_lt_add_left j.isLt 7⟩) = 0 := by
    have hfn : (fun j : Fin (2 * k) =>
        gf4VecU k ⟨7 + j.val, Nat.add_lt_add_left j.isLt 7⟩ *
        gf4VecU k ⟨7 + j.val, Nat.add_lt_add_left j.isLt 7⟩) = (fun _ => GF4.w * GF4.w) := by
      funext j; unfold gf4VecU
      have hnot : ¬ ((⟨7 + j.val, Nat.add_lt_add_left j.isLt 7⟩ : Fin (7 + 2 * k)).val < 7) := by simp
      simp [hnot]
    rw [hfn, finSum_const, natCastF_two_mul_char2 gf4_char2 k, fzero_mul]
  rw [hleft, hright, fzero_add]

theorem gf4_odd_ge7_nowhere_zero (k : Nat) :
    IsHTypeMatrix GF4 (7 + 2 * k) (gf4HGe7 k) ∧
    IsNowhereZero GF4 (7 + 2 * k) (gf4HGe7 k) := by
  have gz : GF4.z = (0 : GF4) := rfl
  have go : GF4.o = (1 : GF4) := rfl
  have hn1 : natCastF (F := GF4) (7 + 2 * k) = 1 := by
    have heq : 7 + 2 * k = 2 * (3 + k) + 1 := by omega
    rw [heq, natCastF_odd_char2 gf4_char2 (3 + k)]
  let A := char2Householder GF4 (7 + 2 * k) (gf4VecU k)
  let D := gf4BlockD k
  have hA_mul : matMul (7 + 2 * k) A (matTranspose (7 + 2 * k) A) = idMat GF4 (7 + 2 * k) := by
    have hA_ht : IsHTypeMatrix GF4 (7 + 2 * k) A :=
      char2Householder_isHType gf4_char2 (7 + 2 * k) (by omega) (gf4VecU k) (gf4VecU_dot_zero k)
    funext i j
    have := hA_ht i j
    rw [hn1] at this
    exact this
  have hD_mul : matMul (7 + 2 * k) D (matTranspose (7 + 2 * k) D) = idMat GF4 (7 + 2 * k) := by
    have hD_ht := gf4BlockD_isHType k
    funext i j
    have := hD_ht i j
    rw [hn1] at this
    exact this
  constructor
  · apply (isHType_iff_matMul_transpose (7 + 2 * k) (gf4HGe7 k)).mpr
    change matMul (7 + 2 * k) (matMul (7 + 2 * k) A D) (matTranspose (7 + 2 * k) (matMul (7 + 2 * k) A D)) = _
    rw [matTranspose_matMul, matMul_assoc, ← matMul_assoc (7 + 2 * k) D (matTranspose (7 + 2 * k) D),
        hD_mul, matMul_id_left, hA_mul, hn1]
    rfl
  · intro i j
    unfold gf4HGe7 matMul char2Householder
    have hsplit : finSum (7 + 2 * k) (fun t =>
        ((if i = t then (1 : GF4) else 0) + gf4VecU k i * gf4VecU k t) * gf4BlockD k t j) =
        gf4BlockD k i j + gf4VecU k i * finSum (7 + 2 * k) (fun t => gf4VecU k t * gf4BlockD k t j) := by
      have hfn : (fun t : Fin (7 + 2 * k) =>
          ((if i = t then (1 : GF4) else 0) + gf4VecU k i * gf4VecU k t) * gf4BlockD k t j) =
          (fun t => (if t = i then gf4BlockD k i j else 0) + gf4VecU k i * (gf4VecU k t * gf4BlockD k t j)) := by
        funext t
        rw [fright_distrib, fmul_assoc]
        by_cases hit : t = i
        · subst hit; simp [fone_mul]
        · have hti : i ≠ t := fun h => hit h.symm
          simp [hit, hti, fzero_mul]
      rw [hfn, finSum_add, finSum_ite_eq, finSum_smul_left]
    change finSum (7 + 2 * k) (fun t =>
        ((if i = t then (1 : GF4) else 0) + gf4VecU k i * gf4VecU k t) * gf4BlockD k t j) ≠ 0
    rw [hsplit]
    have hutD : finSum (7 + 2 * k) (fun t => gf4VecU k t * gf4BlockD k t j) =
        if h : j.val < 7 then utM7 ⟨j.val, h⟩ else GF4.w := by
      rw [finSum_split_add 7 (2 * k)]
      by_cases hj : j.val < 7
      · simp only [hj, dite_true]
        have hleft : finSum 7 (fun t : Fin 7 =>
            gf4VecU k ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
            gf4BlockD k ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ j) =
            utM7 ⟨j.val, hj⟩ := by
          unfold utM7
          apply finSum_congr; intro t
          unfold gf4VecU gf4BlockD
          have ht7 : t.val < 7 := t.isLt
          have h7 : t.val < 7 ∧ j.val < 7 := ⟨ht7, hj⟩
          simp only [ht7, h7, dite_true]
          rfl
        have hright : finSum (2 * k) (fun t : Fin (2 * k) =>
            gf4VecU k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
            gf4BlockD k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ j) = 0 := by
          have h0 : (fun t : Fin (2 * k) =>
              gf4VecU k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
              gf4BlockD k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ j) = (fun _ => (0 : GF4)) := by
            funext t; unfold gf4BlockD
            have hnot : ¬ (7 + t.val < 7 ∧ j.val < 7) := fun h => by omega
            have hor : 7 + t.val < 7 ∨ j.val < 7 := Or.inr hj
            simp only [hnot, hor, dite_false, ite_true, gz, fmul_zero]
          rw [h0, finSum_zero_fn]
        rw [hleft, hright, fadd_zero]
      · simp only [hj, dite_false]
        have hleft : finSum 7 (fun t : Fin 7 =>
            gf4VecU k ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
            gf4BlockD k ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ j) = 0 := by
          have h0 : (fun t : Fin 7 =>
              gf4VecU k ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ *
              gf4BlockD k ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right 7 (2 * k))⟩ j) = (fun _ => (0 : GF4)) := by
            funext t; unfold gf4BlockD
            have hnot : ¬ (t.val < 7 ∧ j.val < 7) := fun h => hj h.2
            have hor : t.val < 7 ∨ j.val < 7 := Or.inl t.isLt
            simp only [hnot, hor, dite_false, ite_true, gz, fmul_zero]
          rw [h0, finSum_zero_fn]
        have hright : finSum (2 * k) (fun t : Fin (2 * k) =>
            gf4VecU k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
            gf4BlockD k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ j) = GF4.w := by
          let j' : Fin (2 * k) := ⟨j.val - 7, by omega⟩
          have hj'_val : j'.val = j.val - 7 := rfl
          have hfn : (fun t : Fin (2 * k) =>
              gf4VecU k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ *
              gf4BlockD k ⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ j) =
              (fun t : Fin (2 * k) => if t = j' then GF4.w else 0) := by
            funext t; unfold gf4VecU gf4BlockD
            have hnot1 : ¬ (7 + t.val < 7) := by omega
            simp only [hnot1, hj, false_and, false_or, dite_false, ite_false, gz, go]
            by_cases htj : t = j'
            · subst htj
              have hval : (⟨7 + j'.val, Nat.add_lt_add_left j'.isLt 7⟩ : Fin (7 + 2 * k)).val = 7 + j'.val := rfl
              have heq : (⟨7 + j'.val, Nat.add_lt_add_left j'.isLt 7⟩ : Fin (7 + 2 * k)) = j :=
                Fin.ext (by rw [hval]; omega)
              simp [heq, fmul_one]
            · have hval : (⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ : Fin (7 + 2 * k)).val = 7 + t.val := rfl
              have hne : (⟨7 + t.val, Nat.add_lt_add_left t.isLt 7⟩ : Fin (7 + 2 * k)) ≠ j :=
                fun e => htj (Fin.ext (by have hve := congrArg (Fin.val (n := 7 + 2 * k)) e; rw [hval] at hve; omega))
              simp [htj, hne, fmul_zero]
          rw [hfn, finSum_ite_eq]
        rw [hleft, hright, fzero_add]
    rw [hutD]
    by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
    · simp only [hj, dite_true]
      have hD : gf4BlockD k i j = M7 ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
        unfold gf4BlockD; have h1 : i.val < 7 ∧ j.val < 7 := ⟨hi, hj⟩; simp [h1]
      have hU : gf4VecU k i = u7 ⟨i.val, hi⟩ := by unfold gf4VecU; simp [hi]
      rw [hD, hU]
      exact H7_nz ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp only [hj, dite_false]
      have hD : gf4BlockD k i j = 0 := by
        unfold gf4BlockD
        have hnot : ¬ (i.val < 7 ∧ j.val < 7) := fun h => hj h.2
        have hor : i.val < 7 ∨ j.val < 7 := Or.inl hi
        simp [hnot, hor, gz]
      have hU : gf4VecU k i = u7 ⟨i.val, hi⟩ := by unfold gf4VecU; simp [hi]
      rw [hD, hU, fzero_add]
      exact fmul_ne_zero (u7_nz ⟨i.val, hi⟩) (by decide)
    · simp only [hj, dite_true]
      have hD : gf4BlockD k i j = 0 := by
        unfold gf4BlockD
        have hnot : ¬ (i.val < 7 ∧ j.val < 7) := fun h => hi h.1
        have hor : i.val < 7 ∨ j.val < 7 := Or.inr hj
        simp [hnot, hor, gz]
      have hU : gf4VecU k i = GF4.w := by unfold gf4VecU; simp [hi]
      rw [hD, hU, fzero_add]
      exact fmul_ne_zero (by decide) (utM7_nz ⟨j.val, hj⟩)
    · simp only [hj, dite_false]
      have hD : gf4BlockD k i j = if i = j then 1 else 0 := by
        unfold gf4BlockD
        have hnot : ¬ (i.val < 7 ∧ j.val < 7) := fun h => hi h.1
        have hor : ¬ (i.val < 7 ∨ j.val < 7) := fun h => by cases h with | inl a => exact hi a | inr b => exact hj b
        simp [hnot, hor, gz, go]
      have hU : gf4VecU k i = GF4.w := by unfold gf4VecU; simp [hi]
      rw [hD, hU]
      by_cases hij : i = j
      · simp [hij]; decide
      · simp [hij, fzero_add]; decide

end GF4OddGe7

end ExplicitGF2AndGF4

section HartleyDFT

variable {F : Type} [CommField F]

theorem fpow_mul (x : F) (a b : Nat) : fpow x (a * b) = fpow (fpow x a) b := by
  induction b with
  | zero => simp [fpow]
  | succ b ih =>
    rw [Nat.mul_succ, fpow_add, ih]
    have h1 : fpow (fpow x a) (b + 1) = fpow x a * fpow (fpow x a) b := rfl
    rw [h1, fmul_comm]

theorem fpow_one_eq (x : F) : fpow x 1 = x := fmul_one x

theorem fpow_inv_cancel {x : F} (hx : x ≠ 0) (k : Nat) : fpow x k * fpow (finv x) k = 1 := by
  induction k with
  | zero => exact fone_mul 1
  | succ k ih =>
    unfold fpow
    calc (x * fpow x k) * (finv x * fpow (finv x) k)
        = x * (fpow x k * (finv x * fpow (finv x) k)) := fmul_assoc _ _ _
      _ = x * ((fpow x k * finv x) * fpow (finv x) k) := by rw [← fmul_assoc (fpow x k) (finv x) (fpow (finv x) k)]
      _ = x * ((finv x * fpow x k) * fpow (finv x) k) := by rw [fmul_comm (fpow x k) (finv x)]
      _ = x * (finv x * (fpow x k * fpow (finv x) k)) := by rw [fmul_assoc (finv x) (fpow x k) (fpow (finv x) k)]
      _ = (x * finv x) * (fpow x k * fpow (finv x) k) := (fmul_assoc _ _ _).symm
      _ = 1 * 1 := by rw [fmul_inv_cancel hx, ih]
      _ = 1 := fmul_one 1

theorem finSum_geom_of_pow_eq_one (n : Nat) (ω : F) (hωn : fpow ω n = 1) (hω1 : ω ≠ 1) :
    finSum n (fun k => fpow ω k) = 0 := by
  have h1mω : (1 : F) - ω ≠ 0 := fun h0 => hω1 (feq_of_sub_eq_zero h0).symm
  have hmul : (1 - ω) * finSum n (fun k => fpow ω k) = 0 := by
    rw [← finSum_smul_left]
    have hfn : (fun k : Fin n => (1 - ω) * fpow ω k) =
        (fun k : Fin n => fpow ω k.val - fpow ω (k.val + 1)) := by
      funext k
      change (1 + (-ω)) * fpow ω k.val = fpow ω k.val + (-(ω * fpow ω k.val))
      rw [fright_distrib, fone_mul, fneg_mul]
    rw [hfn]
    -- Telescoping sum = 1 - fpow ω n = 1 - 1 = 0!
    clear h1mω hω1
    suffices htel : ∀ m : Nat, finSum m (fun k : Fin m => fpow ω k.val - fpow ω (k.val + 1)) = 1 - fpow ω m by
      rw [htel n, hωn, fsub_self]
    intro m
    induction m with
    | zero => exact (fsub_self 1).symm
    | succ m ih =>
      rw [finSum_succ]
      have hcast : (fun k : Fin m => fpow ω (k.castSucc).val - fpow ω ((k.castSucc).val + 1)) =
          (fun k : Fin m => fpow ω k.val - fpow ω (k.val + 1)) := rfl
      rw [hcast, ih]
      change (1 + (-fpow ω m)) + (fpow ω m + (-fpow ω (m + 1))) = 1 + (-fpow ω (m + 1))
      rw [fadd_assoc 1 (-fpow ω m) (fpow ω m + (-fpow ω (m + 1))),
          ← fadd_assoc (-fpow ω m) (fpow ω m) (-fpow ω (m + 1)),
          fneg_add_cancel, fzero_add]
  cases fmul_eq_zero_iff.mp hmul with
  | inl h => exact absurd h h1mω
  | inr h => exact h

theorem finSum_pow_root_mod (n : Nat) (hn_pos : 0 < n) (ζ : F) (hζn : fpow ζ n = 1)
    (hprim : ∀ r : Nat, 0 < r → r < n → fpow ζ r ≠ 1) (m : Nat) :
    finSum n (fun k => fpow ζ (m * k.val)) = if m % n = 0 then natCastF n else 0 := by
  let ω := fpow ζ m
  have hωk : ∀ k : Fin n, fpow ζ (m * k.val) = fpow ω k.val := by
    intro k; exact fpow_mul ζ m k.val
  rw [finSum_congr hωk]
  have hωn : fpow ω n = 1 := by
    dsimp only [ω]
    rw [← fpow_mul, Nat.mul_comm, fpow_mul, hζn]
    clear hprim hζn hωk ω
    induction m with
    | zero => rfl
    | succ m ih => unfold fpow; rw [ih, fone_mul]
  by_cases hmod : m % n = 0
  · simp only [hmod, ite_true]
    obtain ⟨q, hq⟩ : ∃ q, m = n * q := ⟨m / n, by have := Nat.div_add_mod m n; omega⟩
    have hω1 : ω = 1 := by
      dsimp only [ω]
      rw [hq, fpow_mul, hζn]
      clear hmod hq hωn hωk hprim hζn ω
      induction q with
      | zero => rfl
      | succ q ih => unfold fpow; rw [ih, fone_mul]
    have h1 : (fun k : Fin n => fpow ω k.val) = (fun _ : Fin n => (1 : F)) := by
      funext k; rw [hω1]
      clear hmod hq hωn hω1 hωk hprim hζn ω
      induction k.val with
      | zero => rfl
      | succ t ih => unfold fpow; rw [ih, fone_mul]
    rw [h1, finSum_const, fmul_one]
  · simp only [hmod, ite_false]
    have hω1 : ω ≠ 1 := by
      let r := m % n
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod
      have hr_lt : r < n := Nat.mod_lt m hn_pos
      have hm_eq : m = n * (m / n) + r := by have := Nat.div_add_mod m n; omega
      have hωr : ω = fpow ζ r := by
        dsimp only [ω]
        rw [hm_eq, fpow_add, fpow_mul, hζn]
        have h1q : fpow (1 : F) (m / n) = 1 := by
          clear hmod hr_pos hr_lt hm_eq hωn hωk hprim hζn ω
          induction (m / n) with
          | zero => rfl
          | succ q ih => unfold fpow; rw [ih, fone_mul]
        rw [h1q, fone_mul]
      rw [hωr]
      exact hprim r hr_pos hr_lt
    exact finSum_geom_of_pow_eq_one n ω hωn hω1

/-- Finite-field Discrete Hartley Transform (DHT) matrix `H_{jk} = (ζ^{jk} + i ζ^{-jk}) / (1 + i)`
    where `ζ` is a primitive `n`-th root of unity and `i^2 = -1`. -/
def hartleyMat (F : Type) [CommField F] (n : Nat) (ζ iUnit : F) : Mat F n :=
  fun j k => (fpow ζ (j.val * k.val) + iUnit * fpow (finv ζ) (j.val * k.val)) * finv (1 + iUnit)

theorem hartley_isHType (h2 : (2 : F) ≠ 0) (n : Nat) (hn_pos : 0 < n) (ζ iUnit : F)
    (hζn : fpow ζ n = 1) (hprim : ∀ r : Nat, 0 < r → r < n → fpow ζ r ≠ 1)
    (hi : iUnit * iUnit = -1) :
    IsHTypeMatrix F n (hartleyMat F n ζ iUnit) := by
  have hζ_nz : ζ ≠ 0 := by
    intro h0
    have h1 : fpow ζ n = 0 := by
      have : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rcases this with ⟨m, rfl⟩
      unfold fpow; rw [h0, fzero_mul]
    rw [h1] at hζn
    exact fzero_ne_one hζn
  have hi_nz : iUnit ≠ 0 := by
    intro h0
    rw [h0, fzero_mul] at hi
    exact fneg_ne_zero fone_ne_zero hi.symm
  have h1pi_sq : ((1 : F) + iUnit) * ((1 : F) + iUnit) = (2 : F) * iUnit := by
    calc ((1 : F) + iUnit) * ((1 : F) + iUnit)
        = ((1 : F) * 1 + 1 * iUnit) + (iUnit * 1 + iUnit * iUnit) := by
          rw [fright_distrib, fleft_distrib, fleft_distrib]
      _ = (1 + iUnit) + (iUnit + -1) := by rw [fone_mul, fone_mul, fmul_one, hi]
      _ = 1 + (iUnit + (iUnit + -1)) := fadd_assoc _ _ _
      _ = 1 + ((iUnit + iUnit) + -1) := by rw [fadd_assoc iUnit iUnit (-1)]
      _ = 1 + ((2 : F) * iUnit + -1) := by rw [← ftwo_mul]
      _ = 1 + (-1 + (2 : F) * iUnit) := by rw [fadd_comm ((2 : F) * iUnit) (-1)]
      _ = (1 + -1) + (2 : F) * iUnit := (fadd_assoc _ _ _).symm
      _ = (2 : F) * iUnit := by rw [fadd_neg_cancel, fzero_add]
  have h1pi_nz : (1 : F) + iUnit ≠ 0 := by
    intro h0
    have hsq0 : ((1 : F) + iUnit) * ((1 : F) + iUnit) = 0 := by rw [h0, fzero_mul]
    rw [h1pi_sq] at hsq0
    cases fmul_eq_zero_iff.mp hsq0 with
    | inl h => exact h2 h
    | inr h => exact hi_nz h
  have h2i_nz : (2 : F) * iUnit ≠ 0 := fmul_ne_zero h2 hi_nz
  have hinv_sq : finv ((1 : F) + iUnit) * finv ((1 : F) + iUnit) = finv ((2 : F) * iUnit) := by
    have hmul : (finv ((1 : F) + iUnit) * finv ((1 : F) + iUnit)) * ((2 : F) * iUnit) = 1 := by
      rw [← h1pi_sq]
      calc (finv (1 + iUnit) * finv (1 + iUnit)) * ((1 + iUnit) * (1 + iUnit))
          = finv (1 + iUnit) * (finv (1 + iUnit) * ((1 + iUnit) * (1 + iUnit))) := fmul_assoc _ _ _
        _ = finv (1 + iUnit) * ((finv (1 + iUnit) * (1 + iUnit)) * (1 + iUnit)) := by rw [← fmul_assoc (finv (1 + iUnit)) (1 + iUnit) (1 + iUnit)]
        _ = finv (1 + iUnit) * (1 * (1 + iUnit)) := by rw [finv_mul_cancel h1pi_nz]
        _ = finv (1 + iUnit) * (1 + iUnit) := by rw [fone_mul]
        _ = 1 := finv_mul_cancel h1pi_nz
    have := congrArg (fun t => t * finv ((2 : F) * iUnit)) hmul
    rwa [fmul_assoc, fmul_inv_cancel h2i_nz, fmul_one, fone_mul] at this
  -- Also finv ζ is a primitive n-th root!
  have hiz_n : fpow (finv ζ) n = 1 := by
    have hc := fpow_inv_cancel hζ_nz n
    rw [hζn, fone_mul] at hc
    exact hc
  have hiz_prim : ∀ r : Nat, 0 < r → r < n → fpow (finv ζ) r ≠ 1 := by
    intro r hr0 hrn h1
    have hc := fpow_inv_cancel hζ_nz r
    rw [h1, fmul_one] at hc
    exact hprim r hr0 hrn hc
  intro a b
  unfold dot hartleyMat
  have hfact : (fun k : Fin n =>
      ((fpow ζ (a.val * k.val) + iUnit * fpow (finv ζ) (a.val * k.val)) * finv (1 + iUnit)) *
      ((fpow ζ (b.val * k.val) + iUnit * fpow (finv ζ) (b.val * k.val)) * finv (1 + iUnit))) =
      (fun k : Fin n => finv ((2 : F) * iUnit) *
        (fpow ζ ((a.val + b.val) * k.val) + (- fpow (finv ζ) ((a.val + b.val) * k.val)) +
         (iUnit * (fpow ζ (a.val * k.val) * fpow (finv ζ) (b.val * k.val)) +
          iUnit * (fpow (finv ζ) (a.val * k.val) * fpow ζ (b.val * k.val))))) := by
    funext k
    have h4 : ∀ p q : F, (p * finv (1 + iUnit)) * (q * finv (1 + iUnit)) =
        finv ((2 : F) * iUnit) * (p * q) := by
      intro p q
      calc (p * finv (1 + iUnit)) * (q * finv (1 + iUnit))
          = p * (finv (1 + iUnit) * (q * finv (1 + iUnit))) := fmul_assoc _ _ _
        _ = p * ((finv (1 + iUnit) * q) * finv (1 + iUnit)) := by rw [← fmul_assoc (finv (1 + iUnit)) q (finv (1 + iUnit))]
        _ = p * ((q * finv (1 + iUnit)) * finv (1 + iUnit)) := by rw [fmul_comm (finv (1 + iUnit)) q]
        _ = p * (q * (finv (1 + iUnit) * finv (1 + iUnit))) := by rw [fmul_assoc q (finv (1 + iUnit)) (finv (1 + iUnit))]
        _ = (p * q) * finv ((2 : F) * iUnit) := by rw [← fmul_assoc, hinv_sq]
        _ = finv ((2 : F) * iUnit) * (p * q) := fmul_comm _ _
    rw [h4]
    congr 1
    let z1 := fpow ζ (a.val * k.val)
    let iz1 := fpow (finv ζ) (a.val * k.val)
    let z2 := fpow ζ (b.val * k.val)
    let iz2 := fpow (finv ζ) (b.val * k.val)
    have hz12 : fpow ζ ((a.val + b.val) * k.val) = z1 * z2 := by
      rw [Nat.add_mul, fpow_add]
    have hiz12 : fpow (finv ζ) ((a.val + b.val) * k.val) = iz1 * iz2 := by
      rw [Nat.add_mul, fpow_add]
    rw [hz12, hiz12]
    change (z1 + iUnit * iz1) * (z2 + iUnit * iz2) =
           z1 * z2 + -(iz1 * iz2) + (iUnit * (z1 * iz2) + iUnit * (iz1 * z2))
    rw [fright_distrib, fleft_distrib, fleft_distrib]
    have ht2 : z1 * (iUnit * iz2) = iUnit * (z1 * iz2) := by
      rw [← fmul_assoc, fmul_comm z1 iUnit, fmul_assoc]
    have ht3 : (iUnit * iz1) * z2 = iUnit * (iz1 * z2) := fmul_assoc _ _ _
    have ht4 : (iUnit * iz1) * (iUnit * iz2) = -(iz1 * iz2) := by
      calc (iUnit * iz1) * (iUnit * iz2)
          = iUnit * (iz1 * (iUnit * iz2)) := fmul_assoc _ _ _
        _ = iUnit * ((iz1 * iUnit) * iz2) := by rw [← fmul_assoc iz1 iUnit iz2]
        _ = iUnit * ((iUnit * iz1) * iz2) := by rw [fmul_comm iz1 iUnit]
        _ = iUnit * (iUnit * (iz1 * iz2)) := by rw [fmul_assoc iUnit iz1 iz2]
        _ = (iUnit * iUnit) * (iz1 * iz2) := (fmul_assoc _ _ _).symm
        _ = (-1) * (iz1 * iz2) := by rw [hi]
        _ = -(iz1 * iz2) := by rw [fneg_mul, fone_mul]
    rw [ht2, ht3, ht4]
    rw [fadd_assoc (z1 * z2) (iUnit * (z1 * iz2)) (iUnit * (iz1 * z2) + -(iz1 * iz2)),
        fadd_comm (iUnit * (z1 * iz2)) (iUnit * (iz1 * z2) + -(iz1 * iz2)),
        fadd_assoc (iUnit * (iz1 * z2)) (-(iz1 * iz2)) (iUnit * (z1 * iz2)),
        fadd_comm (-(iz1 * iz2)) (iUnit * (z1 * iz2)),
        ← fadd_assoc (iUnit * (iz1 * z2)) (iUnit * (z1 * iz2)) (-(iz1 * iz2)),
        ← fadd_assoc (z1 * z2) (iUnit * (iz1 * z2) + iUnit * (z1 * iz2)) (-(iz1 * iz2)),
        fadd_comm (iUnit * (iz1 * z2)) (iUnit * (z1 * iz2)),
        fadd_assoc (z1 * z2) (iUnit * (z1 * iz2) + iUnit * (iz1 * z2)) (-(iz1 * iz2)),
        fadd_comm (iUnit * (z1 * iz2) + iUnit * (iz1 * z2)) (-(iz1 * iz2)),
        ← fadd_assoc (z1 * z2) (-(iz1 * iz2))]
  rw [hfact, finSum_smul_left, finSum_add, finSum_add, finSum_neg,
      finSum_pow_root_mod n hn_pos ζ hζn hprim (a.val + b.val),
      finSum_pow_root_mod n hn_pos (finv ζ) hiz_n hiz_prim (a.val + b.val),
      fadd_neg_cancel, fzero_add, finSum_add, finSum_smul_left, finSum_smul_left]
  -- Now evaluate ∑ ζ^{a k} (ζ^{-1})^{b k} and ∑ (ζ^{-1})^{a k} ζ^{b k}:
  -- Notice ζ^{a k} ζ^{-b k} = ζ^{((a + (n - b%n)) * k) % ...}! Even simpler:
  -- For a = b: ζ^{ak} * (finv ζ)^{ak} = 1, so sum = natCastF n!
  -- For a ≠ b: write a < b or b < a! If b < a, ζ^{ak} * (finv ζ)^{bk} = ζ^{(a-b)k}, and 0 < a-b < n!
  have hcross : ∀ x y : Fin n,
      finSum n (fun k : Fin n => fpow ζ (x.val * k.val) * fpow (finv ζ) (y.val * k.val)) =
      if x = y then natCastF n else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      have h1 : (fun k : Fin n => fpow ζ (x.val * k.val) * fpow (finv ζ) (x.val * k.val)) = (fun _ => 1) := by
        funext k; exact fpow_inv_cancel hζ_nz (x.val * k.val)
      rw [h1, finSum_const, fmul_one]
    · simp only [hxy, ite_false]
      by_cases hlt : y.val < x.val
      · have hfn : (fun k : Fin n => fpow ζ (x.val * k.val) * fpow (finv ζ) (y.val * k.val)) =
            (fun k : Fin n => fpow ζ ((x.val - y.val) * k.val)) := by
          funext k
          have hx_eq : x.val * k.val = (x.val - y.val) * k.val + y.val * k.val := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [hx_eq, fpow_add, fmul_assoc, fpow_inv_cancel hζ_nz (y.val * k.val), fmul_one]
        rw [hfn, finSum_pow_root_mod n hn_pos ζ hζn hprim (x.val - y.val)]
        have hmod : (x.val - y.val) % n ≠ 0 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [hmod]
      · have hlt2 : x.val < y.val := by
          have hne_v : x.val ≠ y.val := fun h => hxy (Fin.ext h)
          omega
        have hfn : (fun k : Fin n => fpow ζ (x.val * k.val) * fpow (finv ζ) (y.val * k.val)) =
            (fun k : Fin n => fpow (finv ζ) ((y.val - x.val) * k.val)) := by
          funext k
          have hy_eq : y.val * k.val = x.val * k.val + (y.val - x.val) * k.val := by
            rw [← Nat.add_mul]; congr 1; omega
          rw [hy_eq, fpow_add, ← fmul_assoc, fpow_inv_cancel hζ_nz (x.val * k.val), fone_mul]
        rw [hfn, finSum_pow_root_mod n hn_pos (finv ζ) hiz_n hiz_prim (y.val - x.val)]
        have hmod : (y.val - x.val) % n ≠ 0 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [hmod]
  have hswap : finSum n (fun k : Fin n => fpow (finv ζ) (a.val * k.val) * fpow ζ (b.val * k.val)) =
      finSum n (fun k : Fin n => fpow ζ (b.val * k.val) * fpow (finv ζ) (a.val * k.val)) := by
    apply finSum_congr; intro k; exact fmul_comm _ _
  rw [hswap, hcross a b, hcross b a]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    rw [← fleft_distrib, ← ftwo_mul (natCastF n),
        ← fmul_assoc iUnit (2 : F) (natCastF n), fmul_comm iUnit (2 : F),
        ← fmul_assoc (finv ((2 : F) * iUnit)) ((2 : F) * iUnit) (natCastF n),
        finv_mul_cancel h2i_nz, fone_mul]
  · have hba : b ≠ a := fun h => hab h.symm
    simp [hab, hba, fmul_zero, fadd_zero]

theorem hartley_nowhere_zero (h2 : (2 : F) ≠ 0) (n : Nat) (hn_pos : 0 < n) (hn4 : ¬ (4 ∣ n))
    (ζ iUnit : F) (hζn : fpow ζ n = 1) (hprim : ∀ r : Nat, 0 < r → r < n → fpow ζ r ≠ 1)
    (hi : iUnit * iUnit = -1) :
    IsNowhereZero F n (hartleyMat F n ζ iUnit) := by
  have hζ_nz : ζ ≠ 0 := by
    intro h0
    have : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases this with ⟨m, rfl⟩
    have h1 : fpow ζ (m + 1) = 0 := by unfold fpow; rw [h0, fzero_mul]
    rw [h1] at hζn
    exact fzero_ne_one hζn
  have hi_nz : iUnit ≠ 0 := by
    intro h0; rw [h0, fzero_mul] at hi; exact fneg_ne_zero fone_ne_zero hi.symm
  have h1pi_nz : (1 : F) + iUnit ≠ 0 := by
    intro h0
    have h1 : iUnit = -1 := (fneg_eq_of_add_eq_zero h0).symm
    rw [h1, fneg_mul_neg, fmul_one] at hi
    exact h2 (by
      have h := congrArg (fun t => t + 1) hi
      rw [fneg_add_cancel, ← ftwo_eq] at h
      exact h)
  intro j k h0
  unfold hartleyMat at h0
  cases fmul_eq_zero_iff.mp h0 with
  | inr hinv0 => exact finv_ne_zero h1pi_nz hinv0
  | inl hnum0 =>
    let m := j.val * k.val
    have hm1 : fpow ζ m = -(iUnit * fpow (finv ζ) m) :=
      (fneg_eq_of_add_eq_zero (by rw [fadd_comm]; exact hnum0)).symm
    have h2m : fpow ζ (2 * m) = -iUnit := by
      rw [Nat.two_mul, fpow_add]
      have hsq := congrArg (fun t => t * fpow ζ m) hm1
      rw [hsq, fneg_mul, fmul_assoc, fmul_comm (fpow (finv ζ) m) (fpow ζ m),
          fpow_inv_cancel hζ_nz m, fmul_one]
    have h4m : fpow ζ (2 * (2 * m)) = -1 := by
      rw [Nat.two_mul, fpow_add, h2m, fneg_mul_neg, hi]
    have h8m : fpow ζ (4 * (2 * m)) = 1 := by
      have h4_eq : 4 * (2 * m) = 2 * (2 * (2 * m)) := by omega
      rw [h4_eq, Nat.two_mul, fpow_add, h4m, fneg_mul_neg, fmul_one]
    have hm1_ne1 : (-1 : F) ≠ 1 := fun h => h2 (by rw [ftwo_eq]; have := congrArg (fun t => t + 1) h.symm; rwa [fneg_add_cancel] at this)
    have hmod_eq_one : ∀ a : Nat, fpow ζ (a % n) = fpow ζ a := by
      intro a
      have ha : a = n * (a / n) + a % n := by have := Nat.div_add_mod a n; omega
      have h1q : fpow (1 : F) (a / n) = 1 := by
        clear hnum0 hm1 h2m h4m h8m hm1_ne1
        induction (a / n) with
        | zero => rfl
        | succ q ih => unfold fpow; rw [ih, fone_mul]
      have h1 : fpow ζ a = fpow ζ (n * (a / n) + a % n) := congrArg (fpow ζ) ha
      rw [h1, fpow_add, fpow_mul, hζn, h1q, fone_mul]
    have hmod2 : (2 * (2 * m)) % n ≠ 0 := by
      intro h0
      have hpow := hmod_eq_one (2 * (2 * m))
      rw [h0, h4m] at hpow
      exact hm1_ne1 hpow.symm
    have hmod4 : (4 * (2 * m)) % n = 0 := by
      by_cases h0 : (4 * (2 * m)) % n = 0
      · exact h0
      · exfalso
        have hlt : (4 * (2 * m)) % n < n := Nat.mod_lt _ hn_pos
        have hpos : 0 < (4 * (2 * m)) % n := Nat.pos_of_ne_zero h0
        have hpow := hmod_eq_one (4 * (2 * m))
        rw [h8m] at hpow
        exact hprim _ hpos hlt hpow
    -- Let t = (2 * (2 * m)) % n. Then 0 < t < n and (2 * t) % n = 0, so 2 * t = n!
    let t := (2 * (2 * m)) % n
    have ht_pos : 0 < t := Nat.pos_of_ne_zero hmod2
    have ht_lt : t < n := Nat.mod_lt _ hn_pos
    have h2t_mod : (2 * t) % n = 0 := by
      have h2t_eq : (2 * t) % n = (2 * (2 * (2 * m))) % n := by
        have h1 : 2 * (2 * (2 * m)) = 2 * (n * ((2 * (2 * m)) / n) + t) := by
          congr 1; exact (Nat.div_add_mod (2 * (2 * m)) n).symm
        rw [h1, Nat.mul_add, ← Nat.mul_assoc 2 n _, Nat.mul_comm 2 n, Nat.mul_assoc n 2 _,
            Nat.mul_add_mod]
      rw [h2t_eq]
      have : 2 * (2 * (2 * m)) = 4 * (2 * m) := by omega
      rw [this]
      exact hmod4
    have hn_eq_2t : n = 2 * t := by
      obtain ⟨q, hq⟩ : ∃ q, 2 * t = n * q := ⟨(2 * t) / n, by have := Nat.div_add_mod (2 * t) n; omega⟩
      have hq1 : q = 1 := by
        by_cases hq0 : q = 0
        · rw [hq0, Nat.mul_zero] at hq; omega
        · by_cases hq2 : q ≥ 2
          · have : n * q ≥ n * 2 := Nat.mul_le_mul_left n hq2
            omega
          · omega
      rw [hq1, Nat.mul_one] at hq
      exact hq.symm
    -- Now 2 * (2 * m) = n * q + t = 2 * t * q + t = t * (2 * q + 1), so t is even!
    let q := (2 * (2 * m)) / n
    have hdiv : 2 * (2 * m) = n * q + t := (Nat.div_add_mod (2 * (2 * m)) n).symm
    rw [hn_eq_2t] at hdiv
    have ht_even : t % 2 = 0 := by
      by_cases ho : t % 2 = 1
      · exfalso
        have hmul_odd : ((2 * t * q + t) % 2) = 1 := by
          rw [Nat.mul_assoc 2 t q, Nat.mul_add_mod]
          exact ho
        rw [← hdiv] at hmul_odd
        have h0 : (2 * (2 * m)) % 2 = 0 := by rw [Nat.mul_mod]; simp
        rw [h0] at hmul_odd
        cases hmul_odd
      · omega
    exact hn4 ⟨t / 2, by omega⟩

end HartleyDFT

end Char2AndHartleyClassification
