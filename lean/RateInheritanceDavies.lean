/-
  RateInheritanceDavies.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2025-1D8QJ84MY09CNBJ8 (v2):
  "Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes,
   Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons"

  Zero Mathlib, zero sorry, zero native_decide, -DwarningAsError=true.
  All axioms strictly within [propext, Classical.choice, Quot.sound].
-/

namespace RateInheritanceDavies

/-! ## Part 1: Exact Ordered Rational Field `RatQ` and Finite Sums -/

structure RawQ where
  num : Int
  den : Int
  hpos : 0 < den

def rawEquiv (a b : RawQ) : Prop :=
  a.num * b.den = b.num * a.den

private theorem rawEquiv_refl (a : RawQ) : rawEquiv a a := rfl
private theorem rawEquiv_symm {a b : RawQ} (h : rawEquiv a b) : rawEquiv b a := h.symm

private theorem rawEquiv_trans {a b c : RawQ} (hab : rawEquiv a b) (hbc : rawEquiv b c) :
    rawEquiv a c := by
  unfold rawEquiv at *
  have h1 : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.hpos) h1

instance rawSetoid : Setoid RawQ where
  r := rawEquiv
  iseqv := ⟨rawEquiv_refl, rawEquiv_symm, rawEquiv_trans⟩

instance (a b : RawQ) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def RatQ : Type := Quotient rawSetoid

namespace RatQ

def mk (n d : Int) (hd : 0 < d) : RatQ := Quotient.mk rawSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : RatQ := mk n 1 (by omega)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.hpos⟩
def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩
def rawAbs (a : RawQ) : RawQ :=
  if a.num < 0 then ⟨-a.num, a.den, a.hpos⟩ else a

private theorem rawAdd_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold rawEquiv rawAdd at *
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
        rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

private theorem rawNeg_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawNeg a) (rawNeg b) := by
  unfold rawEquiv rawNeg at *; rw [Int.neg_mul, Int.neg_mul, h]

private theorem rawMul_wd (a₁ a₂ b₁ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawEquiv (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold rawEquiv rawMul at *
  calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by ac_rfl
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by ac_rfl

private theorem rawInv_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawInv a) (rawInv b) := by
  unfold rawEquiv rawInv at *
  have ha_pos := a.hpos
  have hb_pos := b.hpos
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hp : 0 < b.num * a.den := by rw [← h]; exact Int.mul_pos ha1 hb_pos
      cases Int.lt_trichotomy 0 b.num with
      | inl hlt => exact hlt
      | inr hge =>
        have hle : b.num ≤ 0 := by omega
        have hnp : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    simp only [ha1, hb1, ↓reduceDIte]
    rw [Int.mul_comm a.den b.num, ← h, Int.mul_comm a.num b.den]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (0 < b.num) := by
        intro hp
        have hpos : 0 < b.num * a.den := Int.mul_pos hp ha_pos
        have hneg : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
        omega
      have hb2 : b.num < 0 := by
        have hneg : b.num * a.den < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha2 hb_pos
        cases Int.lt_trichotomy b.num 0 with
        | inl hlt => exact hlt
        | inr hge =>
          have hnn : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
          omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, ← h, Int.mul_comm a.num b.den]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with h0 | h0
        · exact h0
        · omega
      simp only [ha0, hb0, Int.lt_irrefl, ↓reduceDIte]

private theorem rawAbs_wd (a b : RawQ) (h : rawEquiv a b) : rawEquiv (rawAbs a) (rawAbs b) := by
  unfold rawEquiv rawAbs at *
  have ha_pos := a.hpos
  have hb_pos := b.hpos
  by_cases ha : a.num < 0
  · have hb : b.num < 0 := by
      have hneg : b.num * a.den < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha hb_pos
      cases Int.lt_trichotomy b.num 0 with
      | inl hlt => exact hlt
      | inr hge =>
        have hnn : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
        omega
    simp only [ha, hb, ↓reduceIte]
    rw [Int.neg_mul, Int.neg_mul, h]
  · have hb : ¬ (b.num < 0) := by
      intro hlt
      have hneg : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos hlt ha_pos
      have hnn : 0 ≤ a.num * b.den := Int.mul_nonneg (by omega) (by omega)
      omega
    simp only [ha, hb, ↓reduceIte]
    exact h

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawAdd a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawAdd_wd a₁ a₂ b₁ b₂ ha hb))
def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawNeg a))
    (fun a b h => Quotient.sound (rawNeg_wd a b h))
def sub (x y : RatQ) : RatQ := add x (neg y)
def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk rawSetoid (rawMul a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (rawMul_wd a₁ a₂ b₁ b₂ ha hb))
def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawInv a))
    (fun a b h => Quotient.sound (rawInv_wd a b h))
def div (x y : RatQ) : RatQ := mul x (inv y)
def abs : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk rawSetoid (rawAbs a))
    (fun a b h => Quotient.sound (rawAbs_wd a b h))

private def rawLe (a b : RawQ) : Prop := a.num * b.den ≤ b.num * a.den

private theorem rawLe_wd (a₁ b₁ a₂ b₂ : RawQ) (ha : rawEquiv a₁ a₂) (hb : rawEquiv b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  unfold rawLe rawEquiv at *
  apply propext
  have hpos1 : 0 < a₂.den * b₂.den := Int.mul_pos a₂.hpos b₂.hpos
  have hpos2 : 0 < a₁.den * b₁.den := Int.mul_pos a₁.hpos b₁.hpos
  constructor
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a₂.den * b₂.den by omega)
    have hl : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
    have hr : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ a₁.den * b₁.den by omega)
    have hl : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
      calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
          = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by rw [← ha]
        _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by ac_rfl
    have hr : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
          = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by rw [← hb]
        _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by ac_rfl
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1

def le : RatQ → RatQ → Prop := Quotient.lift₂ rawLe rawLe_wd
def lt (x y : RatQ) : Prop := le x y ∧ x ≠ y

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩

theorem add_comm (x y : RatQ) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den])

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
    rw [Int.mul_assoc a.den b.den c.den]; congr 1
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]; congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl)

theorem mul_comm (x y : RatQ) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den); ac_rfl)

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den); ac_rfl)

instance : Std.Associative (α := RatQ) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := RatQ) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := RatQ) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := RatQ) (· * ·) := ⟨mul_comm⟩

theorem zero_add (x : RatQ) : 0 + x = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den); simp)
theorem add_zero (x : RatQ) : x + 0 = x := by rw [add_comm, zero_add]
theorem add_left_neg (x : RatQ) : -x + x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (-a.num * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])
theorem add_right_neg (x : RatQ) : x + -x = 0 := by rw [add_comm, add_left_neg]
theorem sub_eq_add_neg (x y : RatQ) : x - y = x + -y := rfl
theorem sub_self (x : RatQ) : x - x = 0 := add_right_neg x
theorem neg_zero : -(0 : RatQ) = 0 := Quotient.sound (by show (-0 : Int) * 1 = 0 * 1; omega)
theorem neg_neg (x : RatQ) : -(-x) = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (-(-a.num)) * a.den = a.num * a.den; rw [Int.neg_neg])
theorem neg_add (x y : RatQ) : -(x + y) = -x + -y :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
         ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul])
theorem one_mul (x : RatQ) : 1 * x = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (1 * a.num) * a.den = a.num * (1 * a.den); simp)
theorem mul_one (x : RatQ) : x * 1 = x := by rw [mul_comm, one_mul]
theorem zero_mul (x : RatQ) : 0 * x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (0 * a.num) * 1 = 0 * (1 * a.den); simp)
theorem mul_zero (x : RatQ) : x * 0 = 0 := by rw [mul_comm, zero_mul]
theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
    rw [Int.neg_mul])
theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_mul_neg (x y : RatQ) : (-x) * (-y) = x * y := by rw [neg_mul, mul_neg, neg_neg]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1 <;> ac_rfl)
theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]
theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.inductionOn with
  | h a =>
    have hne : a.num ≠ 0 := fun h0 =>
      hx (Quotient.sound (by show a.num * 1 = 0 * a.den; simp [h0]))
    apply Quotient.sound
    show (a.num * (rawInv a).num) * 1 = 1 * (a.den * (rawInv a).den)
    unfold rawInv
    by_cases h1 : 0 < a.num
    · simp only [h1, ↓reduceDIte]; ac_rfl
    · have h2 : a.num < 0 := by omega
      simp only [h1, h2, ↓reduceDIte]
      rw [Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by rw [mul_comm, mul_inv_cancel hx]
theorem div_mul_cancel {x y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  show (x * inv y) * y = x; rw [mul_assoc, inv_mul_cancel hy, mul_one]
theorem mul_div_cancel {x y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  show (x * y) * inv y = x; rw [mul_assoc, mul_inv_cancel hy, mul_one]
theorem div_one (x : RatQ) : x / 1 = x := by
  show x * inv 1 = x
  have hi1 : inv 1 = 1 := Quotient.sound (by
    show (rawInv ⟨1, 1, by omega⟩).num * 1 = 1 * (rawInv ⟨1, 1, by omega⟩).den
    unfold rawInv; simp)
  rw [hi1, mul_one]

theorem le_refl (x : RatQ) : x ≤ x :=
  Quotient.inductionOn x fun a => Int.le_refl (a.num * a.den)

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
  induction z using Quotient.inductionOn with | h c =>
    have hmul1 := Int.mul_le_mul_of_nonneg_right hxy (show 0 ≤ c.den by have := c.hpos; omega)
    have hmul2 := Int.mul_le_mul_of_nonneg_right hyz (show 0 ≤ a.den by have := a.hpos; omega)
    have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
      calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
        _ ≤ (b.num * a.den) * c.den := hmul1
        _ = (b.num * c.den) * a.den := by ac_rfl
        _ ≤ (c.num * b.den) * a.den := hmul2
        _ = (c.num * a.den) * b.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right h3 b.hpos

instance : Trans (· ≤ · : RatQ → RatQ → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

theorem le_antisymm {x y : RatQ} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    exact Quotient.sound (by
      have h1' : a.num * b.den ≤ b.num * a.den := h1
      have h2' : b.num * a.den ≤ a.num * b.den := h2
      show a.num * b.den = b.num * a.den; omega)

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    show a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den; omega

theorem lt_of_lt_of_le {x y z : RatQ} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_of_le_of_lt {x y z : RatQ} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction a using Quotient.inductionOn with | h p =>
  induction b using Quotient.inductionOn with | h q =>
  induction c using Quotient.inductionOn with | h r =>
  induction d using Quotient.inductionOn with | h s =>
    show (p.num * r.den + r.num * p.den) * (q.den * s.den) ≤
         (q.num * s.den + s.num * q.den) * (p.den * r.den)
    have t1 := Int.mul_le_mul_of_nonneg_right h1
      (show 0 ≤ r.den * s.den by have := Int.mul_pos r.hpos s.hpos; omega)
    have t2 := Int.mul_le_mul_of_nonneg_right h2
      (show 0 ≤ p.den * q.den by have := Int.mul_pos p.hpos q.hpos; omega)
    have hsum := Int.add_le_add t1 t2
    have hl : (p.num * r.den + r.num * p.den) * (q.den * s.den) =
              (p.num * q.den) * (r.den * s.den) + (r.num * s.den) * (p.den * q.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    have hr' : (q.num * s.den + s.num * q.den) * (p.den * r.den) =
               (q.num * p.den) * (r.den * s.den) + (s.num * r.den) * (p.den * q.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [hl, hr']; exact hsum

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    show 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
    have ha : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := hx; omega
    have hb : 0 ≤ b.num := by have : 0 * b.den ≤ b.num * 1 := hy; omega
    rw [Int.zero_mul, Int.mul_one]; exact Int.mul_nonneg ha hb

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  intro heq
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    have ha : a.num ≠ 0 := fun h0 =>
      hx.2 (Quotient.sound (by show a.num * 1 = 0 * a.den; simp [h0])).symm
    have hb : b.num ≠ 0 := fun h0 =>
      hy.2 (Quotient.sound (by show b.num * 1 = 0 * b.den; simp [h0])).symm
    have hab : a.num * b.num = 0 := by
      have hq := Quotient.exact heq
      change 0 * (a.den * b.den) = (a.num * b.num) * 1 at hq; omega
    rcases Int.mul_eq_zero.mp hab with h0 | h0
    · exact ha h0
    · exact hb h0

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  induction x using Quotient.inductionOn with | h a =>
    have ha_ge : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := hx.1; omega
    have ha_ne : a.num ≠ 0 := fun h0 =>
      hx.2 (Quotient.sound (by show a.num * 1 = 0 * a.den; simp [h0])).symm
    have ha_pos : 0 < a.num := by omega
    constructor
    · show 0 * (rawInv a).den ≤ (rawInv a).num * 1
      unfold rawInv; simp only [ha_pos, ↓reduceDIte]; have := a.hpos; omega
    · intro h0
      have hq := Quotient.exact h0
      change 0 * (rawInv a).den = (rawInv a).num * 1 at hq
      unfold rawInv at hq; simp only [ha_pos, ↓reduceDIte] at hq
      have := a.hpos; omega

theorem ne_zero_of_pos {x : RatQ} (hx : 0 < x) : x ≠ 0 := fun h => hx.2 h.symm
theorem pos_of_pos_le {x y : RatQ} (hx : 0 < x) (hxy : x ≤ y) : 0 < y :=
  ⟨le_trans hx.1 hxy, fun h0 => hx.2 (le_antisymm hx.1 (by rw [← h0] at hxy; exact hxy))⟩

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  induction x using Quotient.inductionOn with | h a =>
    show 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
    rw [Int.zero_mul, Int.mul_one]
    by_cases h : 0 ≤ a.num
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a.num := by omega
      have : (-a.num) * (-a.num) = a.num * a.num := by rw [Int.neg_mul_neg]
      rw [← this]; exact Int.mul_nonneg h' h'

theorem sub_nonneg_of_le {x y : RatQ} (h : x ≤ y) : 0 ≤ y - x := by
  have h1 := add_le_add h (le_refl (-x)); rw [add_right_neg] at h1; exact h1

theorem le_of_sub_nonneg {x y : RatQ} (h : 0 ≤ y - x) : x ≤ y := by
  have h1 := add_le_add h (le_refl x)
  rw [zero_add, sub_eq_add_neg, add_assoc, add_left_neg, add_zero] at h1; exact h1

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  apply le_of_sub_nonneg; rw [← mul_sub]; exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hc h

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  refine ⟨mul_le_mul_of_nonneg_left hc.1 h.1, ?_⟩
  intro heq
  have h1 := congrArg (fun t => inv c * t) heq
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_zero_of_pos hc), one_mul, one_mul] at h1
  exact h.2 h1

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hc h

theorem le_div_of_mul_le {a b c : RatQ} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 := mul_le_mul_of_nonneg_right (inv_pos hc).1 h
  rw [mul_assoc, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1; exact h1

theorem div_le_of_le_mul {a b c : RatQ} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 := mul_le_mul_of_nonneg_right (inv_pos hc).1 h
  rw [mul_assoc, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1; exact h1

theorem div_lt_of_lt_mul {a b c : RatQ} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  have h1 := mul_lt_mul_of_pos_right (inv_pos hc) h
  rw [mul_assoc, mul_inv_cancel (ne_zero_of_pos hc), mul_one] at h1; exact h1

theorem div_le_div_of_le_left {a b c : RatQ} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right (inv_pos hc).1 h

theorem div_le_div_of_le_right {a b c : RatQ} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := pos_of_pos_le hb hbc
  apply div_le_of_le_mul hc
  have h1 : a / b * b = a := div_mul_cancel (ne_zero_of_pos hb)
  have h2 : 0 ≤ a / b := mul_nonneg ha (inv_pos hb).1
  calc a = a / b * b := h1.symm
    _ ≤ a / b * c := mul_le_mul_of_nonneg_left h2 hbc

theorem abs_nonneg (x : RatQ) : 0 ≤ abs x := by
  induction x using Quotient.inductionOn with | h a =>
    show 0 * (rawAbs a).den ≤ (rawAbs a).num * 1
    unfold rawAbs
    by_cases h : a.num < 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

theorem abs_sq (x : RatQ) : abs x * abs x = x * x := by
  induction x using Quotient.inductionOn with | h a =>
    apply Quotient.sound
    show ((rawAbs a).num * (rawAbs a).num) * (a.den * a.den) =
         (a.num * a.num) * ((rawAbs a).den * (rawAbs a).den)
    unfold rawAbs
    by_cases h : a.num < 0
    · simp only [h, ↓reduceIte, Int.neg_mul_neg]
    · simp only [h, ↓reduceIte]

theorem abs_neg (x : RatQ) : abs (-x) = abs x := by
  induction x using Quotient.inductionOn with | h a =>
    apply Quotient.sound
    show (rawAbs (rawNeg a)).num * (rawAbs a).den = (rawAbs a).num * (rawAbs (rawNeg a)).den
    unfold rawAbs rawNeg
    by_cases ha : a.num < 0
    · have hna : ¬ (-a.num < 0) := by omega
      simp only [ha, hna, ↓reduceIte]
    · by_cases ha0 : a.num = 0
      · simp only [ha0, Int.neg_zero, Int.lt_irrefl, ↓reduceIte]
      · have hna : -a.num < 0 := by omega
        simp only [ha, hna, ↓reduceIte, Int.neg_neg]

theorem abs_mul (x y : RatQ) : abs (x * y) = abs x * abs y := by
  induction x using Quotient.inductionOn with | h a =>
  induction y using Quotient.inductionOn with | h b =>
    apply Quotient.sound
    show (rawAbs (rawMul a b)).num * ((rawAbs a).den * (rawAbs b).den) =
         ((rawAbs a).num * (rawAbs b).num) * (rawAbs (rawMul a b)).den
    unfold rawAbs rawMul
    by_cases ha : a.num < 0 <;> by_cases hb : b.num < 0
    · have hab : ¬ (a.num * b.num < 0) := by
        have hp := Int.mul_pos (show 0 < -a.num by omega) (show 0 < -b.num by omega)
        rw [Int.neg_mul_neg] at hp; omega
      simp only [ha, hb, hab, ↓reduceIte, Int.neg_mul_neg]
    · by_cases hb0 : b.num = 0
      · simp only [ha, hb0, Int.mul_zero, Int.lt_irrefl, ↓reduceIte, Int.zero_mul]
      · have hab : a.num * b.num < 0 := Int.mul_neg_of_neg_of_pos ha (by omega)
        simp only [ha, hb, hab, ↓reduceIte, Int.neg_mul]
    · by_cases ha0 : a.num = 0
      · simp only [hb, ha0, Int.zero_mul, Int.lt_irrefl, ↓reduceIte]
      · have hab : a.num * b.num < 0 := Int.mul_neg_of_pos_of_neg (by omega) hb
        simp only [ha, hb, hab, ↓reduceIte, Int.mul_neg]
    · have hab : ¬ (a.num * b.num < 0) := by
        have hnn := Int.mul_nonneg (show 0 ≤ a.num by omega) (show 0 ≤ b.num by omega)
        omega
      simp only [ha, hb, hab, ↓reduceIte]

theorem abs_two : abs (2 : RatQ) = 2 := Quotient.sound (by
  show (rawAbs ⟨2, 1, by omega⟩).num * 1 = 2 * (rawAbs ⟨2, 1, by omega⟩).den
  unfold rawAbs; simp)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : RatQ) < ofNat n := by
  constructor
  · show (0 : Int) * 1 ≤ (n : Int) * 1; omega
  · intro heq
    have hq := Quotient.exact heq
    change (0 : Int) * 1 = (n : Int) * 1 at hq; omega

theorem ofNat_succ (n : Nat) : ofNat (n + 1) = ofNat n + 1 := by
  apply Quotient.sound
  show ((n + 1 : Nat) : Int) * (1 * 1) = ((n : Int) * 1 + 1 * 1) * 1
  omega

/-- Theorem 1: AM-GM inequality `2 * a * b ≤ a^2 + b^2` over `RatQ`. -/
theorem am_gm_two (a b : RatQ) : (2 : RatQ) * (a * b) ≤ a * a + b * b := by
  apply le_of_sub_nonneg
  have hsq : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have h2 : (2 : RatQ) = 1 + 1 := Quotient.sound (by
    show (2 : Int) * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
  have hdiff : a * a + b * b - (2 : RatQ) * (a * b) = (a - b) * (a - b) := by
    rw [sub_mul, mul_sub, mul_sub, mul_comm b a, h2, right_distrib, one_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
    ac_rfl
  rw [hdiff]; exact hsq

/-- Theorem 2: Signed AM-GM inequality `2 * |a * b| ≤ a^2 + b^2` over `RatQ`. -/
theorem abs_two_mul_le_sum_sq (a b : RatQ) : (2 : RatQ) * abs (a * b) ≤ a * a + b * b := by
  rw [abs_mul, ← abs_sq a, ← abs_sq b]
  exact am_gm_two (abs a) (abs b)

end RatQ

/-! ### Finite sums `finSum` over `Fin n` -/

def finSum : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero : {n : Nat} → finSum (fun _ : Fin n => (0 : RatQ)) = 0
  | 0 => rfl
  | n + 1 => by simp only [finSum, finSum_zero, RatQ.add_zero]

theorem finSum_add : {n : Nat} → (f g : Fin n → RatQ) →
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (RatQ.add_zero 0).symm
  | n + 1, f, g => by simp only [finSum, finSum_add]; ac_rfl

theorem finSum_mul_left : {n : Nat} → (c : RatQ) → (f : Fin n → RatQ) →
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => (RatQ.mul_zero c).symm
  | n + 1, c, f => by simp only [finSum, finSum_mul_left, RatQ.left_distrib]

theorem finSum_mul_right : {n : Nat} → (f : Fin n → RatQ) → (c : RatQ) →
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => (RatQ.zero_mul c).symm
  | n + 1, f, c => by simp only [finSum, finSum_mul_right, RatQ.right_distrib]

/-- Theorem 3: Monotonicity of finite sums over `Fin n`. -/
theorem finSum_le_finSum : {n : Nat} → {f g : Fin n → RatQ} →
    (∀ i, f i ≤ g i) → finSum f ≤ finSum g
  | 0, _, _, _ => RatQ.le_refl 0
  | n + 1, _, _, h =>
    RatQ.add_le_add (finSum_le_finSum (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  have h1 := finSum_le_finSum h; rw [finSum_zero] at h1; exact h1

/-- Theorem 4: Discrete pigeonhole principle — every nonempty finite sequence contains an
    entry at most its arithmetic mean: `∃ k, n * f k ≤ ∑_i f i`. -/
theorem finSum_exists_le_avg : {n : Nat} → (hn : 0 < n) → (f : Fin n → RatQ) →
    ∃ k : Fin n, RatQ.ofNat n * f k ≤ finSum f
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, f => ⟨⟨0, by omega⟩, by
      simp only [finSum, RatQ.zero_add]
      have h1 : RatQ.ofNat 1 = 1 := rfl
      rw [h1, RatQ.one_mul]; exact RatQ.le_refl _⟩
  | n + 2, _, f => by
    have hprev := finSum_exists_le_avg (n := n + 1) (by omega) (fun i => f i.castSucc)
    rcases hprev with ⟨k, hk⟩
    let last : Fin (n + 2) := ⟨n + 1, by omega⟩
    cases RatQ.le_total (f k.castSucc) (f last) with
    | inl hle =>
      refine ⟨k.castSucc, ?_⟩
      change RatQ.ofNat (n + 1 + 1) * f k.castSucc ≤ finSum (fun i : Fin (n + 1) => f i.castSucc) + f last
      rw [RatQ.ofNat_succ (n + 1), RatQ.right_distrib, RatQ.one_mul]
      exact RatQ.add_le_add hk hle
    | inr hle =>
      refine ⟨last, ?_⟩
      change RatQ.ofNat (n + 1 + 1) * f last ≤ finSum (fun i : Fin (n + 1) => f i.castSucc) + f last
      rw [RatQ.ofNat_succ (n + 1), RatQ.right_distrib, RatQ.one_mul]
      have hk' : RatQ.ofNat (n + 1) * f last ≤ RatQ.ofNat (n + 1) * f k.castSucc :=
        RatQ.mul_le_mul_of_nonneg_left (RatQ.ofNat_pos (by omega)).1 hle
      exact RatQ.add_le_add (RatQ.le_trans hk' hk) (RatQ.le_refl _)

/-! ## Part 2: Finite-Dimensional Real Matrices, KMS Inner Product, and Strict-Secular Davies Form -/

abbrev Mat (d : Nat) := Fin d → Fin d → RatQ

def halfQ : RatQ := RatQ.mk 1 2 (by omega)

theorem halfQ_add_halfQ : halfQ + halfQ = 1 :=
  Quotient.sound (by show (1 * 2 + 1 * 2) * 1 = 1 * (2 * 2); omega)
theorem halfQ_nonneg : (0 : RatQ) ≤ halfQ := by show (0 : Int) * 2 ≤ 1 * 1; omega
theorem halfQ_mul_double (x : RatQ) : halfQ * (x + x) = x := by
  calc halfQ * (x + x) = halfQ * x + halfQ * x := RatQ.left_distrib halfQ x x
    _ = (halfQ + halfQ) * x := (RatQ.right_distrib halfQ halfQ x).symm
    _ = 1 * x := by rw [halfQ_add_halfQ]
    _ = x := RatQ.one_mul x

def mAdd {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j + B i j
def mSub {d : Nat} (A B : Mat d) : Mat d := fun i j => A i j - B i j
def mSmul {d : Nat} (c : RatQ) (A : Mat d) : Mat d := fun i j => c * A i j
def mMul {d : Nat} (A B : Mat d) : Mat d := fun i j => finSum fun k => A i k * B k j
def mTrans {d : Nat} (A : Mat d) : Mat d := fun i j => A j i
def mComm {d : Nat} (A B : Mat d) : Mat d := mSub (mMul A B) (mMul B A)
def mId (d : Nat) : Mat d := fun i j => if i = j then 1 else 0
def mDiag {d : Nat} (v : Fin d → RatQ) : Mat d := fun i j => if i.val = j.val then v i else 0
def mPinch {d : Nat} (A : Mat d) : Mat d := fun i j => if i.val = j.val then A i j else 0
def mOff {d : Nat} (A : Mat d) : Mat d := fun i j => if i.val = j.val then 0 else A i j

def kmsInner {d : Nat} (s : Fin d → RatQ) (A B : Mat d) : RatQ :=
  finSum fun i => finSum fun j => (s i * s j) * (A i j * B i j)

def kmsNormSq {d : Nat} (s : Fin d → RatQ) (A : Mat d) : RatQ :=
  kmsInner s A A

/-- Theorem 5: Symmetry of the KMS inner product. -/
theorem kmsInner_symm {d : Nat} (s : Fin d → RatQ) (A B : Mat d) :
    kmsInner s A B = kmsInner s B A := by
  unfold kmsInner; congr 1; funext i; congr 1; funext j; rw [RatQ.mul_comm (A i j) (B i j)]

/-- Theorem 6: Nonnegativity of the KMS squared norm for nonnegative weights `s i ≥ 0`. -/
theorem kmsNormSq_nonneg {d : Nat} (s : Fin d → RatQ) (hs : ∀ i, 0 ≤ s i) (A : Mat d) :
    0 ≤ kmsNormSq s A := by
  unfold kmsNormSq kmsInner
  apply finSum_nonneg; intro i; apply finSum_nonneg; intro j
  exact RatQ.mul_nonneg (RatQ.mul_nonneg (hs i) (hs j)) (RatQ.sq_nonneg (A i j))

/-- Theorem 7: Exact KMS orthogonality of energy-pinched diagonal and off-diagonal parts,
    and Pythagorean norm decomposition `‖O‖² = ‖Δ[O]‖² + ‖O_off‖²`. -/
theorem diag_offdiag_kms_pythagoras {d : Nat} (s : Fin d → RatQ) (O : Mat d) :
    kmsInner s (mPinch O) (mOff O) = 0 ∧
    kmsNormSq s O = kmsNormSq s (mPinch O) + kmsNormSq s (mOff O) := by
  constructor
  · unfold kmsInner mPinch mOff
    have h0 : ∀ i j : Fin d, (s i * s j) * ((if i.val = j.val then O i j else 0) * (if i.val = j.val then 0 else O i j)) = 0 := by
      intro i j
      by_cases h : i.val = j.val
      · simp only [h, ↓reduceIte, RatQ.mul_zero]
      · simp only [h, ↓reduceIte, RatQ.zero_mul, RatQ.mul_zero]
    simp only [h0, finSum_zero]
  · unfold kmsNormSq kmsInner mPinch mOff
    rw [← finSum_add]; congr 1; funext i
    rw [← finSum_add]; congr 1; funext j
    by_cases h : i.val = j.val
    · simp only [h, ↓reduceIte, RatQ.mul_zero, RatQ.add_zero]
    · simp only [h, ↓reduceIte, RatQ.mul_zero, RatQ.zero_add]

def weightedDirichlet {d m : Nat} (s : Fin d → RatQ) (w : Fin m → RatQ)
    (S : Fin m → Mat d) (O : Mat d) : RatQ :=
  halfQ * finSum fun a => w a * kmsNormSq s (mComm (S a) O)

/-- Theorem 8: Termwise nonnegativity of the weighted commutator Dirichlet form. -/
theorem weightedDirichlet_nonneg {d m : Nat} (s : Fin d → RatQ) (hs : ∀ i, 0 ≤ s i)
    (w : Fin m → RatQ) (hw : ∀ a, 0 ≤ w a) (S : Fin m → Mat d) (O : Mat d) :
    0 ≤ weightedDirichlet s w S O := by
  unfold weightedDirichlet
  apply RatQ.mul_nonneg halfQ_nonneg
  apply finSum_nonneg; intro a
  exact RatQ.mul_nonneg (hw a) (kmsNormSq_nonneg s hs _)

private theorem mMul_id_right {d : Nat} (A : Mat d) : mMul A (mId d) = A := by
  funext i j; unfold mMul mId
  have h : ∀ {n : Nat} (f : Fin n → RatQ) (k : Fin n),
      finSum (fun x : Fin n => f x * (if x = k then (1 : RatQ) else 0)) = f k := by
    intro n; induction n with
    | zero => intro f k; exact Fin.elim0 k
    | succ n ih =>
      intro f k; simp only [finSum]
      by_cases hk : k.val = n
      · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
        subst hkeq
        have hzero : (fun x : Fin n => f x.castSucc * (if x.castSucc = ⟨n, Nat.lt_succ_self n⟩ then (1 : RatQ) else 0))
            = (fun _ => 0) := by
          funext x
          have hne : x.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [hne, ↓reduceIte, RatQ.mul_zero]
        rw [hzero, finSum_zero, RatQ.zero_add]; simp only [↓reduceIte, RatQ.mul_one]
      · have hlt : k.val < n := by omega
        let k' : Fin n := ⟨k.val, hlt⟩
        have hlast : ¬ ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k) := fun h => hk (congrArg Fin.val h).symm
        simp only [hlast, ↓reduceIte, RatQ.mul_zero, RatQ.add_zero]
        have hEq : (fun x : Fin n => f x.castSucc * (if x.castSucc = k then (1 : RatQ) else 0))
            = (fun x : Fin n => f x.castSucc * (if x = k' then (1 : RatQ) else 0)) := by
          funext x
          have hiff : x.castSucc = k ↔ x = k' :=
            ⟨fun h => Fin.ext (by simpa [k'] using congrArg Fin.val h),
             fun h => Fin.ext (by simpa [k'] using congrArg Fin.val h)⟩
          by_cases hx : x = k'
          · have hx2 : x.castSucc = k := hiff.mpr hx; rw [hx2]; simp only [hx, ↓reduceIte]
          · have hx2 : ¬ (x.castSucc = k) := fun h => hx (hiff.mp h); simp only [hx, hx2, ↓reduceIte]
        rw [hEq, ih (fun x => f x.castSucc) k']
        have hk' : k'.castSucc = k := Fin.ext rfl
        rw [hk']
  exact h (fun k => A i k) j

private theorem mMul_id_left {d : Nat} (A : Mat d) : mMul (mId d) A = A := by
  funext i j; unfold mMul mId
  have h : ∀ {n : Nat} (f : Fin n → RatQ) (k : Fin n),
      finSum (fun x : Fin n => (if k = x then (1 : RatQ) else 0) * f x) = f k := by
    intro n; induction n with
    | zero => intro f k; exact Fin.elim0 k
    | succ n ih =>
      intro f k; simp only [finSum]
      by_cases hk : k.val = n
      · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
        subst hkeq
        have hzero : (fun x : Fin n => (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = x.castSucc then (1 : RatQ) else 0) * f x.castSucc)
            = (fun _ => 0) := by
          funext x
          have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ x.castSucc := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [hne, ↓reduceIte, RatQ.zero_mul]
        rw [hzero, finSum_zero, RatQ.zero_add]; simp only [↓reduceIte, RatQ.one_mul]
      · have hlt : k.val < n := by omega
        let k' : Fin n := ⟨k.val, hlt⟩
        have hlast : ¬ (k = ⟨n, Nat.lt_succ_self n⟩) := fun h => hk (congrArg Fin.val h)
        simp only [hlast, ↓reduceIte, RatQ.zero_mul, RatQ.add_zero]
        have hEq : (fun x : Fin n => (if k = x.castSucc then (1 : RatQ) else 0) * f x.castSucc)
            = (fun x : Fin n => (if k' = x then (1 : RatQ) else 0) * f x.castSucc) := by
          funext x
          have hiff : k = x.castSucc ↔ k' = x :=
            ⟨fun h => Fin.ext (by simpa [k'] using congrArg Fin.val h),
             fun h => Fin.ext (by simpa [k'] using congrArg Fin.val h)⟩
          by_cases hx : k' = x
          · have hx2 : k = x.castSucc := hiff.mpr hx; rw [hx2]; simp only [hx, ↓reduceIte]
          · have hx2 : ¬ (k = x.castSucc) := fun h => hx (hiff.mp h); simp only [hx, hx2, ↓reduceIte]
        rw [hEq, ih (fun x => f x.castSucc) k']
        have hk' : k'.castSucc = k := Fin.ext rfl
        rw [hk']
  exact h (fun k => A k j) i

/-- Theorem 9: The identity operator lies in the kernel of every weighted commutator Dirichlet form. -/
theorem identity_in_dirichlet_kernel {d m : Nat} (s : Fin d → RatQ) (w : Fin m → RatQ)
    (S : Fin m → Mat d) :
    weightedDirichlet s w S (mId d) = 0 := by
  unfold weightedDirichlet
  have hz : ∀ a : Fin m, w a * kmsNormSq s (mComm (S a) (mId d)) = 0 := by
    intro a
    have hc : mComm (S a) (mId d) = fun _ _ => 0 := by
      unfold mComm; rw [mMul_id_right, mMul_id_left]; funext i j; exact RatQ.sub_self _
    rw [hc]
    have h0 : kmsNormSq s (fun _ _ => 0) = 0 := by
      unfold kmsNormSq kmsInner; simp only [RatQ.mul_zero, finSum_zero]
    rw [h0, RatQ.mul_zero]
  simp only [hz, finSum_zero, RatQ.mul_zero]

/-- Theorem 10: Exact kernel-shift invariance: if `K` commutes with every `S a`, then
    `E_σ(O + c K) = E_σ(O)` for every scalar `c`. -/
theorem kernel_shift_dirichlet_invariant {d m : Nat} (s : Fin d → RatQ) (w : Fin m → RatQ)
    (S : Fin m → Mat d) (O K : Mat d) (c : RatQ)
    (hK : ∀ a, mComm (S a) K = fun _ _ => 0) :
    weightedDirichlet s w S (mAdd O (mSmul c K)) = weightedDirichlet s w S O := by
  unfold weightedDirichlet
  congr 1; congr 1; funext a; congr 1; congr 1; funext i j
  have hlin : mComm (S a) (mAdd O (mSmul c K)) i j = mComm (S a) O i j + c * mComm (S a) K i j := by
    unfold mComm mSub mAdd mSmul mMul
    have h1 : finSum (fun k => S a i k * (O k j + c * K k j)) =
              finSum (fun k => S a i k * O k j) + c * finSum (fun k => S a i k * K k j) := by
      have : (fun k => S a i k * (O k j + c * K k j)) =
             (fun k => S a i k * O k j + c * (S a i k * K k j)) := by
        funext k; rw [RatQ.left_distrib]; congr 1; ac_rfl
      rw [this, finSum_add, finSum_mul_left]
    have h2 : finSum (fun k => (O i k + c * K i k) * S a k j) =
              finSum (fun k => O i k * S a k j) + c * finSum (fun k => K i k * S a k j) := by
      have : (fun k => (O i k + c * K i k) * S a k j) =
             (fun k => O i k * S a k j + c * (K i k * S a k j)) := by
        funext k; rw [RatQ.right_distrib]; congr 1; ac_rfl
      rw [this, finSum_add, finSum_mul_left]
    rw [h1, h2, RatQ.mul_sub]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]; ac_rfl
  rw [hlin, hK a, RatQ.mul_zero, RatQ.add_zero]

def lindbladHeis {d : Nat} (L O : Mat d) : Mat d :=
  let Lt := mTrans L
  let LtL := mMul Lt L
  mSub (mMul (mMul Lt O) L) (mSmul halfQ (mAdd (mMul LtL O) (mMul O LtL)))

def lindbladSchr {d : Nat} (L rho : Mat d) : Mat d :=
  let Lt := mTrans L
  let LtL := mMul Lt L
  mSub (mMul (mMul L rho) Lt) (mSmul halfQ (mAdd (mMul LtL rho) (mMul rho LtL)))

def mat2 (a b c d : RatQ) : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

def vec2 (a b : RatQ) : Fin 2 → RatQ :=
  fun i => match i.val with | 0 => a | _ => b

private theorem finSum2 (f : Fin 2 → RatQ) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  change (0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩ = f ⟨0, by omega⟩ + f ⟨1, by omega⟩
  rw [RatQ.zero_add]

private theorem finSum3 (f : Fin 3 → RatQ) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  change ((0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩) + f ⟨2, by omega⟩ = _
  rw [RatQ.zero_add]

private theorem sub_zero_q (x : RatQ) : x - 0 = x := by
  rw [RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
private theorem zero_sub_q (x : RatQ) : (0 : RatQ) - x = -x := by
  rw [RatQ.sub_eq_add_neg, RatQ.zero_add]

def L2_lower : Mat 2 := mat2 0 1 0 0
def L2_raise : Mat 2 := mat2 0 0 1 0

def D2_heis (gp gm : RatQ) (O : Mat 2) : Mat 2 :=
  mAdd (mSmul gp (lindbladHeis L2_lower O)) (mSmul gm (lindbladHeis L2_raise O))

def D2_schr (gp gm : RatQ) (rho : Mat 2) : Mat 2 :=
  mAdd (mSmul gp (lindbladSchr L2_lower rho)) (mSmul gm (lindbladSchr L2_raise rho))

/-- Theorem 11: Exact Gibbs stationarity `L(σ) = 0` of the strict-secular 2-level Davies generator
    whenever `γ₊ p₁ = γ₋ p₀`. -/
theorem strict_secular_2level_gibbs_stationary (p0 p1 gp gm : RatQ) (hdb : gp * p1 = gm * p0) :
    D2_schr gp gm (mDiag (vec2 p0 p1)) = fun _ _ => 0 := by
  funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 := by omega
  have hj : jv = 0 ∨ jv = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp only [D2_schr, lindbladSchr, mAdd, mSmul, mSub, mMul, mTrans, mDiag, vec2, L2_lower,
      L2_raise, mat2, finSum2, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, RatQ.zero_mul,
      RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero, RatQ.one_mul, RatQ.mul_one, halfQ_mul_double,
      sub_zero_q, zero_sub_q, RatQ.mul_neg]
    rw [hdb, RatQ.add_right_neg]
  · simp only [D2_schr, lindbladSchr, mAdd, mSmul, mSub, mMul, mTrans, mDiag, vec2, L2_lower,
      L2_raise, mat2, finSum2, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, RatQ.zero_mul,
      RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero, RatQ.sub_self]
  · simp only [D2_schr, lindbladSchr, mAdd, mSmul, mSub, mMul, mTrans, mDiag, vec2, L2_lower,
      L2_raise, mat2, finSum2, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, RatQ.zero_mul,
      RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero, RatQ.sub_self]
  · simp only [D2_schr, lindbladSchr, mAdd, mSmul, mSub, mMul, mTrans, mDiag, vec2, L2_lower,
      L2_raise, mat2, finSum2, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, RatQ.zero_mul,
      RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero, RatQ.one_mul, RatQ.mul_one, halfQ_mul_double,
      sub_zero_q, zero_sub_q, RatQ.mul_neg]
    rw [hdb, RatQ.add_left_neg]

/-- Theorem 12: Exact KMS-symmetry `⟨A, D†(B)⟩_σ = ⟨D†(A), B⟩_σ` of the strict-secular 2-level
    Davies dissipator under detailed balance `γ₊ s₁² = γ₋ s₀²`. -/
theorem strict_secular_2level_kms_symmetric (s0 s1 gp gm : RatQ)
    (hdb : gp * (s1 * s1) = gm * (s0 * s0)) (A B : Mat 2) :
    kmsInner (vec2 s0 s1) A (D2_heis gp gm B) = kmsInner (vec2 s0 s1) (D2_heis gp gm A) B := by
  simp only [kmsInner, D2_heis, lindbladHeis, mAdd, mSmul, mSub, mMul, mTrans, vec2, L2_lower,
    L2_raise, mat2, finSum2, RatQ.zero_mul, RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero,
    RatQ.one_mul, RatQ.mul_one, halfQ_mul_double, zero_sub_q, RatQ.neg_zero]
  simp only [RatQ.sub_eq_add_neg, RatQ.mul_neg, RatQ.neg_mul, RatQ.left_distrib, RatQ.right_distrib]
  have hex1 : s0 * s0 * (A ⟨0, by omega⟩ ⟨0, by omega⟩ * (gm * B ⟨1, by omega⟩ ⟨1, by omega⟩)) =
              s1 * s1 * (gp * A ⟨0, by omega⟩ ⟨0, by omega⟩ * B ⟨1, by omega⟩ ⟨1, by omega⟩) := by
    calc _ = (gm * (s0 * s0)) * (A ⟨0, by omega⟩ ⟨0, by omega⟩ * B ⟨1, by omega⟩ ⟨1, by omega⟩) := by ac_rfl
      _ = (gp * (s1 * s1)) * (A ⟨0, by omega⟩ ⟨0, by omega⟩ * B ⟨1, by omega⟩ ⟨1, by omega⟩) := by rw [← hdb]
      _ = _ := by ac_rfl
  have hex2 : s1 * s1 * (A ⟨1, by omega⟩ ⟨1, by omega⟩ * (gp * B ⟨0, by omega⟩ ⟨0, by omega⟩)) =
              s0 * s0 * (gm * A ⟨1, by omega⟩ ⟨1, by omega⟩ * B ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    calc _ = (gp * (s1 * s1)) * (A ⟨1, by omega⟩ ⟨1, by omega⟩ * B ⟨0, by omega⟩ ⟨0, by omega⟩) := by ac_rfl
      _ = (gm * (s0 * s0)) * (A ⟨1, by omega⟩ ⟨1, by omega⟩ * B ⟨0, by omega⟩ ⟨0, by omega⟩) := by rw [hdb]
      _ = _ := by ac_rfl
  rw [hex1, hex2]
  have t1 : -(s0 * s0 * (A ⟨0, by omega⟩ ⟨0, by omega⟩ * (gm * B ⟨0, by omega⟩ ⟨0, by omega⟩))) =
            -(s0 * s0 * (gm * A ⟨0, by omega⟩ ⟨0, by omega⟩ * B ⟨0, by omega⟩ ⟨0, by omega⟩)) := by congr 1; ac_rfl
  have t2 : -(s0 * s1 * (A ⟨0, by omega⟩ ⟨1, by omega⟩ * (gp * (halfQ * B ⟨0, by omega⟩ ⟨1, by omega⟩)))) =
            -(s0 * s1 * (gp * (halfQ * A ⟨0, by omega⟩ ⟨1, by omega⟩) * B ⟨0, by omega⟩ ⟨1, by omega⟩)) := by congr 1; ac_rfl
  have t3 : -(s0 * s1 * (A ⟨0, by omega⟩ ⟨1, by omega⟩ * (gm * (halfQ * B ⟨0, by omega⟩ ⟨1, by omega⟩)))) =
            -(s0 * s1 * (gm * (halfQ * A ⟨0, by omega⟩ ⟨1, by omega⟩) * B ⟨0, by omega⟩ ⟨1, by omega⟩)) := by congr 1; ac_rfl
  have t4 : -(s1 * s0 * (A ⟨1, by omega⟩ ⟨0, by omega⟩ * (gp * (halfQ * B ⟨1, by omega⟩ ⟨0, by omega⟩)))) =
            -(s1 * s0 * (gp * (halfQ * A ⟨1, by omega⟩ ⟨0, by omega⟩) * B ⟨1, by omega⟩ ⟨0, by omega⟩)) := by congr 1; ac_rfl
  have t5 : -(s1 * s0 * (A ⟨1, by omega⟩ ⟨0, by omega⟩ * (gm * (halfQ * B ⟨1, by omega⟩ ⟨0, by omega⟩)))) =
            -(s1 * s0 * (gm * (halfQ * A ⟨1, by omega⟩ ⟨0, by omega⟩) * B ⟨1, by omega⟩ ⟨0, by omega⟩)) := by congr 1; ac_rfl
  have t6 : -(s1 * s1 * (A ⟨1, by omega⟩ ⟨1, by omega⟩ * (gp * B ⟨1, by omega⟩ ⟨1, by omega⟩))) =
            -(s1 * s1 * (gp * A ⟨1, by omega⟩ ⟨1, by omega⟩ * B ⟨1, by omega⟩ ⟨1, by omega⟩)) := by congr 1; ac_rfl
  rw [t1, t2, t3, t4, t5, t6]
  ac_rfl

/-- Theorem 13: Exact weighted-commutator Dirichlet identity on the strict-secular 2-level channel:
    `-⟨O, D†(O)⟩_σ = (1/2) w (‖[L, O]‖²_{2,σ} + ‖[Lᵀ, O]‖²_{2,σ})`. -/
theorem strict_secular_2level_weighted_commutator (s0 s1 gp gm w : RatQ)
    (hgp : gp * s1 = w * s0) (hgm : gm * s0 = w * s1) (O : Mat 2) :
    -(kmsInner (vec2 s0 s1) O (D2_heis gp gm O)) =
    halfQ * (w * kmsNormSq (vec2 s0 s1) (mComm L2_lower O) +
             w * kmsNormSq (vec2 s0 s1) (mComm L2_raise O)) := by
  simp only [kmsNormSq, kmsInner, D2_heis, lindbladHeis, mComm, mAdd, mSmul, mSub, mMul, mTrans,
    vec2, L2_lower, L2_raise, mat2, finSum2, RatQ.zero_mul, RatQ.mul_zero, RatQ.zero_add,
    RatQ.add_zero, RatQ.one_mul, RatQ.mul_one, halfQ_mul_double, sub_zero_q, zero_sub_q,
    RatQ.neg_zero]
  let o00 := O ⟨0, by omega⟩ ⟨0, by omega⟩
  let o01 := O ⟨0, by omega⟩ ⟨1, by omega⟩
  let o10 := O ⟨1, by omega⟩ ⟨0, by omega⟩
  let o11 := O ⟨1, by omega⟩ ⟨1, by omega⟩
  change -((s0 * s0 * (o00 * (gm * (o11 - o00))) +
            s0 * s1 * (o01 * (gp * -(halfQ * o01) + gm * -(halfQ * o01)))) +
           (s1 * s0 * (o10 * (gp * -(halfQ * o10) + gm * -(halfQ * o10))) +
            s1 * s1 * (o11 * (gp * (o00 - o11))))) =
         halfQ * (w * ((s0 * s0 * (o10 * o10) + s0 * s1 * ((o11 - o00) * (o11 - o00))) +
                       s1 * s1 * ((-o10) * (-o10))) +
                  w * (s0 * s0 * ((-o01) * (-o01)) +
                       (s1 * s0 * ((o00 - o11) * (o00 - o11)) + s1 * s1 * (o01 * o01))))
  have hdiag : s0 * s0 * (o00 * (gm * (o11 - o00))) + s1 * s1 * (o11 * (gp * (o00 - o11))) =
               -(w * s0 * s1 * ((o11 - o00) * (o11 - o00))) := by
    have c1 : s0 * s0 * (o00 * (gm * (o11 - o00))) = (gm * s0) * s0 * (o00 * (o11 - o00)) := by ac_rfl
    have c2 : s1 * s1 * (o11 * (gp * (o00 - o11))) = (gp * s1) * s1 * (o11 * (o00 - o11)) := by ac_rfl
    rw [c1, c2, hgm, hgp]
    have hflip : o00 - o11 = -(o11 - o00) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
    rw [hflip, RatQ.mul_neg, RatQ.mul_neg]
    calc w * s1 * s0 * (o00 * (o11 - o00)) + -(w * s0 * s1 * (o11 * (o11 - o00)))
        = w * s0 * s1 * (o00 * (o11 - o00)) + w * s0 * s1 * (-(o11 * (o11 - o00))) := by
          rw [RatQ.mul_neg]; congr 1; ac_rfl
      _ = w * s0 * s1 * (o00 * (o11 - o00) + -(o11 * (o11 - o00))) := (RatQ.left_distrib _ _ _).symm
      _ = w * s0 * s1 * ((o00 - o11) * (o11 - o00)) := by
          congr 1; rw [RatQ.sub_mul]; rfl
      _ = -(w * s0 * s1 * ((o11 - o00) * (o11 - o00))) := by
          rw [hflip, RatQ.neg_mul, RatQ.mul_neg]
  have hoff1 : s0 * s1 * (o01 * (gp * -(halfQ * o01) + gm * -(halfQ * o01))) =
               -(halfQ * (w * s0 * s0 * (o01 * o01) + w * s1 * s1 * (o01 * o01))) := by
    rw [RatQ.mul_neg, RatQ.mul_neg, RatQ.left_distrib, RatQ.mul_neg, RatQ.mul_neg,
        RatQ.left_distrib, RatQ.mul_neg, RatQ.mul_neg]
    have e1 : s0 * s1 * (o01 * (gp * (halfQ * o01))) = halfQ * (gp * s1 * s0 * (o01 * o01)) := by ac_rfl
    have e2 : s0 * s1 * (o01 * (gm * (halfQ * o01))) = halfQ * (gm * s0 * s1 * (o01 * o01)) := by ac_rfl
    rw [e1, e2, hgp, hgm, ← RatQ.neg_add, ← RatQ.left_distrib]
  have hoff2 : s1 * s0 * (o10 * (gp * -(halfQ * o10) + gm * -(halfQ * o10))) =
               -(halfQ * (w * s0 * s0 * (o10 * o10) + w * s1 * s1 * (o10 * o10))) := by
    rw [RatQ.mul_neg, RatQ.mul_neg, RatQ.left_distrib, RatQ.mul_neg, RatQ.mul_neg,
        RatQ.left_distrib, RatQ.mul_neg, RatQ.mul_neg]
    have e1 : s1 * s0 * (o10 * (gp * (halfQ * o10))) = halfQ * (gp * s1 * s0 * (o10 * o10)) := by ac_rfl
    have e2 : s1 * s0 * (o10 * (gm * (halfQ * o10))) = halfQ * (gm * s0 * s1 * (o10 * o10)) := by ac_rfl
    rw [e1, e2, hgp, hgm, ← RatQ.neg_add, ← RatQ.left_distrib]
  have hlhs : (s0 * s0 * (o00 * (gm * (o11 - o00))) +
               s0 * s1 * (o01 * (gp * -(halfQ * o01) + gm * -(halfQ * o01)))) +
              (s1 * s0 * (o10 * (gp * -(halfQ * o10) + gm * -(halfQ * o10))) +
               s1 * s1 * (o11 * (gp * (o00 - o11)))) =
              -(w * s0 * s1 * ((o11 - o00) * (o11 - o00))) +
              -(halfQ * (w * s0 * s0 * (o01 * o01) + w * s1 * s1 * (o01 * o01))) +
              -(halfQ * (w * s0 * s0 * (o10 * o10) + w * s1 * s1 * (o10 * o10))) := by
    calc _ = (s0 * s0 * (o00 * (gm * (o11 - o00))) + s1 * s1 * (o11 * (gp * (o00 - o11)))) +
             s0 * s1 * (o01 * (gp * -(halfQ * o01) + gm * -(halfQ * o01))) +
             s1 * s0 * (o10 * (gp * -(halfQ * o10) + gm * -(halfQ * o10))) := by ac_rfl
      _ = _ := by rw [hdiag, hoff1, hoff2]
  rw [hlhs, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg, RatQ.neg_neg, RatQ.neg_neg]
  have hsq_flip : (o00 - o11) * (o00 - o11) = (o11 - o00) * (o11 - o00) := by
    have hflip : o00 - o11 = -(o11 - o00) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.add_comm]
    rw [hflip, RatQ.neg_mul_neg]
  rw [RatQ.neg_mul_neg o10, RatQ.neg_mul_neg o01, hsq_flip]
  have hdouble : w * s0 * s1 * ((o11 - o00) * (o11 - o00)) =
                 halfQ * (w * s0 * s1 * ((o11 - o00) * (o11 - o00)) +
                          w * s0 * s1 * ((o11 - o00) * (o11 - o00))) := (halfQ_mul_double _).symm
  rw [hdouble, ← RatQ.left_distrib, ← RatQ.left_distrib]
  congr 1; simp only [RatQ.left_distrib]
  have r1 : w * (s0 * s0 * (o10 * o10)) = w * s0 * s0 * (o10 * o10) := by ac_rfl
  have r2 : w * (s0 * s1 * ((o11 - o00) * (o11 - o00))) = w * s0 * s1 * ((o11 - o00) * (o11 - o00)) := by ac_rfl
  have r3 : w * (s1 * s1 * (o10 * o10)) = w * s1 * s1 * (o10 * o10) := by ac_rfl
  have r4 : w * (s0 * s0 * (o01 * o01)) = w * s0 * s0 * (o01 * o01) := by ac_rfl
  have r5 : w * (s1 * s0 * ((o11 - o00) * (o11 - o00))) = w * s0 * s1 * ((o11 - o00) * (o11 - o00)) := by ac_rfl
  have r6 : w * (s1 * s1 * (o01 * o01)) = w * s1 * s1 * (o01 * o01) := by ac_rfl
  rw [r1, r2, r3, r4, r5, r6]
  ac_rfl

/-- Theorem 14: Exact diagonal/off-diagonal additivity of the strict-secular 2-level Dirichlet form:
    `E_σ(O) = E_σ(Δ[O]) + E_σ(O_off)`. -/
theorem strict_secular_2level_diag_offdiag_additive (s0 s1 w : RatQ) (O : Mat 2) :
    let E : Mat 2 → RatQ := fun X =>
      halfQ * (w * kmsNormSq (vec2 s0 s1) (mComm L2_lower X) +
               w * kmsNormSq (vec2 s0 s1) (mComm L2_raise X))
    E O = E (mPinch O) + E (mOff O) := by
  intro E; dsimp only [E]
  unfold kmsNormSq kmsInner mComm L2_lower L2_raise mSub mMul mPinch mOff vec2 mat2
  simp only [finSum2, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte, RatQ.zero_mul, RatQ.mul_zero,
    RatQ.zero_add, RatQ.add_zero, RatQ.one_mul, RatQ.mul_one, RatQ.sub_self, sub_zero_q, zero_sub_q,
    RatQ.left_distrib]
  ac_rfl

/-! ## Part 3: Finite-Δω Coarse-Graining Defect Theorem (3-Level Exact Rational Witness) -/

def L3_ladder : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 2 => 1
    | _, _ => 0

def L3_fork : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 0, 2 => 1
    | _, _ => 0

def D3_heis (L : Mat 3) (gp gm : RatQ) (O : Mat 3) : Mat 3 :=
  mAdd (mSmul gp (lindbladHeis L O)) (mSmul gm (lindbladHeis (mTrans L) O))

def D3_schr (L : Mat 3) (gp gm : RatQ) (rho : Mat 3) : Mat 3 :=
  mAdd (mSmul gp (lindbladSchr L rho)) (mSmul gm (lindbladSchr (mTrans L) rho))

def s3_witness : Fin 3 → RatQ :=
  fun i => match i.val with
    | 0 => 3
    | 1 => 2
    | _ => 1

def p3_sq : Fin 3 → RatQ := fun i => s3_witness i * s3_witness i

def E3_00 : Mat 3 := fun i j => match i.val, j.val with | 0, 0 => 1 | _, _ => 0
def E3_11 : Mat 3 := fun i j => match i.val, j.val with | 1, 1 => 1 | _, _ => 0
def E3_22 : Mat 3 := fun i j => match i.val, j.val with | 2, 2 => 1 | _, _ => 0

/-- Theorem 15 (Coarse-Graining Defect I): Merging two distinct Bohr transitions `0↔1` and `1↔2`
    with unequal Gibbs ratios (`p₁/p₀ = 4/9 ≠ 1/4 = p₂/p₁`) into a single scalar-rate block
    strictly violates Gibbs stationarity `L_{Δω}(σ) ≠ 0` for EVERY `(γ₊, γ₋)` with `γ₊ > 0`. -/
theorem coarse_grain_3level_breaks_gibbs (gp gm : RatQ) (hgp : 0 < gp) :
    D3_schr L3_ladder gp gm (mDiag p3_sq) ≠ fun _ _ => 0 := by
  intro heq
  have h00 : D3_schr L3_ladder gp gm (mDiag p3_sq) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by rw [heq]
  have h22 : D3_schr L3_ladder gp gm (mDiag p3_sq) ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := by rw [heq]
  simp only [D3_schr, lindbladSchr, mAdd, mSmul, mSub, mMul, mTrans, mDiag, L3_ladder, p3_sq,
    s3_witness, finSum3, show (0 = 1) = False from by decide, show (1 = 0) = False from by decide,
    show (0 = 2) = False from by decide, show (2 = 0) = False from by decide,
    show (1 = 2) = False from by decide, show (2 = 1) = False from by decide,
    ↓reduceIte, RatQ.zero_mul, RatQ.mul_zero, RatQ.zero_add, RatQ.add_zero,
    RatQ.one_mul, RatQ.mul_one, halfQ_mul_double, sub_zero_q, zero_sub_q, RatQ.mul_neg] at h00 h22
  have h4 : (2 : RatQ) * 2 = 4 := Quotient.sound (by show (2 * 2 : Int) * 1 = 4 * (1 * 1); omega)
  have h9 : (3 : RatQ) * 3 = 9 := Quotient.sound (by show (3 * 3 : Int) * 1 = 9 * (1 * 1); omega)
  have h1 : gp = (4 : RatQ) * gm := by
    rw [h4] at h22
    calc gp = gp + 0 := (RatQ.add_zero gp).symm
      _ = gp + (-gp + gm * 4) := by rw [h22]
      _ = (gp + -gp) + gm * 4 := (RatQ.add_assoc _ _ _).symm
      _ = (4 : RatQ) * gm := by rw [RatQ.add_right_neg, RatQ.zero_add, RatQ.mul_comm]
  have h2 : (4 : RatQ) * gp = (9 : RatQ) * gm := by
    rw [h4, h9] at h00
    calc (4 : RatQ) * gp = gp * 4 + 0 := by rw [RatQ.mul_comm, RatQ.add_zero]
      _ = gp * 4 + (-(gm * 9) + gm * 9) := by rw [RatQ.add_left_neg]
      _ = (gp * 4 + -(gm * 9)) + gm * 9 := (RatQ.add_assoc _ _ _).symm
      _ = (9 : RatQ) * gm := by rw [h00, RatQ.zero_add, RatQ.mul_comm]
  rw [h1] at h2
  have h16 : (4 : RatQ) * ((4 : RatQ) * gm) = (16 : RatQ) * gm := by
    have h44 : (4 : RatQ) * 4 = 16 := Quotient.sound (by show (4 * 4 : Int) * 1 = 16 * (1 * 1); omega)
    rw [← RatQ.mul_assoc, h44]
  rw [h16] at h2
  have h7gm : (7 : RatQ) * gm = 0 := by
    have h7 : (16 : RatQ) - 9 = 7 := Quotient.sound (by show (16 * 1 + -9 * 1 : Int) * 1 = 7 * (1 * 1); omega)
    calc (7 : RatQ) * gm = ((16 : RatQ) - 9) * gm := by rw [h7]
      _ = (16 : RatQ) * gm - (9 : RatQ) * gm := RatQ.sub_mul _ _ _
      _ = 0 := by rw [h2, RatQ.sub_self]
  have hgm0 : gm = 0 := by
    have h7ne : (7 : RatQ) ≠ 0 := RatQ.ne_zero_of_pos (RatQ.ofNat_pos (n := 7) (by omega))
    have := congrArg (fun t => RatQ.inv 7 * t) h7gm
    rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel h7ne, RatQ.one_mul, RatQ.mul_zero] at this
    exact this
  rw [hgm0, RatQ.mul_zero] at h1
  exact RatQ.ne_zero_of_pos hgp h1

/-- Theorem 16 (Coarse-Graining Defect II): On the 3-level merged-Bohr ladder with `γ₊ = 4, γ₋ = 9`,
    KMS-symmetry fails strictly: `⟨E₁₁, D†(E₂₂)⟩_σ = 36 ≠ 4 = ⟨D†(E₁₁), E₂₂⟩_σ`. -/
theorem coarse_grain_3level_breaks_kms_symmetry :
    kmsInner s3_witness E3_11 (D3_heis L3_ladder 4 9 E3_22) ≠
    kmsInner s3_witness (D3_heis L3_ladder 4 9 E3_11) E3_22 := by
  intro heq
  simp only [kmsInner, D3_heis, lindbladHeis, mAdd, mSmul, mSub, mMul, mTrans, L3_ladder,
    E3_11, E3_22, s3_witness, finSum3, RatQ.zero_mul, RatQ.mul_zero, RatQ.zero_add,
    RatQ.add_zero, RatQ.one_mul, RatQ.mul_one, sub_zero_q] at heq
  have hL : (2 : RatQ) * 2 * (9 : RatQ) = 36 :=
    Quotient.sound (by show ((2 * 2) * 9 : Int) * 1 = 36 * ((1 * 1) * 1); omega)
  rw [hL] at heq
  have hq := Quotient.exact heq
  change (36 : Int) * 1 = 4 * 1 at hq
  omega

/-- Theorem 17 (Coarse-Graining Defect III): On the 3-level Λ-merged Bohr block `L_fork = |0⟩⟨1| + |0⟩⟨2|`,
    `D†(Δ[E₀₀])` acquires a nonzero `(1,2)` off-diagonal coherence `+γ₊`, violating `[D†_{Δω}, Δ] = 0`. -/
theorem coarse_grain_3level_breaks_pinching_comm (gp gm : RatQ) (hgp : gp ≠ 0) :
    D3_heis L3_fork gp gm (mPinch E3_00) ⟨1, by omega⟩ ⟨2, by omega⟩ ≠
    mPinch (D3_heis L3_fork gp gm E3_00) ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  intro heq
  simp only [D3_heis, lindbladHeis, mPinch, mAdd, mSmul, mSub, mMul, mTrans, L3_fork, E3_00,
    finSum3, show (1 = 2) = False from by decide, ↓reduceIte, RatQ.zero_mul, RatQ.mul_zero,
    RatQ.add_zero, RatQ.one_mul, RatQ.mul_one, sub_zero_q] at heq
  exact hgp heq

/-! ## Part 4: Variational Monotonicity, Global-Kernel Projection, and Resolution of v1 Table 1 -/

/-- Theorem 18 (Ceiling Monotonicity): For nested operator subspaces `V₂ ⊆ V₁`, any variational
    ceiling upper bound `κ_sup(V₁) ≤ C` automatically upper-bounds `V₂`. -/
theorem variational_ceiling_monotonicity {α : Type} (E N : α → RatQ) (V₁ V₂ : α → Prop)
    (hsub : ∀ x, V₂ x → V₁ x) (C : RatQ)
    (h1 : ∀ x, V₁ x → 0 < N x → E x / N x ≤ C) :
    ∀ x, V₂ x → 0 < N x → E x / N x ≤ C :=
  fun x hx hpos => h1 x (hsub x hx) hpos

/-- Theorem 19 (Global-Kernel-Orthogonal Floor Monotonicity): For nested subspaces `V₂ ⊆ V₁`
    and a FIXED global kernel orthogonality predicate `K_orth`, `V₂ ∩ K_orth ⊆ V₁ ∩ K_orth`,
    so any lower bound `c ≤ E(x)/N(x)` on `V₁ ∩ K_orth` holds on `V₂ ∩ K_orth`. -/
theorem variational_floor_monotonicity_global_kernel {α : Type} (E N : α → RatQ)
    (V₁ V₂ K_orth : α → Prop) (hsub : ∀ x, V₂ x → V₁ x) (c : RatQ)
    (h1 : ∀ x, V₁ x → K_orth x → 0 < N x → c ≤ E x / N x) :
    ∀ x, V₂ x → K_orth x → 0 < N x → c ≤ E x / N x :=
  fun x hx hk hpos => h1 x (hsub x hx) hk hpos

/-- Theorem 20 (Exact Uncentered Identity-Overlap Deflation Law):
    `E_σ(O)/‖O‖² = e / (n_cent + n_ker) ≤ e / n_cent = E_σ(O°)/‖O°‖²`. -/
theorem centered_rayleigh_ge_raw_rayleigh (e n_cent n_ker : RatQ)
    (he : 0 ≤ e) (hnc : 0 < n_cent) (hnk : 0 ≤ n_ker) :
    e / (n_cent + n_ker) ≤ e / n_cent := by
  have hle : n_cent ≤ n_cent + n_ker := by
    have := RatQ.add_le_add (RatQ.le_refl n_cent) hnk
    rw [RatQ.add_zero] at this; exact this
  exact RatQ.div_le_div_of_le_right he hnc hle

/-- Theorem 21 (Subspace-Kernel Non-Monotonicity Counterexample):
    On `ℝ²` with `E(x,y) = y²` and `N(x,y) = x² + y²`, `E(1,1)/N(1,1) = 1/2 < 1 = E(0,1)/N(0,1)`. -/
theorem subspace_kernel_nonmonotonicity_witness :
    let E2 : RatQ → RatQ → RatQ := fun _ y => y * y
    let N2 : RatQ → RatQ → RatQ := fun x y => x * x + y * y
    E2 1 1 / N2 1 1 < E2 0 1 / N2 0 1 := by
  intro E2 N2; dsimp only [E2, N2]
  have h11 : (1 : RatQ) + 1 = 2 :=
    Quotient.sound (by show (1 * 1 + 1 * 1 : Int) * 1 = 2 * (1 * 1); omega)
  rw [RatQ.one_mul, RatQ.zero_mul, RatQ.zero_add, h11, RatQ.div_one]
  have hhalf : (1 : RatQ) / 2 = halfQ :=
    Quotient.sound (by
      show (1 * (RatQ.rawInv ⟨2, 1, by omega⟩).num) * 2 =
           1 * (1 * (RatQ.rawInv ⟨2, 1, by omega⟩).den)
      unfold RatQ.rawInv; simp)
  rw [hhalf]
  constructor
  · show (1 : Int) * 1 ≤ 1 * 2; omega
  · intro heq; have hq := Quotient.exact heq; change (1 : Int) * 1 = 1 * 2 at hq; omega

/-- Theorem 22 (Uncentered Identity-Overlap Deflation Below Spectral Gap):
    `1 / (1 + 3²) = 1/10 < 1 = gap`. -/
theorem uncentered_deflation_below_gap_witness :
    (1 : RatQ) / ((1 : RatQ) + (3 : RatQ) * 3) < (1 : RatQ) := by
  have h10 : (1 : RatQ) + (3 : RatQ) * 3 = 10 :=
    Quotient.sound (by show (1 * (1 * 1) + (3 * 3) * 1 : Int) * 1 = 10 * (1 * (1 * 1)); omega)
  rw [h10]
  have hq10 : (1 : RatQ) / 10 = RatQ.mk 1 10 (by omega) :=
    Quotient.sound (by
      show (1 * (RatQ.rawInv ⟨10, 1, by omega⟩).num) * 10 =
           1 * (1 * (RatQ.rawInv ⟨10, 1, by omega⟩).den)
      unfold RatQ.rawInv; simp)
  rw [hq10]
  constructor
  · show (1 : Int) * 1 ≤ 1 * 10; omega
  · intro heq; have hq := Quotient.exact heq; change (1 : Int) * 1 = 1 * 10 at hq; omega

/-- Theorem 23 (Refutation of Version 1 Table 1 Monotonicity Drops):
    If `V₂ ⊆ V₁`, `w ∈ V₂` achieves `E(w)/N(w) = k₂` with `N(w) > 0`, and `k₁` lower-bounds
    `E/N` on all nonzero `x ∈ V₁`, then `k₂ < k₁` is impossible. -/
theorem v1_table1_monotonicity_contradiction {α : Type} (E N : α → RatQ) (V₁ V₂ : α → Prop)
    (hsub : ∀ x, V₂ x → V₁ x) (k₁ k₂ : RatQ)
    (h1 : ∀ x, V₁ x → 0 < N x → k₁ ≤ E x / N x)
    (hw : ∃ w, V₂ w ∧ 0 < N w ∧ E w / N w = k₂) :
    ¬ (k₂ < k₁) := by
  intro hlt
  rcases hw with ⟨w, hwV, hwN, hwk⟩
  have hge : k₁ ≤ k₂ := hwk ▸ h1 w (hsub w hwV) hwN
  exact hlt.2 (RatQ.le_antisymm hlt.1 hge)

/-! ## Part 5: Exact Free-Fermion Bogoliubov 1/N Dilution, ℓ₁ Sum Rule, Parity, and Delocalization -/

/-- Theorem 24 (Bogoliubov `σ₁ˣ` Mode-Rate Sum Rule): `∑_k φ_k² = 1 ∧ g_k ≤ g_max ⇒ ∑_k φ_k² g_k ≤ g_max`. -/
theorem bogoliubov_sx_sum_rule {N : Nat} (phi g : Fin N → RatQ) (g_max : RatQ)
    (hnorm : finSum (fun k => phi k * phi k) = 1)
    (hg : ∀ k, g k ≤ g_max) :
    finSum (fun k => (phi k * phi k) * g k) ≤ g_max := by
  have h1 : finSum (fun k => (phi k * phi k) * g k) ≤
            finSum (fun k => (phi k * phi k) * g_max) :=
    finSum_le_finSum (fun k => RatQ.mul_le_mul_of_nonneg_left (RatQ.sq_nonneg (phi k)) (hg k))
  rw [finSum_mul_right, hnorm, RatQ.one_mul] at h1
  exact h1

/-- Theorem 25 (Universal `O(1/N)` Global Spectral Gap Bound for `S₁ = σ₁ˣ`):
    For EVERY `N ≥ 1`, `∑_k Γ_k ≤ g_max ⇒ ∃ k, (1/2) Γ_k ≤ g_max / (2 N)`. -/
theorem bogoliubov_sx_min_rate_le_inv_N {N : Nat} (hN : 0 < N) (Gamma : Fin N → RatQ) (g_max : RatQ)
    (hsum : finSum Gamma ≤ g_max) :
    ∃ k : Fin N, halfQ * Gamma k ≤ (halfQ * g_max) / RatQ.ofNat N := by
  rcases finSum_exists_le_avg hN Gamma with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hNpos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos hN
  apply RatQ.le_div_of_mul_le hNpos
  calc (halfQ * Gamma k) * RatQ.ofNat N
      = halfQ * (RatQ.ofNat N * Gamma k) := by ac_rfl
    _ ≤ halfQ * finSum Gamma := RatQ.mul_le_mul_of_nonneg_left halfQ_nonneg hk
    _ ≤ halfQ * g_max := RatQ.mul_le_mul_of_nonneg_left halfQ_nonneg hsum

/-- Theorem 26 (Two-Mode Pair Eigenvalue Bound): `(1/2)(Γ_k + Γ_q) ≤ Γ_max`. -/
theorem bogoliubov_pair_avg_le_max (gk gq gmax : RatQ) (hk : gk ≤ gmax) (hq : gq ≤ gmax) :
    halfQ * (gk + gq) ≤ gmax := by
  calc halfQ * (gk + gq) ≤ halfQ * (gmax + gmax) :=
        RatQ.mul_le_mul_of_nonneg_left halfQ_nonneg (RatQ.add_le_add hk hq)
    _ = gmax := halfQ_mul_double gmax

/-- Theorem 27 (Quadratic Fermion Rayleigh-Quotient Upper Bound for ALL `ε = 1..N-1`):
    `E_σ(σ_N^z) / ‖σ_N^z°‖²_{2,σ} ≤ Γ_max`, bounding `κ_⊥^cent(A_ε; N) ≤ κ_⊥^cent(B_ε; N) ≤ Γ_max`. -/
theorem bogoliubov_quadratic_rayleigh_le_max_mode {M : Nat} (wt lam : Fin M → RatQ) (gmax : RatQ)
    (hwt : ∀ i, 0 ≤ wt i) (hden : 0 < finSum wt) (hlam : ∀ i, lam i ≤ gmax) :
    finSum (fun i => wt i * lam i) / finSum wt ≤ gmax := by
  apply RatQ.div_le_of_le_mul hden
  calc finSum (fun i => wt i * lam i)
      ≤ finSum (fun i => wt i * gmax) :=
        finSum_le_finSum (fun i => RatQ.mul_le_mul_of_nonneg_left (hwt i) (hlam i))
    _ = finSum wt * gmax := finSum_mul_right wt gmax
    _ = gmax * finSum wt := RatQ.mul_comm _ _

/-- Theorem 28 (Exact `ℓ₁` Sum Rule for `S₁ = σ₁^z` Zero-Frequency Dephasing Amplitudes):
    `∑_k φ_k² = 1 ∧ ∑_k ψ_k² = 1 ⇒ ∑_k |-2 φ_k ψ_k| ≤ 2` for EVERY `N ≥ 1`. -/
theorem sz_omega0_l1_sum_rule {N : Nat} (phi psi : Fin N → RatQ)
    (hphi : finSum (fun k => phi k * phi k) = 1)
    (hpsi : finSum (fun k => psi k * psi k) = 1) :
    finSum (fun k => RatQ.abs (-(2 : RatQ) * (phi k * psi k))) ≤ 2 := by
  have hterm : ∀ k : Fin N, RatQ.abs (-(2 : RatQ) * (phi k * psi k)) ≤ phi k * phi k + psi k * psi k := by
    intro k
    rw [RatQ.neg_mul, RatQ.abs_neg, RatQ.abs_mul, RatQ.abs_two]
    exact RatQ.abs_two_mul_le_sum_sq (phi k) (psi k)
  calc finSum (fun k => RatQ.abs (-(2 : RatQ) * (phi k * psi k)))
      ≤ finSum (fun k => phi k * phi k + psi k * psi k) := finSum_le_finSum hterm
    _ = finSum (fun k => phi k * phi k) + finSum (fun k => psi k * psi k) := finSum_add _ _
    _ = 1 + 1 := by rw [hphi, hpsi]
    _ = 2 := Quotient.sound (by show (1 * 1 + 1 * 1 : Int) * 1 = 2 * (1 * 1); omega)

/-- Theorem 29 (Exact `O(1/N²)` Minimum `ω = 0` Pure-Dephasing Bound for `S₁ = σ₁^z`):
    For EVERY `N ≥ 1` and `γ₀ ≥ 0`, `∑_k |α_k| ≤ 2 ⇒ ∃ k, (1/2) γ₀ α_k² ≤ 2 γ₀ / N²`. -/
theorem sz_omega0_min_dephasing_le_inv_N_sq {N : Nat} (hN : 0 < N) (alpha : Fin N → RatQ) (g0 : RatQ)
    (hg0 : 0 ≤ g0) (hl1 : finSum (fun k => RatQ.abs (alpha k)) ≤ 2) :
    ∃ k : Fin N, halfQ * g0 * (alpha k * alpha k) ≤
      ((2 : RatQ) * g0) / (RatQ.ofNat N * RatQ.ofNat N) := by
  rcases finSum_exists_le_avg hN (fun k => RatQ.abs (alpha k)) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hNpos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos hN
  have hNsqpos : (0 : RatQ) < RatQ.ofNat N * RatQ.ofNat N := RatQ.mul_pos hNpos hNpos
  have hle2 : RatQ.ofNat N * RatQ.abs (alpha k) ≤ 2 := RatQ.le_trans hk hl1
  have hnn : 0 ≤ RatQ.ofNat N * RatQ.abs (alpha k) := RatQ.mul_nonneg hNpos.1 (RatQ.abs_nonneg _)
  have hsq : (RatQ.ofNat N * RatQ.abs (alpha k)) * (RatQ.ofNat N * RatQ.abs (alpha k)) ≤ (2 : RatQ) * 2 :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hnn hle2)
      (RatQ.mul_le_mul_of_nonneg_right (by show (0 : Int) * 1 ≤ 2 * 1; omega) hle2)
  have hsq' : (RatQ.ofNat N * RatQ.ofNat N) * (alpha k * alpha k) ≤ 4 := by
    have h4 : (2 : RatQ) * 2 = 4 := Quotient.sound (by show (2 * 2 : Int) * 1 = 4 * (1 * 1); omega)
    rw [← RatQ.abs_sq (alpha k)]
    have heq : (RatQ.ofNat N * RatQ.ofNat N) * (RatQ.abs (alpha k) * RatQ.abs (alpha k)) =
               (RatQ.ofNat N * RatQ.abs (alpha k)) * (RatQ.ofNat N * RatQ.abs (alpha k)) := by ac_rfl
    rw [heq, ← h4]; exact hsq
  apply RatQ.le_div_of_mul_le hNsqpos
  have h24 : halfQ * (4 : RatQ) = 2 := Quotient.sound (by show (1 * 4 : Int) * 1 = 2 * (2 * 1); omega)
  calc (halfQ * g0 * (alpha k * alpha k)) * (RatQ.ofNat N * RatQ.ofNat N)
      = (halfQ * g0) * ((RatQ.ofNat N * RatQ.ofNat N) * (alpha k * alpha k)) := by ac_rfl
    _ ≤ (halfQ * g0) * 4 := RatQ.mul_le_mul_of_nonneg_left (RatQ.mul_nonneg halfQ_nonneg hg0) hsq'
    _ = (halfQ * 4) * g0 := by ac_rfl
    _ = (2 : RatQ) * g0 := by rw [h24]

/-- Theorem 30 (Exact `ℤ₂` Fermion Parity Conservation): `[S a, P] = 0 ∀ a ⇒ E_σ(P) = 0`. -/
theorem parity_commutes_gives_kernel {d m : Nat} (s : Fin d → RatQ) (w : Fin m → RatQ)
    (S : Fin m → Mat d) (P : Mat d) (hP : ∀ a, mComm (S a) P = fun _ _ => 0) :
    weightedDirichlet s w S P = 0 := by
  unfold weightedDirichlet
  have hz : ∀ a : Fin m, w a * kmsNormSq s (mComm (S a) P) = 0 := by
    intro a; rw [hP a]
    have h0 : kmsNormSq s (fun _ _ => 0) = 0 := by
      unfold kmsNormSq kmsInner; simp only [RatQ.mul_zero, finSum_zero]
    rw [h0, RatQ.mul_zero]
  simp only [hz, finSum_zero, RatQ.mul_zero]

/-- Theorem 31 (Pythagorean Delocalization Metric Bound `0 ≤ w_{>d}² ≤ 1`). -/
theorem pythagorean_delocalization_unit_interval (norm_proj_sq norm_tail_sq : RatQ)
    (hp : 0 ≤ norm_proj_sq) (ht : 0 ≤ norm_tail_sq) (hpos : 0 < norm_proj_sq + norm_tail_sq) :
    0 ≤ norm_tail_sq / (norm_proj_sq + norm_tail_sq) ∧
    norm_tail_sq / (norm_proj_sq + norm_tail_sq) ≤ 1 := by
  constructor
  · exact RatQ.mul_nonneg ht (RatQ.inv_pos hpos).1
  · apply RatQ.div_le_of_le_mul hpos
    rw [RatQ.one_mul]
    have := RatQ.add_le_add hp (RatQ.le_refl norm_tail_sq)
    rw [RatQ.zero_add] at this; exact this

/-! ## Part 6: Refutation of v1 Prop. 8.4, Coherent-Subspace KMS–BKM Bridge, & Resource Horizon -/

/-- Theorem 32 (Exact Rational Refutation of Version 1 Proposition 8.4):
    `E(O)/‖O‖² = (4 + 1/2)/(1 + 1) = 9/4 ≥ 2` yet `E(O_off)/‖O_off‖² = 1/2 < 2`. -/
theorem counterexample_v1_prop84_offdiag_drop :
    let e_diag : RatQ := 4
    let e_off  : RatQ := halfQ
    let n_diag : RatQ := 1
    let n_off  : RatQ := 1
    (2 : RatQ) ≤ (e_diag + e_off) / (n_diag + n_off) ∧
    e_off / n_off < (2 : RatQ) := by
  intro e_diag e_off n_diag n_off
  dsimp only [e_diag, e_off, n_diag, n_off]
  have h11 : (1 : RatQ) + 1 = 2 := Quotient.sound (by show (1 * 1 + 1 * 1 : Int) * 1 = 2 * (1 * 1); omega)
  constructor
  · rw [h11]
    have h2pos : (0 : RatQ) < 2 := RatQ.ofNat_pos (n := 2) (by omega)
    apply RatQ.le_div_of_mul_le h2pos
    have h4 : (2 : RatQ) * 2 = 4 := Quotient.sound (by show (2 * 2 : Int) * 1 = 4 * (1 * 1); omega)
    rw [h4]
    have := RatQ.add_le_add (RatQ.le_refl (4 : RatQ)) halfQ_nonneg
    rw [RatQ.add_zero] at this; exact this
  · rw [RatQ.div_one]
    constructor
    · show (1 : Int) * 1 ≤ 2 * 2; omega
    · intro heq; have hq := Quotient.exact heq; change (1 : Int) * 1 = 2 * 2 at hq; omega

/-- Theorem 33 (Exact Single-Bohr-Sector KMS–BKM Factor Cancellation):
    `2 (φ e) / (φ n) = 2 e / n`. -/
theorem bkm_kms_single_sector_exact_cancellation (phi e n : RatQ) (hphi : 0 < phi) (hn : 0 < n) :
    ((2 : RatQ) * (phi * e)) / (phi * n) = ((2 : RatQ) * e) / n := by
  have hpn : phi * n ≠ 0 := RatQ.ne_zero_of_pos (RatQ.mul_pos hphi hn)
  have hne : n ≠ 0 := RatQ.ne_zero_of_pos hn
  calc ((2 : RatQ) * (phi * e)) / (phi * n)
      = (((2 : RatQ) * e) / n * (phi * n)) / (phi * n) := by
        congr 1
        calc (2 : RatQ) * (phi * e) = phi * ((2 : RatQ) * e) := by ac_rfl
          _ = phi * (((2 : RatQ) * e) / n * n) := by rw [RatQ.div_mul_cancel hne]
          _ = ((2 : RatQ) * e) / n * (phi * n) := by ac_rfl
    _ = ((2 : RatQ) * e) / n := RatQ.mul_div_cancel hpn

/-- Theorem 34 (Exact Multi-Sector Two-Sided BKM–KMS Sandwich). -/
theorem bkm_kms_multisector_two_sided_sandwich {m : Nat} (phi e n : Fin m → RatQ) (phi_min : RatQ)
    (hpmin : 0 < phi_min)
    (hphi_lo : ∀ i, phi_min ≤ phi i) (hphi_hi : ∀ i, phi i ≤ 1)
    (he : ∀ i, 0 ≤ e i) (hn : ∀ i, 0 ≤ n i) (hnsum : 0 < finSum n) :
    (2 : RatQ) * phi_min * (finSum e / finSum n) ≤
      ((2 : RatQ) * finSum (fun i => phi i * e i)) / finSum (fun i => phi i * n i) ∧
    ((2 : RatQ) * finSum (fun i => phi i * e i)) / finSum (fun i => phi i * n i) ≤
      ((2 : RatQ) / phi_min) * (finSum e / finSum n) := by
  have h1 : phi_min * finSum n ≤ finSum (fun i => phi i * n i) := by
    rw [← finSum_mul_left]
    exact finSum_le_finSum (fun i => RatQ.mul_le_mul_of_nonneg_right (hn i) (hphi_lo i))
  have h2 : finSum (fun i => phi i * n i) ≤ finSum n := by
    calc finSum (fun i => phi i * n i) ≤ finSum (fun i => 1 * n i) :=
          finSum_le_finSum (fun i => RatQ.mul_le_mul_of_nonneg_right (hn i) (hphi_hi i))
      _ = finSum n := by rw [finSum_mul_left, RatQ.one_mul]
  have h3 : phi_min * finSum e ≤ finSum (fun i => phi i * e i) := by
    rw [← finSum_mul_left]
    exact finSum_le_finSum (fun i => RatQ.mul_le_mul_of_nonneg_right (he i) (hphi_lo i))
  have h4 : finSum (fun i => phi i * e i) ≤ finSum e := by
    calc finSum (fun i => phi i * e i) ≤ finSum (fun i => 1 * e i) :=
          finSum_le_finSum (fun i => RatQ.mul_le_mul_of_nonneg_right (he i) (hphi_hi i))
      _ = finSum e := by rw [finSum_mul_left, RatQ.one_mul]
  have hden_pos : 0 < finSum (fun i => phi i * n i) :=
    RatQ.pos_of_pos_le (RatQ.mul_pos hpmin hnsum) h1
  have h2pos : (0 : RatQ) ≤ 2 := by show (0 : Int) * 1 ≤ 2 * 1; omega
  have hesum_nn : 0 ≤ finSum e := finSum_nonneg he
  constructor
  · apply RatQ.le_div_of_mul_le hden_pos
    have hmul : (2 : RatQ) * phi_min * (finSum e / finSum n) * finSum (fun i => phi i * n i) ≤
                (2 : RatQ) * phi_min * (finSum e / finSum n) * finSum n :=
      RatQ.mul_le_mul_of_nonneg_left
        (RatQ.mul_nonneg (RatQ.mul_nonneg h2pos hpmin.1)
          (RatQ.mul_nonneg hesum_nn (RatQ.inv_pos hnsum).1)) h2
    have hcancel : (2 : RatQ) * phi_min * (finSum e / finSum n) * finSum n =
                   (2 : RatQ) * (phi_min * finSum e) := by
      calc (2 : RatQ) * phi_min * (finSum e / finSum n) * finSum n
          = (2 : RatQ) * phi_min * ((finSum e / finSum n) * finSum n) := by ac_rfl
        _ = (2 : RatQ) * phi_min * finSum e := by rw [RatQ.div_mul_cancel (RatQ.ne_zero_of_pos hnsum)]
        _ = (2 : RatQ) * (phi_min * finSum e) := by ac_rfl
    rw [hcancel] at hmul
    exact RatQ.le_trans hmul (RatQ.mul_le_mul_of_nonneg_left h2pos h3)
  · apply RatQ.div_le_of_le_mul hden_pos
    have hlow : ((2 : RatQ) / phi_min) * (finSum e / finSum n) * (phi_min * finSum n) ≤
                ((2 : RatQ) / phi_min) * (finSum e / finSum n) * finSum (fun i => phi i * n i) :=
      RatQ.mul_le_mul_of_nonneg_left
        (RatQ.mul_nonneg (RatQ.mul_nonneg h2pos (RatQ.inv_pos hpmin).1)
          (RatQ.mul_nonneg hesum_nn (RatQ.inv_pos hnsum).1)) h1
    have hcancel : ((2 : RatQ) / phi_min) * (finSum e / finSum n) * (phi_min * finSum n) =
                   (2 : RatQ) * finSum e := by
      calc ((2 : RatQ) / phi_min) * (finSum e / finSum n) * (phi_min * finSum n)
          = (((2 : RatQ) / phi_min) * phi_min) * ((finSum e / finSum n) * finSum n) := by ac_rfl
        _ = (2 : RatQ) * finSum e := by
          rw [RatQ.div_mul_cancel (RatQ.ne_zero_of_pos hpmin),
              RatQ.div_mul_cancel (RatQ.ne_zero_of_pos hnsum)]
    rw [hcancel] at hlow
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left h2pos h4) hlow

/-- Theorem 35 (Linearized Thermodynamic Power Floor from Coherent Spectral Gap). -/
theorem linearized_power_floor_from_coherent_gap
    (kBT P_extra C_coh C_dot phi_min E N kappa_off : RatQ)
    (hkBT : 0 ≤ kBT) (hC : 0 < C_coh) (hpmin : 0 ≤ phi_min)
    (hpow : kBT * C_dot ≤ P_extra)
    (hbkm : (2 : RatQ) * phi_min * (E / N) ≤ C_dot / C_coh)
    (hfloor : kappa_off ≤ E / N) :
    (2 : RatQ) * kBT * phi_min * kappa_off ≤ P_extra / C_coh := by
  have h2nn : (0 : RatQ) ≤ 2 := by show (0 : Int) * 1 ≤ 2 * 1; omega
  have h1 : (2 : RatQ) * phi_min * kappa_off ≤ C_dot / C_coh :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left (RatQ.mul_nonneg h2nn hpmin) hfloor) hbkm
  have h2 : kBT * ((2 : RatQ) * phi_min * kappa_off) ≤ kBT * (C_dot / C_coh) :=
    RatQ.mul_le_mul_of_nonneg_left hkBT h1
  have h3 : kBT * (C_dot / C_coh) = (kBT * C_dot) / C_coh := by
    show kBT * (C_dot * RatQ.inv C_coh) = (kBT * C_dot) * RatQ.inv C_coh
    exact (RatQ.mul_assoc kBT C_dot (RatQ.inv C_coh)).symm
  rw [h3] at h2
  have h4 : (kBT * C_dot) / C_coh ≤ P_extra / C_coh := RatQ.div_le_div_of_le_left hC hpow
  have hl : (2 : RatQ) * kBT * phi_min * kappa_off = kBT * ((2 : RatQ) * phi_min * kappa_off) := by ac_rfl
  rw [hl]; exact RatQ.le_trans h2 h4

/-- Theorem 36 (Non-Perturbative Resource-Horizon No-Go under Pinching-Relative MLSI). -/
theorem pinching_mlsi_resource_horizon_nogo
    (kBT alpha_coh C_coh C0 C_dot P_extra P_max : RatQ)
    (hkBT : 0 ≤ kBT) (ha : 0 ≤ alpha_coh)
    (hC0 : C0 ≤ C_coh) (hmlsi : alpha_coh * C_coh ≤ C_dot)
    (hpow : kBT * C_dot ≤ P_extra) (hbudget : P_max < kBT * (alpha_coh * C0)) :
    P_max < P_extra := by
  have h1 : alpha_coh * C0 ≤ C_dot :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left ha hC0) hmlsi
  have h2 : kBT * (alpha_coh * C0) ≤ P_extra :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hkBT h1) hpow
  exact RatQ.lt_of_lt_of_le hbudget h2

/-- Theorem 37 (Thermodynamic-Limit Horizon Recession under `1/N` Dilution). -/
theorem dilution_recedes_horizon_power
    (B C_dil P_max P_req kappa : RatQ) (N : Nat) (hN : 0 < N)
    (hB : 0 ≤ B) (hkap : kappa ≤ C_dil / RatQ.ofNat N)
    (hreq : P_req ≤ B * kappa) (hlarge : B * C_dil < P_max * RatQ.ofNat N) :
    P_req < P_max := by
  have hNpos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos hN
  have h1 : P_req ≤ (B * C_dil) / RatQ.ofNat N := by
    have hmul : B * kappa ≤ B * (C_dil / RatQ.ofNat N) :=
      RatQ.mul_le_mul_of_nonneg_left hB hkap
    have heq : B * (C_dil / RatQ.ofNat N) = (B * C_dil) / RatQ.ofNat N := by
      show B * (C_dil * RatQ.inv (RatQ.ofNat N)) = (B * C_dil) * RatQ.inv (RatQ.ofNat N)
      exact (RatQ.mul_assoc B C_dil _).symm
    rw [heq] at hmul
    exact RatQ.le_trans hreq hmul
  have h2 : (B * C_dil) / RatQ.ofNat N < P_max := RatQ.div_lt_of_lt_mul hNpos hlarge
  exact RatQ.lt_of_le_of_lt h1 h2

/-- Theorem 38 (Exact Open-TFIM Standing-Wave Boundary Amplitude Bound `Φ_{1k}² ≤ 2 / N`):
    For every `h > J > 0`, `c ∈ [-1, 1]` (`c = cos q_k`), and `N ≥ 1`, using the exact identity
    `(h² + J² - 2 h J c) - h² (1 - c²) = (J - h c)² ≥ 0` and `h(h - J c) ≥ 0`,
    `2 h² (1 - c²) / (N (h² + J² - 2 h J c) + h (h - J c)) ≤ 2 / N`. -/
theorem standing_wave_boundary_amplitude_le_two_inv_N (h J c : RatQ) (N : Nat) (hN : 0 < N)
    (hJ : 0 < J) (hgt : J < h) (hc_lo : -(1 : RatQ) ≤ c) (hc_hi : c ≤ 1) :
    let epsSq : RatQ := h * h + J * J - (2 : RatQ) * (h * J * c)
    let tail  : RatQ := h * (h - J * c)
    ((2 : RatQ) * (h * h * (1 - c * c))) / (RatQ.ofNat N * epsSq + tail) ≤ (2 : RatQ) / RatQ.ofNat N := by
  intro epsSq tail
  have hh_pos : 0 < h := RatQ.lt_of_lt_of_le hJ hgt.1
  have h1c : 0 ≤ h - J * c := by
    have hJc : J * c ≤ J := by
      have := RatQ.mul_le_mul_of_nonneg_left hJ.1 hc_hi
      rw [RatQ.mul_one] at this; exact this
    exact RatQ.sub_nonneg_of_le (RatQ.le_trans hJc hgt.1)
  have htail_nn : 0 ≤ tail := RatQ.mul_nonneg hh_pos.1 h1c
  have hgap : (h - J) * (h - J) ≤ epsSq := by
    dsimp only [epsSq]
    apply RatQ.le_of_sub_nonneg
    have h2 : (2 : RatQ) = 1 + 1 := Quotient.sound (by show (2 : Int) * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
    have hdiff : (h * h + J * J - (2 : RatQ) * (h * J * c)) - (h - J) * (h - J) =
                 (2 : RatQ) * (h * J) * (1 - c) := by
      rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_one, RatQ.mul_comm J h]
      rw [h2, RatQ.right_distrib, RatQ.one_mul, RatQ.right_distrib, RatQ.one_mul]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.right_distrib]
      have ha1 : h * h + -(h * h) = 0 := RatQ.add_right_neg _
      have ha2 : J * J + -(J * J) = 0 := RatQ.add_right_neg _
      have hreorder : h * h + J * J + (-(h * J * c) + -(h * J * c)) +
                      (-(h * h) + h * J + (h * J + -(J * J))) =
                      (h * h + -(h * h)) + (J * J + -(J * J)) +
                      (h * J + h * J + (-(h * J * c) + -(h * J * c))) := by ac_rfl
      rw [hreorder, ha1, ha2, RatQ.zero_add, RatQ.zero_add]
    rw [hdiff]
    have h2nn : (0 : RatQ) ≤ 2 := by show (0 : Int) * 1 ≤ 2 * 1; omega
    exact RatQ.mul_nonneg (RatQ.mul_nonneg h2nn (RatQ.mul_nonneg hh_pos.1 hJ.1)) (RatQ.sub_nonneg_of_le hc_hi)
  have hhj_pos : 0 < h - J := by
    refine ⟨RatQ.sub_nonneg_of_le hgt.1, ?_⟩
    intro heq
    have h1 : h = J := by
      calc h = (h - J) + J := by rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_left_neg, RatQ.add_zero]
        _ = 0 + J := by rw [← heq]
        _ = J := RatQ.zero_add J
    exact hgt.2 h1.symm
  have heps_pos : 0 < epsSq := RatQ.pos_of_pos_le (RatQ.mul_pos hhj_pos hhj_pos) hgap
  have hNpos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos hN
  have hden_ge : RatQ.ofNat N * epsSq ≤ RatQ.ofNat N * epsSq + tail := by
    have := RatQ.add_le_add (RatQ.le_refl (RatQ.ofNat N * epsSq)) htail_nn
    rw [RatQ.add_zero] at this; exact this
  have hsin_le : h * h * (1 - c * c) ≤ epsSq := by
    dsimp only [epsSq]
    apply RatQ.le_of_sub_nonneg
    have h2 : (2 : RatQ) = 1 + 1 := Quotient.sound (by show (2 : Int) * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)
    have hsq_id : (h * h + J * J - (2 : RatQ) * (h * J * c)) - h * h * (1 - c * c) =
                  (J - h * c) * (J - h * c) := by
      rw [RatQ.mul_sub, RatQ.mul_one, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, h2,
          RatQ.right_distrib, RatQ.one_mul]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
      have ha : h * h + -(h * h) = 0 := RatQ.add_right_neg _
      have hr : h * h + J * J + (-(h * J * c) + -(h * J * c)) + (-(h * h) + h * h * (c * c)) =
                (h * h + -(h * h)) + (J * J + -(J * (h * c)) + (-(h * c * J) + h * c * (h * c))) := by
        have m1 : -(h * J * c) = -(J * (h * c)) := congrArg Neg.neg (by ac_rfl)
        have m2 : -(h * J * c) = -(h * c * J) := congrArg Neg.neg (by ac_rfl)
        have m3 : h * h * (c * c) = h * c * (h * c) := by ac_rfl
        have m12 : -(h * J * c) + -(h * J * c) = -(J * (h * c)) + -(h * c * J) :=
          Eq.trans (congrArg (· + -(h * J * c)) m1) (congrArg (-(J * (h * c)) + ·) m2)
        rw [m12, m3]; ac_rfl
      rw [hr, ha, RatQ.zero_add]
    rw [hsq_id]; exact RatQ.sq_nonneg _
  have h2nn : (0 : RatQ) ≤ 2 := by show (0 : Int) * 1 ≤ 2 * 1; omega
  have hcsq_le : c * c ≤ 1 := by
    apply RatQ.le_of_sub_nonneg
    have hf : 1 - c * c = (1 - c) * (1 + c) := by
      rw [RatQ.sub_mul, RatQ.left_distrib, RatQ.left_distrib, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one]
      simp only [RatQ.sub_eq_add_neg, RatQ.neg_add]
      have : c + -c = 0 := RatQ.add_right_neg c
      calc 1 + -(c * c) = 1 + 0 + -(c * c) := by rw [RatQ.add_zero]
        _ = 1 + (c + -c) + -(c * c) := by rw [this]
        _ = 1 + c + (-c + -(c * c)) := by ac_rfl
    rw [hf]
    have h1mc : 0 ≤ 1 - c := RatQ.sub_nonneg_of_le hc_hi
    have h1pc : 0 ≤ 1 + c := by
      have := RatQ.add_le_add (RatQ.le_refl (1 : RatQ)) hc_lo
      rw [RatQ.add_right_neg] at this; exact this
    exact RatQ.mul_nonneg h1mc h1pc
  have hnum_nn : 0 ≤ (2 : RatQ) * (h * h * (1 - c * c)) :=
    RatQ.mul_nonneg h2nn (RatQ.mul_nonneg (RatQ.sq_nonneg h) (RatQ.sub_nonneg_of_le hcsq_le))
  have hstep1 : ((2 : RatQ) * (h * h * (1 - c * c))) / (RatQ.ofNat N * epsSq + tail) ≤
                ((2 : RatQ) * (h * h * (1 - c * c))) / (RatQ.ofNat N * epsSq) :=
    RatQ.div_le_div_of_le_right hnum_nn (RatQ.mul_pos hNpos heps_pos) hden_ge
  have hstep2 : ((2 : RatQ) * (h * h * (1 - c * c))) / (RatQ.ofNat N * epsSq) ≤
                (2 : RatQ) / RatQ.ofNat N := by
    apply RatQ.div_le_of_le_mul (RatQ.mul_pos hNpos heps_pos)
    have hcancel : (2 : RatQ) / RatQ.ofNat N * (RatQ.ofNat N * epsSq) = (2 : RatQ) * epsSq := by
      calc (2 : RatQ) / RatQ.ofNat N * (RatQ.ofNat N * epsSq)
          = ((2 : RatQ) / RatQ.ofNat N * RatQ.ofNat N) * epsSq := (RatQ.mul_assoc _ _ _).symm
        _ = (2 : RatQ) * epsSq := by rw [RatQ.div_mul_cancel (RatQ.ne_zero_of_pos hNpos)]
    rw [hcancel]
    exact RatQ.mul_le_mul_of_nonneg_left h2nn hsin_le
  exact RatQ.le_trans hstep1 hstep2

/-- Theorem 39 (Exact Odd-Parity Anticommuting Spectator Mode Spectrum):
    For an odd-parity Bogoliubov operator, each spectator mode `r` acts on diagonal `{|0⟩⟨0|, |1⟩⟨1|}`
    coefficients `(a, b)` via `M_r(a, b) = (-γ₋(a + b), -γ₊(a + b))`: the parity vector `(1, -1)`
    (representing `1 - 2 n_r`) is an exact zero eigenmode, and `(γ₋, γ₊)` (representing
    `f_r (1 - n_r) + (1 - f_r) n_r`) has exact eigenvalue `-(γ₊ + γ₋)`. -/
theorem odd_parity_spectator_eigenvalues (gp gm : RatQ) :
    let act : RatQ → RatQ → RatQ × RatQ := fun a b => (-(gm * (a + b)), -(gp * (a + b)))
    act 1 (-1) = (0, 0) ∧
    act gm gp = (-(gp + gm) * gm, -(gp + gm) * gp) := by
  intro act; dsimp only [act]
  constructor
  · rw [RatQ.add_right_neg, RatQ.mul_zero, RatQ.mul_zero, RatQ.neg_zero]
  · rw [RatQ.add_comm gm gp, RatQ.neg_mul, RatQ.neg_mul, RatQ.mul_comm (gp + gm) gm,
        RatQ.mul_comm (gp + gm) gp]

end RateInheritanceDavies
