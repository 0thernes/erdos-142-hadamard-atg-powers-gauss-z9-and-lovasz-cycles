/-
Copyright (c) 2026 Alexander Stephen Donahue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Wave7Crowns.Core

Zero-Mathlib exact ordered-field kernel (`QRat` = ℚ and `QS5` = ℚ(√5)) equipped
with `Lean.Grind.CommRing` instances, exact `Fin` summations and products,
Bernoulli inequality, and constructive all-`s` AM-GM over `QRat`.
-/

namespace Wave7Crowns

/-! ## 1. Exact Rational Field `QRat` (Quotient with Automatic GCD Reduction) -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace RawQ

def equiv (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : RawQ) : equiv a a := rfl
theorem equiv_symm {a b : RawQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RawQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb h1

def reduce (q : RawQ) : RawQ :=
  let g := Nat.gcd q.num.natAbs q.den
  if hg : 0 < g then
    { num := q.num / (g : Int)
      den := q.den / g
      den_pos := Nat.div_pos (Nat.le_of_dvd q.den_pos (Nat.gcd_dvd_right _ _)) hg }
  else q

theorem reduce_equiv (q : RawQ) : equiv q.reduce q := by
  unfold reduce
  dsimp only
  split
  · rename_i hg
    unfold equiv
    let g := Nat.gcd q.num.natAbs q.den
    have hd : g ∣ q.den := Nat.gcd_dvd_right q.num.natAbs q.den
    have hn_nat : g ∣ q.num.natAbs := Nat.gcd_dvd_left q.num.natAbs q.den
    have hn : (g : Int) ∣ q.num := by
      rcases hn_nat with ⟨k, hk⟩
      cases hq : q.num with
      | ofNat m =>
        refine ⟨(k : Int), ?_⟩
        rw [hq] at hk
        have hm : m = g * k := hk
        show (m : Int) = (g : Int) * (k : Int)
        exact_mod_cast hm
      | negSucc m =>
        refine ⟨-(k : Int), ?_⟩
        rw [hq] at hk
        have hm : m + 1 = g * k := hk
        have hneg : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
        rw [hneg, hm]
        push_cast
        grind
    have hmul_n : (q.num / (g : Int)) * (g : Int) = q.num := Int.ediv_mul_cancel hn
    have hmul_d : ((q.den / g : Nat) : Int) * (g : Int) = (q.den : Int) := by
      exact_mod_cast Nat.div_mul_cancel hd
    have hg0 : (g : Int) ≠ 0 := by omega
    apply Int.eq_of_mul_eq_mul_right hg0
    grind
  · exact equiv_refl q

def add (a b : RawQ) : RawQ :=
  RawQ.reduce { num := a.num * (b.den : Int) + b.num * (a.den : Int)
                den := a.den * b.den
                den_pos := Nat.mul_pos a.den_pos b.den_pos }

def neg (a : RawQ) : RawQ :=
  { num := -a.num, den := a.den, den_pos := a.den_pos }

def mul (a b : RawQ) : RawQ :=
  RawQ.reduce { num := a.num * b.num
                den := a.den * b.den
                den_pos := Nat.mul_pos a.den_pos b.den_pos }

def inv (a : RawQ) : RawQ :=
  if h : a.num = 0 then
    { num := 0, den := 1, den_pos := Nat.zero_lt_one }
  else if hpos : 0 < a.num then
    { num := (a.den : Int), den := a.num.natAbs, den_pos := by omega }
  else
    { num := -(a.den : Int), den := a.num.natAbs, den_pos := by omega }

def le (a b : RawQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance : DecidableRel equiv := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))
instance : DecidableRel le := fun a b =>
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

end RawQ

instance rawQSetoid : Setoid RawQ where
  r := RawQ.equiv
  iseqv := ⟨RawQ.equiv_refl, RawQ.equiv_symm, RawQ.equiv_trans⟩

def QRat : Type := Quotient rawQSetoid

namespace QRat

def mk (n : Int) (d : Nat) (hd : 0 < d) : QRat :=
  Quotient.mk rawQSetoid (RawQ.reduce ⟨n, d, hd⟩)

theorem mk_eq (n : Int) (d : Nat) (hd : 0 < d) :
    mk n d hd = Quotient.mk rawQSetoid ⟨n, d, hd⟩ :=
  Quotient.sound (RawQ.reduce_equiv ⟨n, d, hd⟩)

def ofInt (n : Int) : QRat := Quotient.mk rawQSetoid ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QRat := ofInt (n : Int)

instance : NatCast QRat := ⟨ofNat⟩
instance : IntCast QRat := ⟨ofInt⟩
instance (n : Nat) : OfNat QRat n := ⟨ofNat n⟩

private theorem add_resp (a₁ b₁ a₂ b₂ : RawQ) (ha : RawQ.equiv a₁ a₂) (hb : RawQ.equiv b₁ b₂) :
    RawQ.equiv (RawQ.add a₁ b₁) (RawQ.add a₂ b₂) := by
  apply RawQ.equiv_trans (RawQ.reduce_equiv _)
  apply RawQ.equiv_symm
  apply RawQ.equiv_trans (RawQ.reduce_equiv _)
  apply RawQ.equiv_symm
  unfold RawQ.equiv at *; dsimp only; push_cast; grind

def add : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (RawQ.add a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (add_resp a₁ b₁ a₂ b₂ ha hb))

private theorem neg_resp (a₁ a₂ : RawQ) (ha : RawQ.equiv a₁ a₂) :
    RawQ.equiv (RawQ.neg a₁) (RawQ.neg a₂) := by
  unfold RawQ.equiv RawQ.neg at *; dsimp only; grind

def neg : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk rawQSetoid (RawQ.neg a))
    (fun a₁ a₂ ha => Quotient.sound (neg_resp a₁ a₂ ha))

def sub (a b : QRat) : QRat := add a (neg b)

private theorem mul_resp (a₁ b₁ a₂ b₂ : RawQ) (ha : RawQ.equiv a₁ a₂) (hb : RawQ.equiv b₁ b₂) :
    RawQ.equiv (RawQ.mul a₁ b₁) (RawQ.mul a₂ b₂) := by
  apply RawQ.equiv_trans (RawQ.reduce_equiv _)
  apply RawQ.equiv_symm
  apply RawQ.equiv_trans (RawQ.reduce_equiv _)
  apply RawQ.equiv_symm
  unfold RawQ.equiv at *; dsimp only; push_cast; grind

def mul : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (RawQ.mul a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (mul_resp a₁ b₁ a₂ b₂ ha hb))

private theorem inv_resp (a₁ a₂ : RawQ) (ha : RawQ.equiv a₁ a₂) :
    RawQ.equiv (RawQ.inv a₁) (RawQ.inv a₂) := by
  unfold RawQ.equiv RawQ.inv at *
  have hd1 : (0 : Int) < (a₁.den : Int) := by exact_mod_cast a₁.den_pos
  have hd2 : (0 : Int) < (a₂.den : Int) := by exact_mod_cast a₂.den_pos
  by_cases h1 : a₁.num = 0
  · have h2 : a₂.num = 0 := by
      have : a₂.num * (a₁.den : Int) = 0 := by grind
      rcases Int.mul_eq_zero.mp this with h | h <;> omega
    simp [h1, h2]
  · have h2 : a₂.num ≠ 0 := by
      intro hz
      have : a₁.num * (a₂.den : Int) = 0 := by grind
      rcases Int.mul_eq_zero.mp this with h | h
      · exact h1 h
      · omega
    by_cases hp1 : 0 < a₁.num
    · have hp2 : 0 < a₂.num := by
        have hmul : 0 < a₂.num * (a₁.den : Int) := by rw [← ha]; exact Int.mul_pos hp1 hd2
        by_cases hle : 0 < a₂.num
        · exact hle
        · have : a₂.num * (a₁.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte]
      have ha1 : (a₁.num.natAbs : Int) = a₁.num := by omega
      have ha2 : (a₂.num.natAbs : Int) = a₂.num := by omega
      rw [ha1, ha2]; grind
    · have hp2 : ¬ (0 < a₂.num) := by
        intro hp2
        have hmul : 0 < a₁.num * (a₂.den : Int) := by rw [ha]; exact Int.mul_pos hp2 hd1
        have : a₁.num * (a₂.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte]
      have ha1 : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have ha2 : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [ha1, ha2]; grind

def inv : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk rawQSetoid (RawQ.inv a))
    (fun a₁ a₂ ha => Quotient.sound (inv_resp a₁ a₂ ha))

def div (a b : QRat) : QRat := mul a (inv b)

instance : Add QRat := ⟨add⟩
instance : Neg QRat := ⟨neg⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : Div QRat := ⟨div⟩
instance : SMul Nat QRat := ⟨fun n x => ofNat n * x⟩
instance : SMul Int QRat := ⟨fun n x => ofInt n * x⟩

def pow (x : QRat) : Nat → QRat
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow QRat Nat QRat := ⟨pow⟩

theorem le_resp (a₁ b₁ a₂ b₂ : RawQ) (ha : RawQ.equiv a₁ a₂) (hb : RawQ.equiv b₁ b₂) :
    RawQ.le a₁ b₁ = RawQ.le a₂ b₂ := by
  apply propext
  unfold RawQ.le RawQ.equiv at *
  have hd1 : (0 : Int) < (a₁.den : Int) := by exact_mod_cast a₁.den_pos
  have hd2 : (0 : Int) < (a₂.den : Int) := by exact_mod_cast a₂.den_pos
  have he1 : (0 : Int) < (b₁.den : Int) := by exact_mod_cast b₁.den_pos
  have he2 : (0 : Int) < (b₂.den : Int) := by exact_mod_cast b₂.den_pos
  have h12 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) := Int.mul_pos hd2 he2
  have h21 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) := Int.mul_pos hd1 he1
  constructor
  · intro h
    have hm : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
            ≤ b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hl : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
            = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
    have hr : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
            = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
    rw [hl, hr] at hm
    by_cases hok : a₂.num * (b₂.den : Int) ≤ b₂.num * (a₂.den : Int)
    · exact hok
    · have : b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
           < a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) :=
        Int.mul_lt_mul_of_pos_right (by omega) h21
      omega
  · intro h
    have hm : a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
            ≤ b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hl : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
            = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
    have hr : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
            = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
    rw [← hl, ← hr] at hm
    by_cases hok : a₁.num * (b₁.den : Int) ≤ b₁.num * (a₁.den : Int)
    · exact hok
    · have : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
           < a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) :=
        Int.mul_lt_mul_of_pos_right (by omega) h12
      omega

def le : QRat → QRat → Prop := Quotient.lift₂ RawQ.le le_resp
def lt (a b : QRat) : Prop := le a b ∧ a ≠ b

instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

private def beqRaw (a b : RawQ) : Bool := decide (RawQ.equiv a b)

private theorem beqRaw_resp (a₁ b₁ a₂ b₂ : RawQ) (ha : RawQ.equiv a₁ a₂) (hb : RawQ.equiv b₁ b₂) :
    beqRaw a₁ b₁ = beqRaw a₂ b₂ := by
  unfold beqRaw
  have hiff : RawQ.equiv a₁ b₁ ↔ RawQ.equiv a₂ b₂ :=
    ⟨fun h => RawQ.equiv_trans (RawQ.equiv_symm ha) (RawQ.equiv_trans h hb),
     fun h => RawQ.equiv_trans ha (RawQ.equiv_trans h (RawQ.equiv_symm hb))⟩
  by_cases h : RawQ.equiv a₁ b₁
  · simp [h, hiff.mp h]
  · have h2 : ¬ RawQ.equiv a₂ b₂ := fun hc => h (hiff.mpr hc)
    simp [h, h2]

def beq : QRat → QRat → Bool := Quotient.lift₂ beqRaw beqRaw_resp

theorem beq_iff (a b : QRat) : beq a b = true ↔ a = b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change decide (RawQ.equiv x y) = true ↔ Quotient.mk rawQSetoid x = Quotient.mk rawQSetoid y
  rw [decide_eq_true_eq]
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

instance : DecidableEq QRat := fun a b =>
  if h : beq a b = true then isTrue ((beq_iff a b).mp h)
  else isFalse (fun heq => h ((beq_iff a b).mpr heq))

private def bleRaw (a b : RawQ) : Bool := decide (RawQ.le a b)

private theorem bleRaw_resp (a₁ b₁ a₂ b₂ : RawQ) (ha : RawQ.equiv a₁ a₂) (hb : RawQ.equiv b₁ b₂) :
    bleRaw a₁ b₁ = bleRaw a₂ b₂ := by
  unfold bleRaw
  have heq : RawQ.le a₁ b₁ = RawQ.le a₂ b₂ := le_resp a₁ b₁ a₂ b₂ ha hb
  simp [heq]

def ble : QRat → QRat → Bool := Quotient.lift₂ bleRaw bleRaw_resp

theorem ble_iff (a b : QRat) : ble a b = true ↔ a ≤ b := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change decide (RawQ.le x y) = true ↔ RawQ.le x y
  exact @decide_eq_true_iff (RawQ.le x y) _

instance instDecidableLe (a b : QRat) : Decidable (a ≤ b) :=
  if h : ble a b = true then isTrue ((ble_iff a b).mp h)
  else isFalse (fun hle => h ((ble_iff a b).mpr hle))

instance instDecidableLt (a b : QRat) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a ≤ b ∧ a ≠ b))

/-! ### Ring Axioms & `Lean.Grind.CommRing QRat` -/

private def qmk (x : RawQ) : QRat := Quotient.mk rawQSetoid x

private theorem add_mk (a b : RawQ) :
    qmk a + qmk b =
    qmk ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
  Quotient.sound (show RawQ.equiv _ _ from RawQ.reduce_equiv _)

private theorem mul_mk (a b : RawQ) :
    qmk a * qmk b =
    qmk ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
  Quotient.sound (show RawQ.equiv _ _ from RawQ.reduce_equiv _)

theorem add_comm (a b : QRat) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change qmk x + qmk y = qmk y + qmk x
  rw [add_mk, add_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem add_assoc (a b c : QRat) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change (qmk x + qmk y) + qmk z = qmk x + (qmk y + qmk z)
  rw [add_mk, add_mk, add_mk, add_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem zero_add (a : QRat) : 0 + a = a := by
  refine Quotient.inductionOn a fun x => ?_
  change qmk ⟨0, 1, Nat.zero_lt_one⟩ + qmk x = qmk x
  rw [add_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem add_zero (a : QRat) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : QRat) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun x => ?_
  change qmk x + qmk (RawQ.neg x) = qmk ⟨0, 1, Nat.zero_lt_one⟩
  rw [add_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.neg; dsimp only; push_cast; grind

theorem neg_add_cancel (a : QRat) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (a b : QRat) : a - b = a + (-b) := rfl
theorem mul_comm (a b : QRat) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change qmk x * qmk y = qmk y * qmk x
  rw [mul_mk, mul_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem mul_assoc (a b c : QRat) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change (qmk x * qmk y) * qmk z = qmk x * (qmk y * qmk z)
  rw [mul_mk, mul_mk, mul_mk, mul_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem one_mul (a : QRat) : 1 * a = a := by
  refine Quotient.inductionOn a fun x => ?_
  change qmk ⟨1, 1, Nat.zero_lt_one⟩ * qmk x = qmk x
  rw [mul_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem mul_one (a : QRat) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : QRat) : 0 * a = 0 := by
  refine Quotient.inductionOn a fun x => ?_
  change qmk ⟨0, 1, Nat.zero_lt_one⟩ * qmk x = qmk ⟨0, 1, Nat.zero_lt_one⟩
  rw [mul_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem mul_zero (a : QRat) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : QRat) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change qmk x * (qmk y + qmk z) = qmk x * qmk y + qmk x * qmk z
  rw [add_mk, mul_mk, mul_mk, mul_mk, add_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; push_cast; grind

theorem right_distrib (a b c : QRat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : QRat) : (-a) * b = -(a * b) := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change qmk (RawQ.neg x) * qmk y = -(qmk x * qmk y)
  rw [mul_mk, mul_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.neg; dsimp only; push_cast; grind

theorem mul_neg (a b : QRat) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem ofInt_add (m n : Int) : ofInt (m + n) = ofInt m + ofInt n := by
  change qmk _ = qmk _ + qmk _
  rw [add_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; omega

theorem ofInt_mul (m n : Int) : ofInt (m * n) = ofInt m * ofInt n := by
  change qmk _ = qmk _ * qmk _
  rw [mul_mk]; apply Quotient.sound; rfl

theorem ofInt_neg (m : Int) : ofInt (-m) = -ofInt m := by
  apply Quotient.sound; rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; push_cast; exact ofInt_add m n

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; push_cast; exact ofInt_mul m n

theorem ofNat_pow (m k : Nat) : ofNat (m ^ k) = (ofNat m) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, ofNat_mul, ih]; rfl

theorem ofInt_inj {m n : Int} (h : ofInt m = ofInt n) : m = n := by
  have he : RawQ.equiv ⟨m, 1, Nat.zero_lt_one⟩ ⟨n, 1, Nat.zero_lt_one⟩ := Quotient.exact h
  unfold RawQ.equiv at he; dsimp only at he; omega

theorem ofNat_inj {m n : Nat} (h : ofNat m = ofNat n) : m = n := by
  have := ofInt_inj h; omega

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat n ≠ 0 := fun h => by
  have h' : ofNat n = ofNat 0 := h
  have := ofNat_inj h'; omega

instance : Lean.Grind.Semiring QRat where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun a => ofNat_add a 1
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl

instance : Lean.Grind.Ring QRat where
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul := fun i a => by
    change ofInt (-i) * a = -(ofInt i * a)
    rw [ofInt_neg, neg_mul]
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => ofInt_neg i

instance : Lean.Grind.CommRing QRat where
  mul_comm := mul_comm

theorem sub_self (a : QRat) : a - a = 0 := by grind
theorem neg_neg (a : QRat) : -(-a) = a := by grind
theorem neg_add (a b : QRat) : -(a + b) = (-a) + (-b) := by grind
theorem mul_sub (a b c : QRat) : a * (b - c) = a * b - a * c := by grind
theorem sub_mul (a b c : QRat) : (a - b) * c = a * c - b * c := by grind

theorem mul_inv_cancel {a : QRat} (ha : a ≠ 0) : a * inv a = 1 := by
  revert ha
  refine Quotient.inductionOn a fun x hx => ?_
  have hnum : x.num ≠ 0 := by
    intro h0; apply hx; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; rw [h0]; simp
  change qmk x * qmk (RawQ.inv x) = qmk ⟨1, 1, Nat.zero_lt_one⟩
  rw [mul_mk]; apply Quotient.sound; change RawQ.equiv _ _; unfold RawQ.equiv RawQ.inv
  by_cases hp : 0 < x.num
  · simp only [hnum, hp, ↓reduceDIte]
    have ha' : (x.num.natAbs : Int) = x.num := by omega
    push_cast; rw [ha']; grind
  · simp only [hnum, hp, ↓reduceDIte]
    have ha' : (x.num.natAbs : Int) = -x.num := by omega
    push_cast; rw [ha']; grind

theorem inv_mul_cancel {a : QRat} (ha : a ≠ 0) : inv a * a = 1 := by rw [mul_comm, mul_inv_cancel ha]
theorem div_mul_cancel {a b : QRat} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * inv b) * b = a; rw [mul_assoc, inv_mul_cancel hb, mul_one]
theorem mul_div_cancel {a b : QRat} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * inv b = a; rw [mul_assoc, mul_inv_cancel hb, mul_one]

theorem mul_eq_zero {a b : QRat} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      calc b = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
        _ = inv a * (a * b) := mul_assoc _ _ _
        _ = 0 := by rw [h, mul_zero]
  · rintro (rfl | rfl) <;> grind

theorem eq_of_mul_eq_mul_left {c a b : QRat} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have : c * (a - b) = 0 := by grind
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hc
  · grind

theorem eq_of_mul_eq_mul_right {c a b : QRat} (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  eq_of_mul_eq_mul_left hc (by grind)

/-! ### Order Laws for `QRat` -/

theorem le_refl (a : QRat) : a ≤ a := by
  refine Quotient.inductionOn a fun x => ?_
  change RawQ.le x x; unfold RawQ.le; omega

theorem le_antisymm {a b : QRat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  revert h1 h2
  refine Quotient.inductionOn₂ a b fun x y h1 h2 => ?_
  have h1' : RawQ.le x y := h1
  have h2' : RawQ.le y x := h2
  apply Quotient.sound; change RawQ.equiv x y; unfold RawQ.equiv RawQ.le at *; omega

theorem le_trans {a b c : QRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  revert h1 h2
  refine Quotient.inductionOn₃ a b c fun x y z h1 h2 => ?_
  have h1' : RawQ.le x y := h1
  have h2' : RawQ.le y z := h2
  change RawQ.le x z; unfold RawQ.le at *
  have hy : (0 : Int) < (y.den : Int) := by exact_mod_cast y.den_pos
  have hx : (0 : Int) < (x.den : Int) := by exact_mod_cast x.den_pos
  have hz : (0 : Int) < (z.den : Int) := by exact_mod_cast z.den_pos
  have m1 := Int.mul_le_mul_of_nonneg_right h1' (by omega : (0 : Int) ≤ z.den)
  have m2 := Int.mul_le_mul_of_nonneg_right h2' (by omega : (0 : Int) ≤ x.den)
  have m3 : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
    have e1 : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) := by grind
    have e2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by grind
    have e3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by grind
    omega
  by_cases hok : x.num * (z.den : Int) ≤ z.num * (x.den : Int)
  · exact hok
  · have : z.num * (x.den : Int) * (y.den : Int) < x.num * (z.den : Int) * (y.den : Int) :=
      Int.mul_lt_mul_of_pos_right (by omega) hy
    omega

theorem le_total (a b : QRat) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change RawQ.le x y ∨ RawQ.le y x; unfold RawQ.le; omega

theorem not_le {a b : QRat} : ¬ (a ≤ b) ↔ b < a := by
  constructor
  · intro h
    rcases le_total a b with h1 | h2
    · exact absurd h1 h
    · exact ⟨h2, fun heq => h (heq ▸ le_refl b)⟩
  · rintro ⟨hba, hne⟩ hab; exact hne (le_antisymm hba hab)

theorem le_of_lt {a b : QRat} (h : a < b) : a ≤ b := h.1
theorem lt_of_le_of_lt {a b c : QRat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩
theorem lt_of_lt_of_le {a b c : QRat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩
theorem lt_trans {a b c : QRat} (h1 : a < b) (h2 : b < c) : a < c := lt_of_lt_of_le h1 h2.1

theorem add_le_add_left {a b : QRat} (h : a ≤ b) (c : QRat) : c + a ≤ c + b := by
  revert h
  refine Quotient.inductionOn₃ a b c fun x y z h => ?_
  have h' : RawQ.le x y := h
  change qmk z + qmk x ≤ qmk z + qmk y
  rw [add_mk, add_mk]; change RawQ.le _ _; unfold RawQ.le at *; dsimp only; push_cast
  have hz : (0 : Int) < (z.den : Int) := by exact_mod_cast z.den_pos
  have hz2 : (0 : Int) ≤ (z.den : Int) * (z.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right h' hz2
  have e1 : (z.num * ↑x.den + x.num * ↑z.den) * (↑z.den * ↑y.den)
          = z.num * ↑x.den * (↑z.den * ↑y.den) + x.num * ↑y.den * (↑z.den * ↑z.den) := by grind
  have e2 : (z.num * ↑y.den + y.num * ↑z.den) * (↑z.den * ↑x.den)
          = z.num * ↑x.den * (↑z.den * ↑y.den) + y.num * ↑x.den * (↑z.den * ↑z.den) := by grind
  omega

theorem add_le_add_right {a b : QRat} (h : a ≤ b) (c : QRat) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_nonneg {a b : QRat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb; rwa [zero_add] at this

theorem le_iff_sub_nonneg {a b : QRat} : a ≤ b ↔ 0 ≤ b - a := by
  constructor
  · intro h; have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  · intro h; have := add_le_add_right h a
    have h1 : 0 + a = a := by grind
    have h2 : (b - a) + a = b := by grind
    rwa [h1, h2] at this

theorem neg_nonneg_of_nonpos {a : QRat} (h : a ≤ 0) : 0 ≤ -a := by
  have := le_iff_sub_nonneg.mp h; have h1 : (0 : QRat) - a = -a := by grind
  rwa [h1] at this

theorem mul_nonneg {a b : QRat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  revert ha hb
  refine Quotient.inductionOn₂ a b fun x y ha hb => ?_
  have ha' : RawQ.le ⟨0, 1, Nat.zero_lt_one⟩ x := ha
  have hb' : RawQ.le ⟨0, 1, Nat.zero_lt_one⟩ y := hb
  change qmk ⟨0, 1, Nat.zero_lt_one⟩ ≤ qmk x * qmk y
  rw [mul_mk]; change RawQ.le ⟨0, 1, Nat.zero_lt_one⟩ _; unfold RawQ.le at *; dsimp only at *; push_cast
  have hx : 0 ≤ x.num := by omega
  have hy : 0 ≤ y.num := by omega
  have := Int.mul_nonneg hx hy; omega

theorem mul_pos {a b : QRat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  ⟨mul_nonneg ha.1 hb.1, fun h => by
    rcases mul_eq_zero.mp h.symm with rfl | rfl
    · exact ha.2 rfl
    · exact hb.2 rfl⟩

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [le_iff_sub_nonneg] at h ⊢
  have : c * b - c * a = c * (b - a) := by grind
  rw [this]; exact mul_nonneg hc h

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem sq_nonneg (a : QRat) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hm : 0 ≤ (-a) * (-a) := mul_nonneg (neg_nonneg_of_nonpos h) (neg_nonneg_of_nonpos h)
    have : (-a) * (-a) = a * a := by grind
    rwa [this] at hm

theorem inv_pos {a : QRat} (ha : 0 < a) : 0 < inv a := by
  rcases le_total 0 (inv a) with h | h
  · refine ⟨h, fun hz => ?_⟩
    have h1 := mul_inv_cancel ha.2.symm
    rw [← hz, mul_zero] at h1
    exact (by decide : (0 : QRat) ≠ 1) h1
  · have hm : 0 ≤ a * (-(inv a)) := mul_nonneg ha.1 (neg_nonneg_of_nonpos h)
    rw [mul_neg, mul_inv_cancel ha.2.symm] at hm
    exact absurd hm (by decide)

theorem inv_nonneg {a : QRat} (ha : 0 ≤ a) : 0 ≤ inv a := by
  by_cases hz : a = 0
  · subst hz; decide
  · exact (inv_pos ⟨ha, Ne.symm hz⟩).1

theorem le_of_mul_le_mul_left {c a b : QRat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hm := mul_le_mul_of_nonneg_left h (inv_pos hc).1
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel hc.2.symm, one_mul, one_mul] at hm
  exact hm

theorem le_of_mul_le_mul_right {c a b : QRat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [mul_comm a c, mul_comm b c] at h; exact le_of_mul_le_mul_left hc h

theorem le_of_sq_le_sq {x y : QRat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  rcases le_total x y with hle | hge
  · exact hle
  · have hpos : 0 ≤ x := le_trans hy hge
    have heq : x * x = y * y := le_antisymm h (mul_le_mul hge hge hy hpos)
    have hz : (x - y) * (x + y) = 0 := by grind
    rcases mul_eq_zero.mp hz with hxy | hxpy
    · have : x = y := by grind
      exact this ▸ le_refl y
    · have hx0 : x = 0 := by
        apply le_antisymm _ hpos
        have := add_le_add_left hy x; rw [add_zero, hxpy] at this; exact this
      have hy0 : y = 0 := by grind
      rw [hx0, hy0]; exact le_refl 0

theorem ofNat_nonneg (n : Nat) : (0 : QRat) ≤ ofNat n := by
  change RawQ.le ⟨0, 1, Nat.zero_lt_one⟩ ⟨(n : Int), 1, Nat.zero_lt_one⟩; unfold RawQ.le; dsimp only; omega
theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : QRat) < ofNat n := ⟨ofNat_nonneg n, (ofNat_ne_zero hn).symm⟩
theorem ofNat_le_iff {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  change RawQ.le ⟨(m : Int), 1, Nat.zero_lt_one⟩ ⟨(n : Int), 1, Nat.zero_lt_one⟩ ↔ m ≤ n
  unfold RawQ.le; dsimp only; omega

theorem pow_zero (x : QRat) : x ^ 0 = 1 := rfl
theorem pow_succ (x : QRat) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : QRat) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]
theorem pow_add (x : QRat) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, ih, pow_succ, mul_assoc]
theorem mul_pow (x y : QRat) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; grind
theorem pow_nonneg {x : QRat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [pow_zero]; decide
  | succ n ih => exact mul_nonneg ih hx
theorem pow_pos {x : QRat} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [pow_zero]; decide
  | succ n ih => exact mul_pos ih hx
theorem pow_le_pow_left {x y : QRat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih => exact mul_le_mul ih hxy hx (pow_nonneg (le_trans hx hxy) n)
theorem one_pow (n : Nat) : (1 : QRat) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, one_mul]
theorem pow_mul (x : QRat) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

/-- Bernoulli's inequality over `QRat`: for `1 + u ≥ 0` and all `n : Nat`,
    `1 + n * u ≤ (1 + u)^n`. -/
theorem bernoulli {u : QRat} (hu : 0 ≤ 1 + u) : ∀ n : Nat,
    1 + ofNat n * u ≤ (1 + u) ^ n
  | 0 => by
    have : 1 + ofNat 0 * u = (1 + u) ^ 0 := by
      change 1 + (0 : QRat) * u = 1; grind
    rw [this]; exact le_refl 1
  | n + 1 => by
    have ih := bernoulli hu n
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih hu
    have hexp : (1 + ofNat n * u) * (1 + u) = (1 + ofNat (n + 1) * u) + ofNat n * (u * u) := by
      rw [ofNat_add]; change (1 + ofNat n * u) * (1 + u) = (1 + (ofNat n + 1) * u) + ofNat n * (u * u); grind
    have hstep : 1 + ofNat (n + 1) * u ≤ (1 + ofNat n * u) * (1 + u) := by
      rw [hexp]
      have := add_le_add_left (mul_nonneg (ofNat_nonneg n) (sq_nonneg u)) (1 + ofNat (n + 1) * u)
      rwa [add_zero] at this
    exact le_trans hstep hmul

end QRat

/-! ## 2. Exact `Fin` Summations, Products, and All-`s` AM-GM over `QRat` -/

def finSumQ : ∀ {n : Nat}, (Fin n → QRat) → QRat
  | 0, _ => 0
  | n + 1, f => finSumQ (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def finProdQ : ∀ {n : Nat}, (Fin n → QRat) → QRat
  | 0, _ => 1
  | n + 1, f => finProdQ (fun i : Fin n => f i.castSucc) * f (Fin.last n)

theorem finSumQ_congr {n : Nat} {f g : Fin n → QRat} (h : ∀ i, f i = g i) :
    finSumQ f = finSumQ g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumQ]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finProdQ_congr {n : Nat} {f g : Fin n → QRat} (h : ∀ i, f i = g i) :
    finProdQ f = finProdQ g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finProdQ]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumQ_zero (n : Nat) : finSumQ (fun _ : Fin n => (0 : QRat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumQ, ih, QRat.add_zero]

theorem finSumQ_add {n : Nat} (f g : Fin n → QRat) :
    finSumQ (fun i => f i + g i) = finSumQ f + finSumQ g := by
  induction n with
  | zero => simp [finSumQ, QRat.add_zero]
  | succ n ih => simp only [finSumQ, ih]; grind

theorem finSumQ_neg {n : Nat} (f : Fin n → QRat) :
    finSumQ (fun i => -(f i)) = -(finSumQ f) := by
  induction n with
  | zero => simp only [finSumQ]; decide
  | succ n ih => simp only [finSumQ, ih]; grind

theorem finSumQ_sub {n : Nat} (f g : Fin n → QRat) :
    finSumQ (fun i => f i - g i) = finSumQ f - finSumQ g := by
  simp only [QRat.sub_eq_add_neg, finSumQ_add, finSumQ_neg]

theorem finSumQ_mul_left {n : Nat} (c : QRat) (f : Fin n → QRat) :
    finSumQ (fun i => c * f i) = c * finSumQ f := by
  induction n with
  | zero => simp [finSumQ, QRat.mul_zero]
  | succ n ih => simp only [finSumQ, ih]; grind

theorem finSumQ_mul_right {n : Nat} (f : Fin n → QRat) (c : QRat) :
    finSumQ (fun i => f i * c) = finSumQ f * c := by
  induction n with
  | zero => simp [finSumQ, QRat.zero_mul]
  | succ n ih => simp only [finSumQ, ih]; grind

theorem finSumQ_const (n : Nat) (c : QRat) :
    finSumQ (fun _ : Fin n => c) = QRat.ofNat n * c := by
  induction n with
  | zero => simp only [finSumQ]; change (0 : QRat) = 0 * c; grind
  | succ n ih =>
    simp only [finSumQ, ih, QRat.ofNat_add]
    change QRat.ofNat n * c + c = (QRat.ofNat n + 1) * c; grind

theorem finSumQ_swap {m n : Nat} (f : Fin m → Fin n → QRat) :
    finSumQ (fun i => finSumQ (fun j => f i j)) =
    finSumQ (fun j => finSumQ (fun i => f i j)) := by
  induction m with
  | zero => simp [finSumQ, finSumQ_zero]
  | succ m ih => simp only [finSumQ]; rw [ih, ← finSumQ_add]

theorem finSumQ_nonneg {n : Nat} {f : Fin n → QRat} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSumQ f := by
  induction n with
  | zero => exact QRat.le_refl 0
  | succ n ih => exact QRat.add_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem finSumQ_le {n : Nat} {f g : Fin n → QRat} (h : ∀ i, f i ≤ g i) :
    finSumQ f ≤ finSumQ g := by
  induction n with
  | zero => exact QRat.le_refl 0
  | succ n ih => exact QRat.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSumQ_single {n : Nat} (k : Fin n) (f : Fin n → QRat)
    (hzero : ∀ i, i ≠ k → f i = 0) :
    finSumQ f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumQ]
    by_cases hk : k = Fin.last n
    · subst hk
      have hz : finSumQ (fun i : Fin n => f i.castSucc) = 0 := by
        rw [finSumQ_congr (fun i => hzero i.castSucc (fun heq => by
          have := congrArg Fin.val heq; simp at this; omega))]
        exact finSumQ_zero n
      rw [hz, QRat.zero_add]
    · have hlt : k.val < n := by
        have hk1 := k.isLt; have hk2 : k.val ≠ n := fun hv => hk (Fin.ext hv); omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      rw [hzero (Fin.last n) (Ne.symm hk), QRat.add_zero]
      rw [ih k' (fun i => f i.castSucc) (fun i hi => hzero i.castSucc (fun heq => hi (by
        rw [hk_eq] at heq; exact Fin.ext (by simpa using congrArg Fin.val heq)))), hk_eq]

theorem finSumQ_eq_zero_of_nonneg {n : Nat} {f : Fin n → QRat}
    (hf : ∀ i, 0 ≤ f i) (hsum : finSumQ f = 0) (i : Fin n) : f i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finSumQ] at hsum
    have h1 := finSumQ_nonneg (fun j : Fin n => hf j.castSucc)
    have h2 := hf (Fin.last n)
    have hz2 : f (Fin.last n) = 0 := by
      apply QRat.le_antisymm _ h2
      have := QRat.add_le_add_right h1 (f (Fin.last n)); rwa [QRat.zero_add, hsum] at this
    have hz1 : finSumQ (fun j : Fin n => f j.castSucc) = 0 := by rw [hz2, QRat.add_zero] at hsum; exact hsum
    by_cases hi : i = Fin.last n
    · exact hi ▸ hz2
    · have hlt : i.val < n := by
        have h1' := i.isLt; have h2' : i.val ≠ n := fun hv => hi (Fin.ext hv); omega
      have hi_eq : i = (⟨i.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hi_eq]; exact ih (fun j => hf j.castSucc) hz1 ⟨i.val, hlt⟩

theorem finProdQ_nonneg {n : Nat} {f : Fin n → QRat} (hf : ∀ i, 0 ≤ f i) : 0 ≤ finProdQ f := by
  induction n with
  | zero => simp only [finProdQ]; decide
  | succ n ih => exact QRat.mul_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem finProdQ_le {n : Nat} {f g : Fin n → QRat}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : finProdQ f ≤ finProdQ g := by
  induction n with
  | zero => exact QRat.le_refl 1
  | succ n ih =>
    exact QRat.mul_le_mul (ih (fun i => hf i.castSucc) (fun i => hfg i.castSucc))
      (hfg (Fin.last n)) (hf (Fin.last n))
      (finProdQ_nonneg (fun i => QRat.le_trans (hf i.castSucc) (hfg i.castSucc)))

theorem finProdQ_mul {n : Nat} (f g : Fin n → QRat) :
    finProdQ (fun i => f i * g i) = finProdQ f * finProdQ g := by
  induction n with
  | zero => simp [finProdQ, QRat.one_mul]
  | succ n ih => simp only [finProdQ, ih]; grind

theorem finProdQ_eq_zero_of_exists {n : Nat} {f : Fin n → QRat} {i : Fin n} (hi : f i = 0) :
    finProdQ f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [finProdQ]
    by_cases hlast : i = Fin.last n
    · rw [← hlast, hi, QRat.mul_zero]
    · have hlt : i.val < n := by
        have h1 := i.isLt; have h2 : i.val ≠ n := fun hv => hlast (Fin.ext hv); omega
      have hi' : f (⟨i.val, hlt⟩ : Fin n).castSucc = 0 := by
        have : (⟨i.val, hlt⟩ : Fin n).castSucc = i := Fin.ext rfl; rw [this, hi]
      rw [ih hi', QRat.zero_mul]

/-- Constructive all-`s` AM-GM inequality over `QRat`:
    `s^s * ∏_i f(i) ≤ (∑_i f(i))^s` for all nonnegative `f : Fin s → QRat`. -/
theorem am_gm_qrat : ∀ (s : Nat) (f : Fin s → QRat),
    (∀ i, 0 ≤ f i) →
    (QRat.ofNat s) ^ s * finProdQ f ≤ (finSumQ f) ^ s
  | 0, f, _ => by
    simp only [finProdQ, finSumQ, QRat.pow_zero, QRat.one_mul]; exact QRat.le_refl 1
  | s + 1, f, hf => by
    let g : Fin s → QRat := fun i => f i.castSucc
    let A : QRat := finSumQ g
    let x : QRat := f (Fin.last s)
    have hg : ∀ i, 0 ≤ g i := fun i => hf i.castSucc
    have hA : 0 ≤ A := finSumQ_nonneg hg
    have hx : 0 ≤ x := hf (Fin.last s)
    have hAx : 0 ≤ A + x := QRat.add_nonneg hA hx
    change QRat.ofNat (s + 1) ^ (s + 1) * (finProdQ g * x) ≤ (A + x) ^ (s + 1)
    by_cases hs0 : s = 0
    · subst hs0
      change QRat.ofNat 1 ^ 1 * (1 * x) ≤ (0 + x) ^ 1
      have h1 : QRat.ofNat 1 ^ 1 * (1 * x) = x := by
        rw [QRat.pow_one]; change (1 : QRat) * (1 * x) = x; grind
      have h2 : (0 + x) ^ 1 = x := by rw [QRat.pow_one]; grind
      rw [h1, h2]; exact QRat.le_refl x
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      by_cases hA0 : A = 0
      · have hprod0 : finProdQ g = 0 :=
          finProdQ_eq_zero_of_exists (finSumQ_eq_zero_of_nonneg hg hA0 ⟨0, hs_pos⟩)
        rw [hprod0, QRat.zero_mul, QRat.mul_zero]
        exact QRat.pow_nonneg hAx (s + 1)
      · have hA_pos : 0 < A := ⟨hA, Ne.symm hA0⟩
        have hs_qpos : (0 : QRat) < QRat.ofNat s := QRat.ofNat_pos hs_pos
        have hs1_qpos : (0 : QRat) < QRat.ofNat (s + 1) := QRat.ofNat_pos (Nat.succ_pos s)
        have hden_pos : (0 : QRat) < QRat.ofNat (s + 1) * A := QRat.mul_pos hs1_qpos hA_pos
        let u : QRat := (QRat.ofNat s * x - A) / (QRat.ofNat (s + 1) * A)
        have h1u : 1 + u = (QRat.ofNat s * (A + x)) / (QRat.ofNat (s + 1) * A) := by
          apply QRat.eq_of_mul_eq_mul_right hden_pos.2.symm
          rw [QRat.right_distrib, QRat.one_mul, QRat.div_mul_cancel hden_pos.2.symm,
              QRat.div_mul_cancel hden_pos.2.symm, QRat.ofNat_add]
          change (QRat.ofNat s + 1) * A + (QRat.ofNat s * x - A) = QRat.ofNat s * (A + x); grind
        have h1u_nn : 0 ≤ 1 + u := by
          rw [h1u]; exact QRat.mul_nonneg (QRat.mul_nonneg (QRat.ofNat_nonneg s) hAx) (QRat.inv_nonneg hden_pos.1)
        have h1su : 1 + QRat.ofNat (s + 1) * u = (QRat.ofNat s * x) / A := by
          apply QRat.eq_of_mul_eq_mul_right hA_pos.2.symm
          rw [QRat.right_distrib, QRat.one_mul, QRat.div_mul_cancel hA_pos.2.symm]
          have hstep : QRat.ofNat (s + 1) * u * A = QRat.ofNat s * x - A := by
            have : QRat.ofNat (s + 1) * u * A = u * (QRat.ofNat (s + 1) * A) := by grind
            rw [this, QRat.div_mul_cancel hden_pos.2.symm]
          rw [hstep]; grind
        have hbern : (QRat.ofNat s * x) / A ≤ ((QRat.ofNat s * (A + x)) / (QRat.ofNat (s + 1) * A)) ^ (s + 1) := by
          rw [← h1u, ← h1su]; exact QRat.bernoulli h1u_nn (s + 1)
        have hden_pow_pos : (0 : QRat) < (QRat.ofNat (s + 1) * A) ^ (s + 1) := QRat.pow_pos hden_pos (s + 1)
        have hclear : (QRat.ofNat s * x) / A * (QRat.ofNat (s + 1) * A) ^ (s + 1)
            ≤ (QRat.ofNat s * (A + x)) ^ (s + 1) := by
          have hm := QRat.mul_le_mul_of_nonneg_right hbern hden_pow_pos.1
          have hrhs : ((QRat.ofNat s * (A + x)) / (QRat.ofNat (s + 1) * A)) ^ (s + 1) *
              (QRat.ofNat (s + 1) * A) ^ (s + 1) = (QRat.ofNat s * (A + x)) ^ (s + 1) := by
            rw [← QRat.mul_pow, QRat.div_mul_cancel hden_pos.2.symm]
          rwa [hrhs] at hm
        have hlhs_eq : (QRat.ofNat s * x) / A * (QRat.ofNat (s + 1) * A) ^ (s + 1)
            = QRat.ofNat s * (QRat.ofNat (s + 1) ^ (s + 1) * (A ^ s * x)) := by
          rw [QRat.mul_pow, QRat.pow_succ A s]
          have h1 : (QRat.ofNat s * x) / A * (QRat.ofNat (s + 1) ^ (s + 1) * (A ^ s * A))
              = ((QRat.ofNat s * x) / A * A) * (QRat.ofNat (s + 1) ^ (s + 1) * A ^ s) := by grind
          rw [h1, QRat.div_mul_cancel hA_pos.2.symm]; grind
        have hrhs_eq : (QRat.ofNat s * (A + x)) ^ (s + 1)
            = QRat.ofNat s * (QRat.ofNat s ^ s * (A + x) ^ (s + 1)) := by
          rw [QRat.mul_pow, QRat.pow_succ (QRat.ofNat s) s]; grind
        rw [hlhs_eq, hrhs_eq] at hclear
        have hstep2 := QRat.le_of_mul_le_mul_left hs_qpos hclear
        have hih := QRat.mul_le_mul_of_nonneg_right (am_gm_qrat s g hg) hx
        have hih_full := QRat.mul_le_mul_of_nonneg_left hih (QRat.pow_nonneg (QRat.ofNat_nonneg (s + 1)) (s + 1))
        have hchain := QRat.le_trans hih_full hstep2
        have hrearr : QRat.ofNat (s + 1) ^ (s + 1) * (QRat.ofNat s ^ s * finProdQ g * x)
            = QRat.ofNat s ^ s * (QRat.ofNat (s + 1) ^ (s + 1) * (finProdQ g * x)) := by grind
        rw [hrearr] at hchain
        exact QRat.le_of_mul_le_mul_left (QRat.pow_pos hs_qpos s) hchain

/-! ## 3. Exact Quadratic Field `QS5` = ℚ(√5) with `Lean.Grind.CommRing` & Heron Order -/

structure QS5 where
  a : QRat
  b : QRat
deriving DecidableEq

namespace QS5

def ofQRat (q : QRat) : QS5 := ⟨q, 0⟩
def ofNat (n : Nat) : QS5 := ⟨QRat.ofNat n, 0⟩
def ofInt (n : Int) : QS5 := ⟨QRat.ofInt n, 0⟩
def sqrt5 : QS5 := ⟨0, 1⟩

instance : NatCast QS5 := ⟨ofNat⟩
instance : IntCast QS5 := ⟨ofInt⟩
instance (n : Nat) : OfNat QS5 n := ⟨ofNat n⟩

def add (x y : QS5) : QS5 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : QS5) : QS5 := ⟨-x.a, -x.b⟩
def sub (x y : QS5) : QS5 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : QS5) : QS5 := ⟨x.a * y.a + QRat.ofNat 5 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

instance : Add QS5 := ⟨add⟩
instance : Neg QS5 := ⟨neg⟩
instance : Sub QS5 := ⟨sub⟩
instance : Mul QS5 := ⟨mul⟩
instance : SMul Nat QS5 := ⟨fun n x => ofNat n * x⟩
instance : SMul Int QS5 := ⟨fun n x => ofInt n * x⟩

def pow (x : QS5) : Nat → QS5
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow QS5 Nat QS5 := ⟨pow⟩

theorem ext {x y : QS5} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

theorem add_zero (x : QS5) : x + 0 = x := by
  cases x; apply ext <;> change _ + (0 : QRat) = _ <;> grind
theorem add_comm (x y : QS5) : x + y = y + x := by
  cases x; cases y; apply ext <;> change _ + _ = _ + _ <;> grind
theorem add_assoc (x y z : QS5) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z; apply ext <;> change _ + _ + _ = _ + (_ + _) <;> grind
theorem mul_comm (x y : QS5) : x * y = y * x := by
  cases x; cases y; apply ext
  · change _ * _ + QRat.ofNat 5 * (_ * _) = _ * _ + QRat.ofNat 5 * (_ * _); grind
  · change _ * _ + _ * _ = _ * _ + _ * _; grind
theorem mul_assoc (x y z : QS5) : (x * y) * z = x * (y * z) := by
  cases x; cases y; cases z; apply ext
  · change (_ * _ + QRat.ofNat 5 * (_ * _)) * _ + QRat.ofNat 5 * ((_ * _ + _ * _) * _)
         = _ * (_ * _ + QRat.ofNat 5 * (_ * _)) + QRat.ofNat 5 * (_ * (_ * _ + _ * _)); grind
  · change (_ * _ + QRat.ofNat 5 * (_ * _)) * _ + (_ * _ + _ * _) * _
         = _ * (_ * _ + _ * _) + _ * (_ * _ + QRat.ofNat 5 * (_ * _)); grind
theorem mul_one (x : QS5) : x * 1 = x := by
  cases x; apply ext
  · change _ * (1 : QRat) + QRat.ofNat 5 * (_ * 0) = _; grind
  · change _ * (0 : QRat) + _ * 1 = _; grind
theorem one_mul (x : QS5) : 1 * x = x := by rw [mul_comm, mul_one]
theorem zero_mul (x : QS5) : 0 * x = 0 := by
  cases x; apply ext
  · change (0 : QRat) * _ + QRat.ofNat 5 * (0 * _) = 0; grind
  · change (0 : QRat) * _ + 0 * _ = 0; grind
theorem mul_zero (x : QS5) : x * 0 = 0 := by rw [mul_comm, zero_mul]
theorem left_distrib (x y z : QS5) : x * (y + z) = x * y + x * z := by
  cases x; cases y; cases z; apply ext
  · change _ * (_ + _) + QRat.ofNat 5 * (_ * (_ + _))
         = (_ * _ + QRat.ofNat 5 * (_ * _)) + (_ * _ + QRat.ofNat 5 * (_ * _)); grind
  · change _ * (_ + _) + _ * (_ + _) = (_ * _ + _ * _) + (_ * _ + _ * _); grind
theorem right_distrib (x y z : QS5) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]
theorem neg_add_cancel (x : QS5) : -x + x = 0 := by
  cases x; apply ext <;> change -(_ : QRat) + _ = 0 <;> grind
theorem sub_eq_add_neg (x y : QS5) : x - y = x + -y := rfl

instance : Lean.Grind.Semiring QS5 where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun a => by
    apply ext
    · change QRat.ofNat (a + 1) = QRat.ofNat a + 1; rw [QRat.ofNat_add]; rfl
    · change (0 : QRat) = 0 + 0; grind
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl

instance : Lean.Grind.Ring QS5 where
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul := fun i x => by
    cases x; apply ext
    · change QRat.ofInt (-i) * _ + QRat.ofNat 5 * (0 * _) = -(QRat.ofInt i * _ + QRat.ofNat 5 * (0 * _))
      rw [QRat.ofInt_neg]; grind
    · change QRat.ofInt (-i) * _ + 0 * _ = -(QRat.ofInt i * _ + 0 * _)
      rw [QRat.ofInt_neg]; grind
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => by
    apply ext
    · exact QRat.ofInt_neg i
    · change (0 : QRat) = -0; grind

instance : Lean.Grind.CommRing QS5 where
  mul_comm := mul_comm

theorem sqrt5_sq : sqrt5 * sqrt5 = ofNat 5 := by
  apply ext
  · change (0 : QRat) * 0 + QRat.ofNat 5 * (1 * 1) = QRat.ofNat 5; grind
  · change (0 : QRat) * 1 + 1 * 0 = 0; grind

theorem ofQRat_add (p q : QRat) : ofQRat (p + q) = ofQRat p + ofQRat q := by
  apply ext; rfl; change (0 : QRat) = 0 + 0; grind
theorem ofQRat_mul (p q : QRat) : ofQRat (p * q) = ofQRat p * ofQRat q := by
  apply ext
  · change p * q = p * q + QRat.ofNat 5 * (0 * 0); grind
  · change (0 : QRat) = p * 0 + 0 * q; grind
theorem ofQRat_sub (p q : QRat) : ofQRat (p - q) = ofQRat p - ofQRat q := by
  apply ext; rfl; change (0 : QRat) = 0 - 0; grind

/-- Exact rational Heron sequence converging from above to `√5`:
    `u_0 = 3`, `u_{k+1} = (u_k + 5 / u_k) / 2`. -/
def heron5 : Nat → QRat
  | 0 => QRat.ofNat 3
  | k + 1 =>
    let u := heron5 k
    (u + QRat.ofNat 5 / u) / QRat.ofNat 2

theorem heron5_bounds : ∀ k : Nat,
    QRat.ofNat 2 ≤ heron5 k ∧ heron5 k ≤ QRat.ofNat 3 ∧
    0 ≤ heron5 k * heron5 k - QRat.ofNat 5 ∧
    heron5 k * heron5 k - QRat.ofNat 5 ≤ QRat.ofNat 4 / (QRat.ofNat 4 ^ k)
  | 0 => by
    refine ⟨by decide, by decide, by decide, ?_⟩
    simp [heron5, QRat.pow_zero]; decide
  | k + 1 => by
    rcases heron5_bounds k with ⟨hlo, hhi, hge5, hgap⟩
    let u := heron5 k
    have hu_pos : (0 : QRat) < u := QRat.lt_of_lt_of_le (by decide : (0 : QRat) < QRat.ofNat 2) hlo
    have h2_pos : (0 : QRat) < QRat.ofNat 2 := by decide
    have h2u_pos : (0 : QRat) < QRat.ofNat 2 * u := QRat.mul_pos h2_pos hu_pos
    have hu_next : heron5 (k + 1) = (u * u + QRat.ofNat 5) / (QRat.ofNat 2 * u) := by
      change (u + QRat.ofNat 5 / u) / QRat.ofNat 2 = (u * u + QRat.ofNat 5) / (QRat.ofNat 2 * u)
      apply QRat.eq_of_mul_eq_mul_right h2u_pos.2.symm
      rw [QRat.div_mul_cancel h2u_pos.2.symm]
      calc (u + QRat.ofNat 5 / u) / QRat.ofNat 2 * (QRat.ofNat 2 * u)
          = ((u + QRat.ofNat 5 / u) / QRat.ofNat 2 * QRat.ofNat 2) * u := by grind
        _ = (u + QRat.ofNat 5 / u) * u := by rw [QRat.div_mul_cancel h2_pos.2.symm]
        _ = u * u + (QRat.ofNat 5 / u) * u := by grind
        _ = u * u + QRat.ofNat 5 := by rw [QRat.div_mul_cancel hu_pos.2.symm]
    have h4u2_pos : (0 : QRat) < QRat.ofNat 4 * (u * u) :=
      QRat.mul_pos (by decide : (0 : QRat) < QRat.ofNat 4) (QRat.mul_pos hu_pos hu_pos)
    have hsq_id : heron5 (k + 1) * heron5 (k + 1) - QRat.ofNat 5
        = ((u * u - QRat.ofNat 5) * (u * u - QRat.ofNat 5)) / (QRat.ofNat 4 * (u * u)) := by
      rw [hu_next]
      apply QRat.eq_of_mul_eq_mul_right h4u2_pos.2.symm
      rw [QRat.div_mul_cancel h4u2_pos.2.symm, QRat.sub_mul]
      have hden_sq : (QRat.ofNat 2 * u) * (QRat.ofNat 2 * u) = QRat.ofNat 4 * (u * u) := by
        have h22 : QRat.ofNat 2 * QRat.ofNat 2 = QRat.ofNat 4 := by decide
        grind
      have hterm1 : (u * u + QRat.ofNat 5) / (QRat.ofNat 2 * u) *
            ((u * u + QRat.ofNat 5) / (QRat.ofNat 2 * u)) * (QRat.ofNat 4 * (u * u))
          = (u * u + QRat.ofNat 5) * (u * u + QRat.ofNat 5) := by
        rw [← hden_sq]
        have hstep : ∀ a b : QRat, b ≠ 0 → (a / b) * (a / b) * (b * b) = a * a := fun a b hb => by
          have : (a / b) * (a / b) * (b * b) = ((a / b) * b) * ((a / b) * b) := by grind
          rw [this, QRat.div_mul_cancel hb]
        exact hstep _ _ h2u_pos.2.symm
      rw [hterm1]
      have h54 : QRat.ofNat 5 * QRat.ofNat 4 = QRat.ofNat 20 := by decide
      have h55 : QRat.ofNat 5 + QRat.ofNat 5 = QRat.ofNat 10 := by decide
      have h10 : QRat.ofNat 10 + QRat.ofNat 10 = QRat.ofNat 20 := by decide
      grind
    have hge5_next : 0 ≤ heron5 (k + 1) * heron5 (k + 1) - QRat.ofNat 5 := by
      rw [hsq_id]; exact QRat.mul_nonneg (QRat.sq_nonneg _) (QRat.inv_nonneg h4u2_pos.1)
    have hnext_pos : 0 ≤ heron5 (k + 1) := by
      rw [hu_next]
      exact QRat.mul_nonneg (QRat.add_nonneg (QRat.sq_nonneg u) (QRat.ofNat_nonneg 5))
        (QRat.inv_nonneg h2u_pos.1)
    have hlo_next : QRat.ofNat 2 ≤ heron5 (k + 1) := by
      exact QRat.le_of_sq_le_sq hnext_pos
        (QRat.le_trans (by decide : QRat.ofNat 2 * QRat.ofNat 2 ≤ QRat.ofNat 5)
          (QRat.le_iff_sub_nonneg.mpr hge5_next))
    have hhi_next : heron5 (k + 1) ≤ QRat.ofNat 3 := by
      have hle_u : heron5 (k + 1) ≤ u := by
        rw [hu_next]
        apply QRat.le_of_mul_le_mul_right h2u_pos
        rw [QRat.div_mul_cancel h2u_pos.2.symm]
        have h2uu : u * (QRat.ofNat 2 * u) = u * u + u * u := by
          have h2 : QRat.ofNat 2 = (1 : QRat) + 1 := by decide
          grind
        rw [h2uu]
        exact QRat.add_le_add_left (QRat.le_iff_sub_nonneg.mpr hge5) (u * u)
      exact QRat.le_trans hle_u hhi
    have hgap_next : heron5 (k + 1) * heron5 (k + 1) - QRat.ofNat 5 ≤ QRat.ofNat 4 / (QRat.ofNat 4 ^ (k + 1)) := by
      rw [hsq_id]
      have h4pow_pos : (0 : QRat) < QRat.ofNat 4 ^ k := QRat.pow_pos (by decide) k
      have h4pow_ge1 : (1 : QRat) ≤ QRat.ofNat 4 ^ k := by
        have := QRat.pow_le_pow_left (by decide : (0 : QRat) ≤ 1) (by decide : (1 : QRat) ≤ QRat.ofNat 4) k
        rwa [QRat.one_pow] at this
      have hgap4 : u * u - QRat.ofNat 5 ≤ QRat.ofNat 4 := by
        apply QRat.le_trans hgap
        apply QRat.le_of_mul_le_mul_right h4pow_pos
        rw [QRat.div_mul_cancel h4pow_pos.2.symm]
        have := QRat.mul_le_mul_of_nonneg_left h4pow_ge1 (QRat.ofNat_nonneg 4)
        rwa [QRat.mul_one] at this
      have h16_le : QRat.ofNat 16 ≤ QRat.ofNat 4 * (u * u) := by
        have h4_le_u2 : QRat.ofNat 4 ≤ u * u := by
          have : QRat.ofNat 2 * QRat.ofNat 2 = QRat.ofNat 4 := by decide
          rw [← this]; exact QRat.mul_le_mul hlo hlo (by decide) (QRat.le_trans (by decide) hlo)
        have hm := QRat.mul_le_mul_of_nonneg_left h4_le_u2 (QRat.ofNat_nonneg 4)
        have h44 : QRat.ofNat 4 * QRat.ofNat 4 = QRat.ofNat 16 := by decide
        rwa [h44] at hm
      have h4k1_pos : (0 : QRat) < QRat.ofNat 4 ^ (k + 1) := QRat.pow_pos (by decide) (k + 1)
      apply QRat.le_of_mul_le_mul_right h4u2_pos
      rw [QRat.div_mul_cancel h4u2_pos.2.symm]
      apply QRat.le_of_mul_le_mul_right h4k1_pos
      have hR : QRat.ofNat 4 / (QRat.ofNat 4 ^ (k + 1)) * (QRat.ofNat 4 * (u * u)) * (QRat.ofNat 4 ^ (k + 1))
          = QRat.ofNat 4 * (QRat.ofNat 4 * (u * u)) := by
        have h1 : QRat.ofNat 4 / (QRat.ofNat 4 ^ (k + 1)) * (QRat.ofNat 4 * (u * u)) * (QRat.ofNat 4 ^ (k + 1))
            = (QRat.ofNat 4 / (QRat.ofNat 4 ^ (k + 1)) * QRat.ofNat 4 ^ (k + 1)) * (QRat.ofNat 4 * (u * u)) := by grind
        rw [h1, QRat.div_mul_cancel h4k1_pos.2.symm]
      rw [hR]
      have hgap_cl : (u * u - QRat.ofNat 5) * (QRat.ofNat 4 ^ k) ≤ QRat.ofNat 4 := by
        have hm := QRat.mul_le_mul_of_nonneg_right hgap h4pow_pos.1
        rwa [QRat.div_mul_cancel h4pow_pos.2.symm] at hm
      have hL : (u * u - QRat.ofNat 5) * (u * u - QRat.ofNat 5) * QRat.ofNat 4 ^ (k + 1)
          = QRat.ofNat 4 * ((u * u - QRat.ofNat 5) * ((u * u - QRat.ofNat 5) * QRat.ofNat 4 ^ k)) := by
        rw [QRat.pow_succ]; grind
      rw [hL]
      apply QRat.mul_le_mul_of_nonneg_left _ (QRat.ofNat_nonneg 4)
      have hprod := QRat.mul_le_mul hgap4 hgap_cl (QRat.mul_nonneg hge5 h4pow_pos.1) (QRat.ofNat_nonneg 4)
      have h44 : QRat.ofNat 4 * QRat.ofNat 4 = QRat.ofNat 16 := by decide
      rw [h44] at hprod
      exact QRat.le_trans hprod h16_le
    exact ⟨hlo_next, hhi_next, hge5_next, hgap_next⟩

theorem heron5_gap_small {ε : QRat} (hε : 0 < ε) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → heron5 k * heron5 k - QRat.ofNat 5 ≤ ε := by
  revert hε
  refine Quotient.inductionOn ε fun x hx => ?_
  have hnum_pos : 0 < x.num := by
    have hle : RawQ.le ⟨0, 1, Nat.zero_lt_one⟩ x := hx.1
    have hne : Quotient.mk rawQSetoid ⟨0, 1, Nat.zero_lt_one⟩ ≠ Quotient.mk rawQSetoid x := hx.2
    unfold RawQ.le at hle; dsimp only at hle
    have hx0 : x.num ≠ 0 := fun hz => hne (Quotient.sound (by change RawQ.equiv _ _; unfold RawQ.equiv; dsimp only; rw [hz]; simp))
    omega
  refine ⟨4 * x.den, fun k hk => ?_⟩
  apply QRat.le_trans (heron5_bounds k).2.2.2
  have h4k_pos : (0 : QRat) < QRat.ofNat 4 ^ k := QRat.pow_pos (by decide) k
  apply QRat.le_of_mul_le_mul_right h4k_pos
  rw [QRat.div_mul_cancel h4k_pos.2.symm, ← QRat.ofNat_pow 4 k]
  have hpow_ge : 4 * x.den ≤ 4 ^ k := by
    have hlin : ∀ m : Nat, m ≤ 4 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ m ih =>
        rw [Nat.pow_succ]
        have := Nat.one_le_pow m 4 (by omega)
        omega
    exact Nat.le_trans hk (hlin k)
  change RawQ.le ⟨4, 1, Nat.zero_lt_one⟩ (RawQ.mul x ⟨((4 ^ k : Nat) : Int), 1, Nat.zero_lt_one⟩)
  have hred := QRat.le_resp ⟨4, 1, Nat.zero_lt_one⟩
    (RawQ.mul x ⟨((4 ^ k : Nat) : Int), 1, Nat.zero_lt_one⟩)
    ⟨4, 1, Nat.zero_lt_one⟩
    ⟨x.num * ((4 ^ k : Nat) : Int), x.den * 1, Nat.mul_pos x.den_pos Nat.zero_lt_one⟩
    (RawQ.equiv_refl _)
    (RawQ.reduce_equiv _)
  rw [hred]; unfold RawQ.le; dsimp only
  have h1 : (4 : Int) * (x.den : Int) ≤ (4 ^ k : Nat) := by exact_mod_cast hpow_ge
  have h2 : ((4 ^ k : Nat) : Int) ≤ x.num * ((4 ^ k : Nat) : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ x.num) (by omega : (0 : Int) ≤ ((4 ^ k : Nat) : Int))
    simpa using h
  omega

def evalAt (u : QRat) (x : QS5) : QRat := x.a + x.b * u

theorem evalAt_add (u : QRat) (x y : QS5) :
    evalAt u (x + y) = evalAt u x + evalAt u y := by
  cases x; cases y; unfold evalAt; change (_ + _) + (_ + _) * u = _; grind

theorem evalAt_mul (u : QRat) (x y : QS5) :
    evalAt u (x * y) = evalAt u x * evalAt u y - x.b * y.b * (u * u - QRat.ofNat 5) := by
  cases x; cases y; unfold evalAt
  change (_ * _ + QRat.ofNat 5 * (_ * _)) + (_ * _ + _ * _) * u = _; grind

def nonneg (x : QS5) : Prop :=
  ∀ ε : QRat, 0 < ε → ∃ K : Nat, ∀ k : Nat, K ≤ k → -ε ≤ evalAt (heron5 k) x

theorem nonneg_of_eventual {x : QS5} (h : ∃ K : Nat, ∀ k : Nat, K ≤ k → 0 ≤ evalAt (heron5 k) x) :
    nonneg x := by
  intro ε hε; rcases h with ⟨K, hK⟩
  refine ⟨K, fun k hk => QRat.le_trans ?_ (hK k hk)⟩
  have := QRat.add_le_add_right hε.1 (-ε); rwa [QRat.zero_add, QRat.add_neg_cancel] at this

theorem nonneg_zero : nonneg (0 : QS5) :=
  nonneg_of_eventual ⟨0, fun k _ => by
    have : evalAt (heron5 k) (0 : QS5) = 0 := by unfold evalAt; change (0 : QRat) + 0 * _ = 0; grind
    rw [this]; exact QRat.le_refl 0⟩

theorem nonneg_ofQRat {q : QRat} (hq : 0 ≤ q) : nonneg (ofQRat q) :=
  nonneg_of_eventual ⟨0, fun k _ => by
    have : evalAt (heron5 k) (ofQRat q) = q := by unfold evalAt ofQRat; dsimp only; grind
    rwa [this]⟩

theorem nonneg_ofQRat_mp {q : QRat} (h : nonneg (ofQRat q)) : 0 ≤ q := by
  rcases QRat.le_total 0 q with hge | hle
  · exact hge
  · by_cases h0 : q = 0
    · exact h0 ▸ QRat.le_refl 0
    · have hpos : 0 < -q := ⟨QRat.neg_nonneg_of_nonpos hle, fun hz => h0 (by grind)⟩
      have hε : 0 < (-q) / QRat.ofNat 2 := QRat.mul_pos hpos (QRat.inv_pos (by decide))
      rcases h ((-q) / QRat.ofNat 2) hε with ⟨K, hK⟩
      have hstep := hK K (Nat.le_refl K)
      have hev : evalAt (heron5 K) (ofQRat q) = q := by unfold evalAt ofQRat; dsimp only; grind
      rw [hev] at hstep
      have h2_pos : (0 : QRat) < QRat.ofNat 2 := by decide
      have hm := QRat.mul_le_mul_of_nonneg_right hstep h2_pos.1
      rw [QRat.neg_mul, QRat.div_mul_cancel h2_pos.2.symm, QRat.neg_neg] at hm
      have h2q : q * QRat.ofNat 2 = q + q := by
        have h2 : QRat.ofNat 2 = (1 : QRat) + 1 := by decide
        grind
      rw [h2q] at hm
      have hq0 : 0 ≤ q := by
        have := QRat.add_le_add_left hm (-q)
        have e1 : -q + q = 0 := by grind
        have e2 : -q + (q + q) = q := by grind
        rwa [e1, e2] at this
      exact absurd (QRat.le_antisymm hle hq0) h0

theorem nonneg_add {x y : QS5} (hx : nonneg x) (hy : nonneg y) : nonneg (x + y) := by
  intro ε hε
  have hhalf : 0 < ε / QRat.ofNat 2 := QRat.mul_pos hε (QRat.inv_pos (by decide))
  rcases hx (ε / QRat.ofNat 2) hhalf with ⟨K₁, hK₁⟩
  rcases hy (ε / QRat.ofNat 2) hhalf with ⟨K₂, hK₂⟩
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  rw [evalAt_add]
  have hsum := QRat.add_le_add (hK₁ k (Nat.le_trans (Nat.le_max_left K₁ K₂) hk))
    (hK₂ k (Nat.le_trans (Nat.le_max_right K₁ K₂) hk))
  have hε2 : -(ε / QRat.ofNat 2) + -(ε / QRat.ofNat 2) = -ε := by
    rw [← QRat.neg_add]; congr 1
    have h2 : (QRat.ofNat 2 : QRat) ≠ 0 := by decide
    apply QRat.eq_of_mul_eq_mul_right h2
    rw [QRat.right_distrib, QRat.div_mul_cancel h2]
    have h11 : QRat.ofNat 2 = (1 : QRat) + 1 := by decide
    grind
  rwa [hε2] at hsum

private def qabs (q : QRat) : QRat := if 0 ≤ q then q else -q
private theorem qabs_nonneg (q : QRat) : 0 ≤ qabs q := by
  unfold qabs; split
  · assumption
  · rename_i h; exact QRat.neg_nonneg_of_nonpos (QRat.not_le.mp h).1
private theorem le_qabs (q : QRat) : q ≤ qabs q := by
  unfold qabs; split
  · exact QRat.le_refl q
  · rename_i h; have hlt := QRat.not_le.mp h; exact QRat.le_trans hlt.1 (QRat.neg_nonneg_of_nonpos hlt.1)

theorem sq_nonneg (x : QS5) : nonneg (x * x) := by
  intro ε hε
  let B : QRat := x.b * x.b + 1
  have hB_pos : 0 < B := QRat.lt_of_lt_of_le (by decide : (0 : QRat) < 1)
    (by have := QRat.add_le_add_right (QRat.sq_nonneg x.b) 1; rwa [QRat.zero_add] at this)
  rcases heron5_gap_small (QRat.mul_pos hε (QRat.inv_pos hB_pos)) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  rw [evalAt_mul]
  have hxb_le : x.b * x.b ≤ B := by
    have := QRat.add_le_add_left (by decide : (0 : QRat) ≤ 1) (x.b * x.b); rwa [QRat.add_zero] at this
  have hprod : x.b * x.b * (heron5 k * heron5 k - QRat.ofNat 5) ≤ ε := by
    have h1 := QRat.mul_le_mul hxb_le (hK k hk) (heron5_bounds k).2.2.1 hB_pos.1
    have hBe : B * (ε * B.inv) = ε := by
      have : B * (ε * B.inv) = (ε * B.inv) * B := by grind
      rw [this]; exact QRat.div_mul_cancel hB_pos.2.symm
    rwa [hBe] at h1
  have hneg : -ε ≤ -(x.b * x.b * (heron5 k * heron5 k - QRat.ofNat 5)) := by
    rw [QRat.le_iff_sub_nonneg]
    have : -(x.b * x.b * (heron5 k * heron5 k - QRat.ofNat 5)) - -ε = ε - x.b * x.b * (heron5 k * heron5 k - QRat.ofNat 5) := by grind
    rw [this]; exact QRat.le_iff_sub_nonneg.mp hprod
  have := QRat.add_le_add (QRat.sq_nonneg (evalAt (heron5 k) x)) hneg
  rwa [QRat.zero_add, ← QRat.sub_eq_add_neg] at this

theorem nonneg_mul {x y : QS5} (hx : nonneg x) (hy : nonneg y) : nonneg (x * y) := by
  intro ε hε
  let Mx : QRat := qabs x.a + qabs x.b * QRat.ofNat 3 + 1
  let My : QRat := qabs y.a + qabs y.b * QRat.ofNat 3 + 1
  let Mxy : QRat := qabs (x.b * y.b) + 1
  have hMx : 0 < Mx := QRat.lt_of_lt_of_le (by decide : (0 : QRat) < 1) (by
    have := QRat.add_le_add_right (QRat.add_nonneg (qabs_nonneg x.a) (QRat.mul_nonneg (qabs_nonneg x.b) (QRat.ofNat_nonneg 3))) 1
    rwa [QRat.zero_add] at this)
  have hMy : 0 < My := QRat.lt_of_lt_of_le (by decide : (0 : QRat) < 1) (by
    have := QRat.add_le_add_right (QRat.add_nonneg (qabs_nonneg y.a) (QRat.mul_nonneg (qabs_nonneg y.b) (QRat.ofNat_nonneg 3))) 1
    rwa [QRat.zero_add] at this)
  have hMxy : 0 < Mxy := QRat.lt_of_lt_of_le (by decide : (0 : QRat) < 1) (by
    have := QRat.add_le_add_right (qabs_nonneg (x.b * y.b)) 1; rwa [QRat.zero_add] at this)
  let e3 : QRat := ε / QRat.ofNat 3
  have he3 : 0 < e3 := QRat.mul_pos hε (QRat.inv_pos (by decide))
  have hMy1 : 0 < My + 1 := QRat.lt_of_lt_of_le (by decide : (0 : QRat) < 1) (by
    have := QRat.add_le_add_right hMy.1 1; rwa [QRat.zero_add] at this)
  have hMx1 : 0 < Mx + 1 := QRat.lt_of_lt_of_le (by decide : (0 : QRat) < 1) (by
    have := QRat.add_le_add_right hMx.1 1; rwa [QRat.zero_add] at this)
  let dx : QRat := e3 / (My + 1)
  let dy : QRat := e3 / (Mx + 1)
  let dx' : QRat := if dx ≤ 1 then dx else 1
  have hdx' : 0 < dx' := by unfold dx'; split; exact QRat.mul_pos he3 (QRat.inv_pos hMy1); decide
  have hdx'_le1 : dx' ≤ 1 := by unfold dx'; split; assumption; exact QRat.le_refl 1
  have hdx'_ledx : dx' ≤ dx := by unfold dx'; split; exact QRat.le_refl dx; rename_i h; exact (QRat.not_le.mp h).1
  have hdy : 0 < dy := QRat.mul_pos he3 (QRat.inv_pos hMx1)
  rcases hx dx' hdx' with ⟨Kx, hKx⟩
  rcases hy dy hdy with ⟨Ky, hKy⟩
  rcases heron5_gap_small (QRat.mul_pos he3 (QRat.inv_pos hMxy)) with ⟨Kg, hKg⟩
  refine ⟨max (max Kx Ky) Kg, fun k hk => ?_⟩
  let vx := evalAt (heron5 k) x
  let vy := evalAt (heron5 k) y
  have hvx_lo : -dx' ≤ vx := hKx k (Nat.le_trans (Nat.le_trans (Nat.le_max_left Kx Ky) (Nat.le_max_left _ Kg)) hk)
  have hvy_lo : -dy ≤ vy := hKy k (Nat.le_trans (Nat.le_trans (Nat.le_max_right Kx Ky) (Nat.le_max_left _ Kg)) hk)
  have hu_nn : 0 ≤ heron5 k := QRat.le_trans (by decide : (0 : QRat) ≤ QRat.ofNat 2) (heron5_bounds k).1
  have hvx_hi : vx ≤ Mx := QRat.le_trans
    (QRat.add_le_add (le_qabs x.a) (QRat.mul_le_mul (le_qabs x.b) (heron5_bounds k).2.1 hu_nn (qabs_nonneg x.b)))
    (by have := QRat.add_le_add_left (by decide : (0 : QRat) ≤ 1) (qabs x.a + qabs x.b * QRat.ofNat 3); rwa [QRat.add_zero] at this)
  have hvy_hi : vy ≤ My := QRat.le_trans
    (QRat.add_le_add (le_qabs y.a) (QRat.mul_le_mul (le_qabs y.b) (heron5_bounds k).2.1 hu_nn (qabs_nonneg y.b)))
    (by have := QRat.add_le_add_left (by decide : (0 : QRat) ≤ 1) (qabs y.a + qabs y.b * QRat.ofNat 3); rwa [QRat.add_zero] at this)
  have hpx : 0 ≤ vx + dx' := by have := QRat.add_le_add_right hvx_lo dx'; rwa [QRat.neg_add_cancel] at this
  have hpy : 0 ≤ vy + dy := by have := QRat.add_le_add_right hvy_lo dy; rwa [QRat.neg_add_cancel] at this
  have hmul_nn : 0 ≤ (vx + dx') * (vy + dy) := QRat.mul_nonneg hpx hpy
  have htermA : dx' * vy ≤ e3 := by
    have hvy_le : vy ≤ My + 1 := QRat.le_trans hvy_hi (by have := QRat.add_le_add_left (by decide : (0 : QRat) ≤ 1) My; rwa [QRat.add_zero] at this)
    have h1 := QRat.mul_le_mul_of_nonneg_left hvy_le hdx'.1
    have h2 := QRat.mul_le_mul_of_nonneg_right hdx'_ledx hMy1.1
    rw [QRat.div_mul_cancel hMy1.2.symm] at h2
    exact QRat.le_trans h1 h2
  have htermB : dy * (vx + dx') ≤ e3 := by
    have h1 := QRat.mul_le_mul_of_nonneg_left (QRat.add_le_add hvx_hi hdx'_le1) hdy.1
    rwa [QRat.div_mul_cancel hMx1.2.symm] at h1
  have htermC : x.b * y.b * (heron5 k * heron5 k - QRat.ofNat 5) ≤ e3 := by
    have hxy_le : x.b * y.b ≤ Mxy := QRat.le_trans (le_qabs (x.b * y.b)) (by
      have := QRat.add_le_add_left (by decide : (0 : QRat) ≤ 1) (qabs (x.b * y.b)); rwa [QRat.add_zero] at this)
    have h1 := QRat.mul_le_mul_of_nonneg_right hxy_le (heron5_bounds k).2.2.1
    have h2 := QRat.mul_le_mul_of_nonneg_left (hKg k (Nat.le_trans (Nat.le_max_right _ Kg) hk)) hMxy.1
    have hMe : Mxy * (e3 * Mxy.inv) = e3 := by
      have : Mxy * (e3 * Mxy.inv) = (e3 * Mxy.inv) * Mxy := by grind
      rw [this]; exact QRat.div_mul_cancel hMxy.2.symm
    rw [hMe] at h2
    exact QRat.le_trans h1 h2
  have hsum3 : dx' * vy + dy * (vx + dx') + x.b * y.b * (heron5 k * heron5 k - QRat.ofNat 5) ≤ ε := by
    have h3e : e3 + e3 + e3 = ε := by
      have h3 : (QRat.ofNat 3 : QRat) ≠ 0 := by decide
      apply QRat.eq_of_mul_eq_mul_right h3
      rw [QRat.right_distrib, QRat.right_distrib, QRat.div_mul_cancel h3]
      have h111 : QRat.ofNat 3 = (1 : QRat) + 1 + 1 := by decide
      grind
    rw [← h3e]; exact QRat.add_le_add (QRat.add_le_add htermA htermB) htermC
  rw [evalAt_mul]
  have hfinal : vx * vy - x.b * y.b * (heron5 k * heron5 k - QRat.ofNat 5)
      = (vx + dx') * (vy + dy) - (dx' * vy + dy * (vx + dx') + x.b * y.b * (heron5 k * heron5 k - QRat.ofNat 5)) := by grind
  rw [hfinal]
  have hneg3 : -ε ≤ -(dx' * vy + dy * (vx + dx') + x.b * y.b * (heron5 k * heron5 k - QRat.ofNat 5)) := by
    rw [QRat.le_iff_sub_nonneg]
    have : -(dx' * vy + dy * (vx + dx') + x.b * y.b * (heron5 k * heron5 k - QRat.ofNat 5)) - -ε
         = ε - (dx' * vy + dy * (vx + dx') + x.b * y.b * (heron5 k * heron5 k - QRat.ofNat 5)) := by grind
    rw [this]; exact QRat.le_iff_sub_nonneg.mp hsum3
  have := QRat.add_le_add hmul_nn hneg3
  rwa [QRat.zero_add, ← QRat.sub_eq_add_neg] at this

theorem nonneg_sqrt5 : nonneg sqrt5 :=
  nonneg_of_eventual ⟨0, fun k _ => by
    have : evalAt (heron5 k) sqrt5 = heron5 k := by unfold evalAt sqrt5; dsimp only; grind
    rw [this]; exact QRat.le_trans (by decide : (0 : QRat) ≤ QRat.ofNat 2) (heron5_bounds k).1⟩

theorem nonneg_two_sqrt5_sub_two : nonneg ⟨-(QRat.ofNat 2), QRat.ofNat 2⟩ :=
  nonneg_of_eventual ⟨0, fun k _ => by
    unfold evalAt; dsimp only
    have h2u : QRat.ofNat 2 ≤ QRat.ofNat 2 * heron5 k := by
      have h1 : (1 : QRat) ≤ heron5 k := QRat.le_trans (by decide : (1 : QRat) ≤ QRat.ofNat 2) (heron5_bounds k).1
      have := QRat.mul_le_mul_of_nonneg_left h1 (QRat.ofNat_nonneg 2); rwa [QRat.mul_one] at this
    have : -(QRat.ofNat 2) + QRat.ofNat 2 * heron5 k = QRat.ofNat 2 * heron5 k - QRat.ofNat 2 := by grind
    rw [this]; exact QRat.le_iff_sub_nonneg.mp h2u⟩

end QS5

end Wave7Crowns
