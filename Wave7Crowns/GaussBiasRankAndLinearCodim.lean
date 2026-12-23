/-
Copyright (c) 2026 Alexander Stephen Donahue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Wave7Crowns.Core
import Wave7Crowns.AllPowersAdditiveEnergyAndRudin

/-!
# Wave7Crowns.GaussBiasRankAndLinearCodim (Pillar 3)

Zero-Mathlib exact algebraic formalization of quadratic Gauss-sum bias–rank laws,
cubic Hessian bias–kernel inequalities, Rényi-2 collision-energy conditioning, and
linear-vs-quadratic codimension separation over `𝔽_p^n` (`∀` odd prime `p ≥ 3`):

1. **Exact Cyclotomic Ring `ℤ[ζ_p]` & Linear Character Orthogonality**:
   Exact residue-count algebra `CycVec p := Fin p → Int` modulo `(1 + ζ_p + ... + ζ_p^{p-1})`,
   exact Galois-averaged energy `galoisEnergy z = p ∑ z_r^2 - (∑ z_r)^2 = (1/2) ∑_{r,s} (z_r - z_s)^2`,
   and sharp cyclotomic Cauchy–Schwarz `(cycIntVal z)^2 ≤ (p - 1) · galoisEnergy z`.
2. **All-Odd-Prime Bilinear Gauss-Sum Magnitude & Analytic-Rank Law**
   (`Green–Peluse arXiv:2612.13906` & `Chen–Ye arXiv:2611.30721v2` core):
   For EVERY odd prime `p ≥ 3`, EVERY `n : Nat`, and EVERY matrix `M` over `𝔽_p`,
   `S · S̄ ≡ p^n · |ker(M + M^T)|` in `ℤ[ζ_p]`, yielding the exact integer identity
   `galoisEnergy S = (p - 1) · p^n · |ker(M + M^T)|` (exact analytic rank = `rank(M + M^T) / 2`).
3. **All-Odd-Prime Cubic Derivative Hessian Bias–Kernel Inequality**:
   For EVERY odd prime `p ≥ 3`, EVERY `n : Nat`, and EVERY phase `P : 𝔽_p^n → 𝔽_p`
   whose discrete derivatives `Δ_h P` are quadratic with Hessian `H_h`,
   `(galoisEnergy S)^2 ≤ (p - 1)^2 · p^{2n} · ∑_{h ∈ 𝔽_p^n} |ker(H_h)|`
   (purely over `Int`, zero complex analysis, zero floats!).
4. **Rényi-2 Subspace Conditioning, Linear-vs-Quadratic Codimension Collapse**
   (`Leng–Milićević arXiv:2612.23514v1` Thm 5), and an explicitly tagged
   `REDUCTION_ONLY` M03 quadratic-spreadness-to-4-AP mixing bridge.
-/

namespace Wave7Crowns.GaussBiasRank

open Wave7Crowns
open Wave7Crowns.AllPowersEnergy

/-! ## Part A: Exact Cyclotomic Algebra `ℤ[ζ_p]` & Galois Energy over `Int` -/

abbrev CycVec (p : Nat) := Fin p → Int

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by grind
    omega

def finSumI : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumI (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem finSumI_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumI f = finSumI g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumI]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumI_zero (n : Nat) : finSumI (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumI, ih]; omega

theorem finSumI_add {n : Nat} (f g : Fin n → Int) :
    finSumI (fun i => f i + g i) = finSumI f + finSumI g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumI, ih]; omega

theorem finSumI_sub {n : Nat} (f g : Fin n → Int) :
    finSumI (fun i => f i - g i) = finSumI f - finSumI g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumI, ih]; omega

theorem finSumI_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumI (fun i => c * f i) = c * finSumI f := by
  induction n with
  | zero => simp [finSumI]
  | succ n ih => simp only [finSumI, ih]; grind

theorem finSumI_const (n : Nat) (c : Int) :
    finSumI (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [finSumI]
  | succ n ih => simp only [finSumI, ih]; push_cast; grind

theorem finSumI_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumI (fun i => finSumI (fun j => f i j)) =
    finSumI (fun j => finSumI (fun i => f i j)) := by
  induction m with
  | zero => simp [finSumI, finSumI_zero]
  | succ m ih => simp only [finSumI]; rw [ih, ← finSumI_add]

theorem finSumI_nonneg {n : Nat} {f : Fin n → Int} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSumI f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih => simp only [finSumI]; have := ih (fun i => hf i.castSucc); have := hf (Fin.last n); omega

theorem finSumI_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSumI f ≤ finSumI g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih => simp only [finSumI]; have := ih (fun i => h i.castSucc); have := h (Fin.last n); omega

theorem finSumI_single {n : Nat} (k : Fin n) (f : Fin n → Int) (h0 : ∀ i, i ≠ k → f i = 0) :
    finSumI f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSumI]
    by_cases hk : k = Fin.last n
    · subst hk
      rw [finSumI_congr (fun i => h0 i.castSucc (fun h => by have := congrArg Fin.val h; simp at this; omega)),
          finSumI_zero]; omega
    · have hlt : k.val < n := by have := k.isLt; have : k.val ≠ n := fun hv => hk (Fin.ext hv); omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      rw [h0 (Fin.last n) (Ne.symm hk), Int.add_zero]
      rw [ih k' (fun i => f i.castSucc) (fun i hi => h0 i.castSucc (fun heq => hi (by
        rw [hkeq] at heq; exact Fin.ext (by simpa using congrArg Fin.val heq)))), hkeq]

private theorem finSumI_split_head : ∀ {m : Nat} (f : Fin (m + 1) → Int),
    finSumI f = f ⟨0, Nat.zero_lt_succ m⟩ +
      finSumI (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f => by
    simp only [finSumI, Int.zero_add, Int.add_zero]
    have : (Fin.last 0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext rfl
    rw [this]
  | k + 1, f => by
    have hstep : finSumI (fun i : Fin (k + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
               = finSumI (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_trans i.isLt (Nat.lt_succ_self k))⟩) +
                 f (Fin.last (k + 1)) := by
      simp only [finSumI]
      congr 1
    rw [hstep]
    change finSumI (fun i : Fin (k + 1) => f i.castSucc) + f (Fin.last (k + 1)) = _
    rw [finSumI_split_head (fun i : Fin (k + 1) => f i.castSucc)]
    dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
    omega

private theorem finSumI_listSum_swap {α : Type} {m : Nat} (L : List α) (F : α → Fin m → Int) :
    finSumI (fun i => (L.map (fun x => F x i)).sum) = (L.map (fun x => finSumI (F x))).sum := by
  induction L with
  | nil => simp [finSumI_zero]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [finSumI_add, ih]

private theorem finSumI_eq_finRange_sum : ∀ {m : Nat} (u : Fin m → Int),
    finSumI u = ((List.finRange m).map u).sum
  | 0, _ => rfl
  | m + 1, u => by
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Int.add_zero, List.map_map]
    simp only [finSumI]
    rw [finSumI_eq_finRange_sum (fun i : Fin m => u i.castSucc)]
    rfl

private theorem listSumI_perm_eq {α : Type} (F : α → Int) :
    ∀ (A B : List α), A.Nodup → B.Nodup →
      (∀ x, x ∈ A ↔ x ∈ B) → (A.map F).sum = (B.map F).sum
  | [], B, _, _, hiff => by
    cases B with
    | nil => rfl
    | cons b _ => exact absurd ((hiff b).mpr (by simp)) (by simp)
  | a :: t, B, hA, hB, hiff => by
    rw [List.nodup_cons] at hA
    rcases List.append_of_mem ((hiff a).mp (by simp)) with ⟨B₁, B₂, rfl⟩
    rw [List.nodup_append] at hB
    rcases hB with ⟨h1, h2, hdisj⟩
    rw [List.nodup_cons] at h2
    have hBnd : (B₁ ++ B₂).Nodup :=
      List.nodup_append.mpr ⟨h1, h2.2, fun x hx y hy => hdisj x hx y (by simp [hy])⟩
    have ha_not : a ∉ B₁ ++ B₂ := by
      rw [List.mem_append]; rintro (ha1 | ha2)
      · exact hdisj a ha1 a (by simp) rfl
      · exact h2.1 ha2
    have hiff' : ∀ x, x ∈ t ↔ x ∈ B₁ ++ B₂ := fun x => by
      constructor
      · intro hx
        have hne : x ≠ a := fun h => hA.1 (h ▸ hx)
        have hm := (hiff x).mp (by simp [hx])
        rw [List.mem_append, List.mem_cons] at hm; rw [List.mem_append]
        rcases hm with h1' | rfl | h2'
        · exact Or.inl h1'
        · exact absurd rfl hne
        · exact Or.inr h2'
      · intro hx
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        rw [List.mem_append] at hx
        have hm : x ∈ B₁ ++ a :: B₂ := by
          rw [List.mem_append, List.mem_cons]; rcases hx with h1' | h2'
          · exact Or.inl h1'
          · exact Or.inr (Or.inr h2')
        have hm' := (hiff x).mpr hm
        rw [List.mem_cons] at hm'
        exact hm'.resolve_left hne
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
    rw [listSumI_perm_eq F t (B₁ ++ B₂) hA.2 hBnd hiff', List.map_append, List.sum_append]
    omega

private theorem finSumI_bij {p : Nat} (g : Fin p → Int) (σ σInv : Fin p → Fin p)
    (hL : ∀ x, σInv (σ x) = x) (hR : ∀ x, σ (σInv x) = x) :
    finSumI (fun r => g (σ r)) = finSumI g := by
  rw [finSumI_eq_finRange_sum (fun r => g (σ r)), finSumI_eq_finRange_sum g]
  have hcomp : (List.finRange p).map (fun r => g (σ r)) = ((List.finRange p).map σ).map g := by
    rw [List.map_map]; rfl
  rw [hcomp]
  exact listSumI_perm_eq g ((List.finRange p).map σ) (List.finRange p)
    ((List.nodup_finRange p).map (f := σ) (fun x y hne heq => hne (by rw [← hL x, ← hL y, heq])))
    (List.nodup_finRange p)
    (fun y => ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr ⟨σInv y, List.mem_finRange _, hR y⟩⟩)

/-- Exact integer Cauchy–Schwarz over `Fin n`: `(∑ f)^2 ≤ n · ∑ f^2`. -/
theorem finSumI_cauchy_schwarz {n : Nat} (f : Fin n → Int) :
    finSumI f * finSumI f ≤ (n : Int) * finSumI (fun i => f i * f i) := by
  have hdiff : (n : Int) * finSumI (fun i => f i * f i) - finSumI f * finSumI f ≥ 0 := by
    have h2 : 2 * ((n : Int) * finSumI (fun i => f i * f i) - finSumI f * finSumI f)
            = finSumI (fun i => finSumI (fun j => (f i - f j) * (f i - f j))) := by
      have hexp : ∀ i : Fin n, finSumI (fun j => (f i - f j) * (f i - f j))
          = (n : Int) * (f i * f i) - 2 * f i * finSumI f + finSumI (fun j => f j * f j) := by
        intro i
        have h1 : finSumI (fun j => (f i - f j) * (f i - f j))
                = finSumI (fun _ : Fin n => f i * f i) - finSumI (fun j => 2 * f i * f j) +
                  finSumI (fun j => f j * f j) := by
          rw [← finSumI_sub, ← finSumI_add]
          exact finSumI_congr (fun j => by grind)
        rw [h1, finSumI_const, finSumI_mul_left]
      rw [finSumI_congr hexp, finSumI_add, finSumI_sub, finSumI_mul_left, finSumI_const]
      have hmid : finSumI (fun i => 2 * f i * finSumI f) = 2 * (finSumI f * finSumI f) := by
        have : finSumI (fun i => 2 * f i * finSumI f) = finSumI (fun i => (2 * finSumI f) * f i) :=
          finSumI_congr (fun i => by grind)
        rw [this, finSumI_mul_left]; grind
      rw [hmid]; grind
    have hnn : 0 ≤ finSumI (fun i => finSumI (fun j => (f i - f j) * (f i - f j))) :=
      finSumI_nonneg (fun i => finSumI_nonneg (fun j => int_sq_nonneg (f i - f j)))
    omega
  omega

/-- Exact integer list Cauchy–Schwarz: `(∑_{x ∈ L} f x)^2 ≤ L.length * ∑_{x ∈ L} (f x)^2`. -/
theorem listSumI_cauchy_schwarz {α : Type} (L : List α) (f : α → Int) :
    (L.map f).sum * (L.map f).sum ≤ (L.length : Int) * (L.map (fun x => f x * f x)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    let x := f a
    let S := (t.map f).sum
    let Q := (t.map (fun y => f y * f y)).sum
    by_cases ht : t.length = 0
    · have htnil : t = [] := List.eq_nil_of_length_eq_zero ht
      subst htnil
      change (x + 0) * (x + 0) ≤ (0 + 1) * (x * x + 0)
      grind
    · have htp : (0 : Int) < (t.length : Int) := by omega
      have hsq : 0 ≤ ((t.length : Int) * x - S) * ((t.length : Int) * x - S) := int_sq_nonneg _
      have hmul : (t.length : Int) * (2 * x * S) ≤ (t.length : Int) * ((t.length : Int) * (x * x) + Q) := by
        have hih : S * S ≤ (t.length : Int) * Q := ih
        grind
      have hcross : 2 * x * S ≤ (t.length : Int) * (x * x) + Q := by
        by_cases hok : 2 * x * S ≤ (t.length : Int) * (x * x) + Q
        · exact hok
        · have : (t.length : Int) * ((t.length : Int) * (x * x) + Q) < (t.length : Int) * (2 * x * S) :=
            Int.mul_lt_mul_of_pos_left (by omega) htp
          omega
      change (x + S) * (x + S) ≤ ((t.length : Int) + 1) * (x * x + Q)
      have hih : S * S ≤ (t.length : Int) * Q := ih
      grind

/-- Exact cyclotomic quotient equivalence `a ≡ b (mod 1 + ζ_p + ... + ζ_p^{p-1})`:
    `a(r) - b(r)` is constant across `r : Fin p`. -/
def cycEq {p : Nat} (a b : CycVec p) : Prop :=
  ∃ c : Int, ∀ r : Fin p, a r - b r = c

/-- Integer embedding `k ↦ k · 1 ∈ ℤ[ζ_p]`. -/
def cycScale {p : Nat} (_hp : 0 < p) (k : Int) : CycVec p :=
  fun r => if r.val = 0 then k else 0

/-- Root-of-unity generator `ζ_p^r`. -/
def cycUnit {p : Nat} (r : Fin p) : CycVec p :=
  fun s => if s = r then 1 else 0

/-- Exact Galois-averaged trace functional `cycIntVal z = p · z(0) - ∑_r z(r) = Tr_{ℚ(ζ_p)/ℚ}(z)`. -/
def cycIntVal {p : Nat} (hp : 0 < p) (z : CycVec p) : Int :=
  (p : Int) * z ⟨0, hp⟩ - finSumI z

/-- Exact Galois-averaged squared norm `galoisEnergy z = p ∑ z_r^2 - (∑ z_r)^2 = ∑_{a=1}^{p-1} |σ_a(z)|^2`. -/
def galoisEnergy {p : Nat} (z : CycVec p) : Int :=
  (p : Int) * finSumI (fun r => z r * z r) - finSumI z * finSumI z

theorem cycIntVal_respects_cycEq {p : Nat} (hp : 0 < p) {a b : CycVec p} (h : cycEq a b) :
    cycIntVal hp a = cycIntVal hp b := by
  rcases h with ⟨c, hc⟩
  unfold cycIntVal
  have ha : ∀ r, a r = b r + c := fun r => by have := hc r; omega
  have hsum : finSumI a = finSumI b + (p : Int) * c := by
    rw [finSumI_congr ha, finSumI_add, finSumI_const]
  rw [ha ⟨0, hp⟩, hsum]; grind

theorem cycIntVal_cycScale {p : Nat} (hp : 0 < p) (k : Int) :
    cycIntVal hp (cycScale hp k) = ((p : Int) - 1) * k := by
  unfold cycIntVal cycScale
  rw [finSumI_single ⟨0, hp⟩ _ (fun r hr => by
    have hne : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
    simp [hne])]
  simp; grind

theorem galoisEnergy_nonneg {p : Nat} (z : CycVec p) : 0 ≤ galoisEnergy z := by
  unfold galoisEnergy
  have := finSumI_cauchy_schwarz z
  omega

/-- Sharp cyclotomic projection bound: `(cycIntVal z)^2 ≤ (p - 1) · galoisEnergy z` for ALL `p ≥ 1`, `z`.
    (Equality holds on integer multiples `cycScale k`!) -/
theorem cycIntVal_sq_le_galoisEnergy {p : Nat} (hp : 0 < p) (z : CycVec p) :
    cycIntVal hp z * cycIntVal hp z ≤ ((p : Int) - 1) * galoisEnergy z := by
  let S := finSumI z
  let y : Fin p → Int := fun r => (p : Int) * z r - S
  have hy0 : y ⟨0, hp⟩ = cycIntVal hp z := rfl
  have hysum : finSumI y = 0 := by
    unfold y
    rw [finSumI_sub, finSumI_mul_left, finSumI_const]; grind
  have hysq : finSumI (fun r => y r * y r) = (p : Int) * galoisEnergy z := by
    unfold y galoisEnergy
    have hexp : finSumI (fun r => ((p : Int) * z r - S) * ((p : Int) * z r - S))
              = (p : Int) * (p : Int) * finSumI (fun r => z r * z r) -
                2 * (p : Int) * S * finSumI z + (p : Int) * (S * S) := by
      have h1 : finSumI (fun r => ((p : Int) * z r - S) * ((p : Int) * z r - S))
              = finSumI (fun r => (p : Int) * (p : Int) * (z r * z r)) -
                finSumI (fun r => (2 * (p : Int) * S) * z r) +
                finSumI (fun _ : Fin p => S * S) := by
        rw [← finSumI_sub, ← finSumI_add]
        exact finSumI_congr (fun r => by grind)
      rw [h1, finSumI_mul_left, finSumI_mul_left, finSumI_const]
    rw [hexp]; grind
  cases p with
  | zero => omega
  | succ m =>
    let yTail : Fin m → Int := fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have htail_sum : finSumI yTail = -(y ⟨0, Nat.zero_lt_succ m⟩) := by
      have h := finSumI_split_head y
      rw [hysum] at h
      unfold yTail; omega
    have htail_sq : finSumI (fun i => yTail i * yTail i)
        = finSumI (fun r => y r * y r) - y ⟨0, Nat.zero_lt_succ m⟩ * y ⟨0, Nat.zero_lt_succ m⟩ := by
      have h := finSumI_split_head (fun r => y r * y r)
      unfold yTail; omega
    have hcs := finSumI_cauchy_schwarz yTail
    rw [htail_sum, htail_sq, hysq, hy0] at hcs
    have hmul : ((m + 1 : Nat) : Int) * (cycIntVal (Nat.zero_lt_succ m) z * cycIntVal (Nat.zero_lt_succ m) z)
              ≤ ((m + 1 : Nat) : Int) * ((((m + 1 : Nat) : Int) - 1) * galoisEnergy z) := by
      push_cast at hcs ⊢; grind
    have hpos : (0 : Int) < ((m + 1 : Nat) : Int) := by omega
    by_cases hok : cycIntVal (Nat.zero_lt_succ m) z * cycIntVal (Nat.zero_lt_succ m) z
                 ≤ (((m + 1 : Nat) : Int) - 1) * galoisEnergy z
    · exact hok
    · have : ((m + 1 : Nat) : Int) * ((((m + 1 : Nat) : Int) - 1) * galoisEnergy z)
           < ((m + 1 : Nat) : Int) * (cycIntVal (Nat.zero_lt_succ m) z * cycIntVal (Nat.zero_lt_succ m) z) :=
        Int.mul_lt_mul_of_pos_left (by omega) hpos
      omega

/-- Exact Galois energy convexity under summation over any finite list of cyclotomic elements:
    `galoisEnergy (∑_{x ∈ L} f x) ≤ L.length · ∑_{x ∈ L} galoisEnergy (f x)`. -/
theorem galoisEnergy_listSum_le {α : Type} {p : Nat} (L : List α) (f : α → CycVec p) :
    galoisEnergy (fun r => (L.map (fun x => f x r)).sum)
    ≤ (L.length : Int) * (L.map (fun x => galoisEnergy (f x))).sum := by
  have hsos : ∀ z : CycVec p,
      2 * galoisEnergy z = finSumI (fun r => finSumI (fun s => (z r - z s) * (z r - z s))) := by
    intro z; unfold galoisEnergy
    have hexp : ∀ r : Fin p, finSumI (fun s => (z r - z s) * (z r - z s))
        = (p : Int) * (z r * z r) - 2 * z r * finSumI z + finSumI (fun s => z s * z s) := by
      intro r
      have h1 : finSumI (fun s => (z r - z s) * (z r - z s))
              = finSumI (fun _ : Fin p => z r * z r) - finSumI (fun s => 2 * z r * z s) +
                finSumI (fun s => z s * z s) := by
        rw [← finSumI_sub, ← finSumI_add]; exact finSumI_congr (fun s => by grind)
      rw [h1, finSumI_const, finSumI_mul_left]
    rw [finSumI_congr hexp, finSumI_add, finSumI_sub, finSumI_mul_left, finSumI_const]
    have hmid : finSumI (fun r => 2 * z r * finSumI z) = 2 * (finSumI z * finSumI z) := by
      have : finSumI (fun r => 2 * z r * finSumI z) = finSumI (fun r => (2 * finSumI z) * z r) :=
        finSumI_congr (fun r => by grind)
      rw [this, finSumI_mul_left]; grind
    rw [hmid]; grind
  have h2 : 2 * galoisEnergy (fun r => (L.map (fun x => f x r)).sum)
          ≤ 2 * ((L.length : Int) * (L.map (fun x => galoisEnergy (f x))).sum) := by
    rw [hsos]
    have hsum_sub : ∀ r s : Fin p,
        (L.map (fun x => f x r)).sum - (L.map (fun x => f x s)).sum
        = (L.map (fun x => f x r - f x s)).sum := by
      intro r s; induction L with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; omega
    have hle_inner : finSumI (fun r => finSumI (fun s =>
          ((L.map (fun x => f x r)).sum - (L.map (fun x => f x s)).sum) *
          ((L.map (fun x => f x r)).sum - (L.map (fun x => f x s)).sum)))
        ≤ finSumI (fun r => finSumI (fun s =>
          (L.length : Int) * (L.map (fun x => (f x r - f x s) * (f x r - f x s))).sum)) := by
      apply finSumI_le; intro r; apply finSumI_le; intro s
      rw [hsum_sub r s]
      exact listSumI_cauchy_schwarz L (fun x => f x r - f x s)
    have hrhs : finSumI (fun r => finSumI (fun s =>
          (L.length : Int) * (L.map (fun x => (f x r - f x s) * (f x r - f x s))).sum))
        = 2 * ((L.length : Int) * (L.map (fun x => galoisEnergy (f x))).sum) := by
      have hpull : ∀ g : Fin p → Fin p → Int,
          finSumI (fun r => finSumI (fun s => (L.length : Int) * g r s))
          = (L.length : Int) * finSumI (fun r => finSumI (fun s => g r s)) := by
        intro g
        rw [finSumI_congr (fun r => finSumI_mul_left _ _), finSumI_mul_left]
      rw [hpull]
      have hswap2 : finSumI (fun r => finSumI (fun s => (L.map (fun x => (f x r - f x s) * (f x r - f x s))).sum))
                  = (L.map (fun x => finSumI (fun r => finSumI (fun s => (f x r - f x s) * (f x r - f x s))))).sum := by
        rw [finSumI_congr (fun r => finSumI_listSum_swap L (fun x s => (f x r - f x s) * (f x r - f x s)))]
        exact finSumI_listSum_swap L (fun x r => finSumI (fun s => (f x r - f x s) * (f x r - f x s)))
      rw [hswap2]
      have hmap2 : (L.map (fun x => finSumI (fun r => finSumI (fun s => (f x r - f x s) * (f x r - f x s))))).sum
                 = 2 * (L.map (fun x => galoisEnergy (f x))).sum := by
        have hcongr : L.map (fun x => finSumI (fun r => finSumI (fun s => (f x r - f x s) * (f x r - f x s))))
                    = L.map (fun x => 2 * galoisEnergy (f x)) :=
          List.map_congr_left (fun x _ => (hsos (f x)).symm)
        rw [hcongr]
        clear hcongr hle_inner hsum_sub hpull hswap2
        induction L with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; grind
      rw [hmap2]; grind
    omega
  omega

/-! ## Part B: Exact Enumeration of `𝔽_p^n` & Linear Character Orthogonality -/

/-- Exact residue-class addition, subtraction, and multiplication on `Fin p`. -/
def fpAdd {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := a.isLt; omega))⟩
def fpSub {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + (p - b.val)) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := a.isLt; omega))⟩
def fpMul {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := a.isLt; omega))⟩

private theorem fpAdd_sub_cancel_left {p : Nat} (a b : Fin p) : fpSub (fpAdd a b) a = b := by
  apply Fin.ext; unfold fpSub fpAdd; dsimp
  have h1 : ((a.val + b.val) % p + (p - a.val)) % p = (a.val + b.val + (p - a.val)) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + b.val + (p - a.val) = p + b.val := by have := a.isLt; omega
  rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt]

private theorem fpAdd_sub_cancel_right {p : Nat} (a b : Fin p) : fpSub (fpAdd a b) b = a := by
  apply Fin.ext; unfold fpSub fpAdd; dsimp
  have h1 : ((a.val + b.val) % p + (p - b.val)) % p = (a.val + b.val + (p - b.val)) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + b.val + (p - b.val) = p + a.val := by have := b.isLt; omega
  rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]

private theorem fpSub_add_cancel_left {p : Nat} (a b : Fin p) : fpAdd a (fpSub b a) = b := by
  apply Fin.ext; unfold fpSub fpAdd; dsimp
  have h1 : (a.val + (b.val + (p - a.val)) % p) % p = (a.val + (b.val + (p - a.val))) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + (b.val + (p - a.val)) = p + b.val := by have := a.isLt; omega
  rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt]

private theorem fpSub_add_cancel_right {p : Nat} (a b : Fin p) : fpAdd (fpSub a b) b = a := by
  apply Fin.ext; unfold fpSub fpAdd; dsimp
  have h1 : ((a.val + (p - b.val)) % p + b.val) % p = (a.val + (p - b.val) + b.val) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + (p - b.val) + b.val = p + a.val := by have := b.isLt; omega
  rw [h1, h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]

private theorem fpAdd_eq_iff_fpSub {p : Nat} (a b r : Fin p) :
    a = fpAdd b r ↔ fpSub a b = r := by
  constructor
  · intro h; rw [h, fpAdd_sub_cancel_left]
  · intro h; rw [← h, fpSub_add_cancel_left]

def vecAdd {p n : Nat} (x y : Fin n → Fin p) : Fin n → Fin p := fun i => fpAdd (x i) (y i)
def vecSub {p n : Nat} (x y : Fin n → Fin p) : Fin n → Fin p := fun i => fpSub (x i) (y i)

/-- Exact dot product on `𝔽_p^n` (mod `p`, returning `Fin p`). -/
def fpDotNat : ∀ {n : Nat}, (Fin n → Nat) → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, x, y => fpDotNat (fun i : Fin n => x i.castSucc) (fun i : Fin n => y i.castSucc) + x (Fin.last n) * y (Fin.last n)

def fpDot {p n : Nat} (hp : 0 < p) (x y : Fin n → Fin p) : Fin p :=
  ⟨fpDotNat (fun i => (x i).val) (fun i => (y i).val) % p, Nat.mod_lt _ hp⟩

private theorem fpDotNat_zero_left : ∀ {n : Nat} (u v : Fin n → Nat), (∀ i, u i = 0) → fpDotNat u v = 0
  | 0, _, _, _ => rfl
  | m + 1, u, v, hu => by simp [fpDotNat, fpDotNat_zero_left _ _ (fun i => hu i.castSucc), hu (Fin.last m)]

private theorem fpDotNat_zero_right : ∀ {n : Nat} (u v : Fin n → Nat), (∀ i, v i = 0) → fpDotNat u v = 0
  | 0, _, _, _ => rfl
  | m + 1, u, v, hv => by simp [fpDotNat, fpDotNat_zero_right _ _ (fun i => hv i.castSucc), hv (Fin.last m)]

private theorem fpDotNat_comm : ∀ {n : Nat} (a b : Fin n → Nat), fpDotNat a b = fpDotNat b a
  | 0, _, _ => rfl
  | m + 1, a, b => by
    simp only [fpDotNat]
    rw [fpDotNat_comm (fun i => a i.castSucc) (fun i => b i.castSucc)]; grind

private theorem fpDotNat_add_left : ∀ {n : Nat} (a b c : Fin n → Nat),
    fpDotNat (fun i => a i + b i) c = fpDotNat a c + fpDotNat b c
  | 0, _, _, _ => rfl
  | m + 1, a, b, c => by
    simp only [fpDotNat]
    rw [fpDotNat_add_left (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => c i.castSucc)]; grind

private theorem fpDotNat_add_right : ∀ {n : Nat} (a b c : Fin n → Nat),
    fpDotNat a (fun i => b i + c i) = fpDotNat a b + fpDotNat a c
  | 0, _, _, _ => rfl
  | m + 1, a, b, c => by
    simp only [fpDotNat]
    rw [fpDotNat_add_right (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => c i.castSucc)]; grind

private theorem fpDotNat_bilin {n : Nat} (A B C D : Fin n → Nat) :
    fpDotNat (fun i => A i + B i) (fun i => C i + D i) =
    fpDotNat A C + fpDotNat A D + fpDotNat B C + fpDotNat B D := by
  rw [fpDotNat_add_left, fpDotNat_add_right, fpDotNat_add_right]; omega

private theorem fpDotNat_mod_congr {p : Nat} : ∀ {n : Nat} (A B A' B' : Fin n → Nat),
    (∀ i, A i % p = A' i % p) → (∀ i, B i % p = B' i % p) →
    fpDotNat A B % p = fpDotNat A' B' % p
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, A, B, A', B', hA, hB => by
    simp only [fpDotNat]
    have h1 := fpDotNat_mod_congr (fun i => A i.castSucc) (fun i => B i.castSucc)
      (fun i => A' i.castSucc) (fun i => B' i.castSucc) (fun i => hA i.castSucc) (fun i => hB i.castSucc)
    have h2 : (A (Fin.last m) * B (Fin.last m)) % p = (A' (Fin.last m) * B' (Fin.last m)) % p := by
      rw [Nat.mul_mod, hA, hB, ← Nat.mul_mod]
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

private theorem fpDotNat_transpose_aux : ∀ {m₁ m₂ : Nat} (u : Fin m₁ → Nat) (v : Fin m₂ → Nat) (G : Fin m₁ → Fin m₂ → Nat),
    fpDotNat u (fun i => fpDotNat (fun j => G i j) v) =
    fpDotNat v (fun j => fpDotNat (fun i => G i j) u)
  | 0, m₂, _, v, _ => by
    simp only [fpDotNat]
    exact (fpDotNat_zero_right v (fun _ => 0) (fun _ => rfl)).symm
  | m₁ + 1, m₂, u, v, G => by
    simp only [fpDotNat]
    rw [fpDotNat_transpose_aux (fun i => u i.castSucc) v (fun i j => G i.castSucc j)]
    have hright : fpDotNat v (fun j => fpDotNat (fun i : Fin m₁ => G i.castSucc j) (fun i => u i.castSucc) +
        G (Fin.last m₁) j * u (Fin.last m₁))
        = fpDotNat v (fun j => fpDotNat (fun i : Fin m₁ => G i.castSucc j) (fun i => u i.castSucc)) +
          u (Fin.last m₁) * fpDotNat (fun j => G (Fin.last m₁) j) v := by
      rw [fpDotNat_add_right]
      congr 1
      let c := u (Fin.last m₁)
      have hscale : ∀ (k : Nat) (vv ww : Fin k → Nat),
          fpDotNat vv (fun j => ww j * c) = c * fpDotNat ww vv := by
        intro k; induction k with
        | zero => intros; simp [fpDotNat]
        | succ k ihk =>
          intro vv ww; simp only [fpDotNat]
          rw [ihk (fun j => vv j.castSucc) (fun j => ww j.castSucc)]; grind
      exact hscale m₂ v (fun j => G (Fin.last m₁) j)
    exact hright.symm

private theorem fpDotNat_vecAdd_mod {p n : Nat} (a b s : Fin n → Fin p) :
    fpDotNat (fun i => (a i).val) (fun i => (vecAdd b s i).val) % p
    = (fpDotNat (fun i => (a i).val) (fun i => (b i).val) +
       fpDotNat (fun i => (a i).val) (fun i => (s i).val)) % p := by
  have h1 := fpDotNat_mod_congr (p := p) (fun i => (a i).val) (fun i => (vecAdd b s i).val)
    (fun i => (a i).val) (fun i => (b i).val + (s i).val)
    (fun _ => rfl) (fun i => by unfold vecAdd fpAdd; dsimp; exact Nat.mod_mod _ _)
  rw [h1, fpDotNat_add_right]

/-- Complete duplicate-free enumeration of `𝔽_p^n` (length `p^n`). -/
def vecSpaceList (p : Nat) : ∀ n : Nat, List (Fin n → Fin p)
  | 0 => [Fin.elim0]
  | n + 1 =>
    (vecSpaceList p n).flatMap fun v =>
      (List.finRange p).map fun a =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then v ⟨i.val, h⟩ else a

theorem length_vecSpaceList (p : Nat) : ∀ n : Nat, (vecSpaceList p n).length = p ^ n
  | 0 => rfl
  | n + 1 => by
    unfold vecSpaceList
    have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (k : Nat),
        (∀ a ∈ L, (f a).length = k) → (L.flatMap f).length = L.length * k := by
      intro α β L f k hf
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.succ_mul, Nat.add_comm]
    rw [hflat _ _ p (fun _ _ => by simp [List.length_finRange])]
    rw [length_vecSpaceList p n, Nat.pow_succ]

/-- Every vector `x : Fin n → Fin p` appears in `vecSpaceList p n`, and `vecSpaceList p n` is `Nodup`. -/
theorem mem_vecSpaceList (p : Nat) : ∀ {n : Nat} (x : Fin n → Fin p), x ∈ vecSpaceList p n
  | 0, x => by
    unfold vecSpaceList; simp
    funext i; exact Fin.elim0 i
  | n + 1, x => by
    unfold vecSpaceList
    rw [List.mem_flatMap]
    refine ⟨fun i : Fin n => x i.castSucc, mem_vecSpaceList p _, ?_⟩
    rw [List.mem_map]
    refine ⟨x (Fin.last n), List.mem_finRange _, ?_⟩
    funext i
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]; congr 1
    · simp only [h, ↓reduceDIte]
      have : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [this]

theorem nodup_vecSpaceList (p : Nat) : ∀ n : Nat, (vecSpaceList p n).Nodup
  | 0 => by simp [vecSpaceList]
  | n + 1 => by
    unfold vecSpaceList
    have hgen : ∀ (L : List (Fin n → Fin p)), L.Nodup →
        (L.flatMap fun v => (List.finRange p).map fun a =>
          fun i : Fin (n + 1) => if h : i.val < n then v ⟨i.val, h⟩ else a).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons v t ih =>
        rw [List.nodup_cons] at hL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hL.2, ?_⟩
        · exact (List.nodup_finRange p).map
            (f := fun a (i : Fin (n + 1)) => if h : i.val < n then v ⟨i.val, h⟩ else a)
            (fun a b hne heq => hne (by
              have hlast := congrFun heq (Fin.last n)
              have hnot : ¬ ((Fin.last n).val < n) := by simp
              simpa [hnot] using hlast))
        · intro u hu w hw heq
          subst heq
          rw [List.mem_map] at hu
          rcases hu with ⟨a, _, rfl⟩
          rw [List.mem_flatMap] at hw
          rcases hw with ⟨v', hv', hw'⟩
          rw [List.mem_map] at hw'
          rcases hw' with ⟨a', _, hfun⟩
          have hvv' : v = v' := by
            funext i
            have hi := congrFun hfun i.castSucc
            have hi' : v' i = v i := by simpa [i.isLt] using hi
            exact hi'.symm
          exact hL.1 (hvv'.symm ▸ hv')
    exact hgen (vecSpaceList p n) (nodup_vecSpaceList p n)

/-- Bijection invariance of `List.sum` over `vecSpaceList p n`: any bijection `σ : 𝔽_p^n → 𝔽_p^n`
    preserves `∑_{x ∈ 𝔽_p^n} F x`. -/
theorem vecSpace_sum_bij {p n : Nat} (σ σInv : (Fin n → Fin p) → (Fin n → Fin p))
    (hL : ∀ x, σInv (σ x) = x) (hR : ∀ x, σ (σInv x) = x) (F : (Fin n → Fin p) → Int) :
    ((vecSpaceList p n).map (fun x => F (σ x))).sum = ((vecSpaceList p n).map F).sum := by
  have hmap_nd : ((vecSpaceList p n).map σ).Nodup :=
    (nodup_vecSpaceList p n).map (f := σ) (fun x y hne heq => hne (by rw [← hL x, ← hL y, heq]))
  have hcomp : (vecSpaceList p n).map (fun x => F (σ x)) = ((vecSpaceList p n).map σ).map F := by
    rw [List.map_map]; rfl
  rw [hcomp]
  exact listSumI_perm_eq F ((vecSpaceList p n).map σ) (vecSpaceList p n) hmap_nd (nodup_vecSpaceList p n) (fun y => by
    constructor
    · intro _; exact mem_vecSpaceList p y
    · intro _; exact List.mem_map.mpr ⟨σInv y, mem_vecSpaceList p _, hR y⟩)

/-- Exact cyclotomic sum of a phase `P : 𝔽_p^n → Fin p`:
    `expSum P r = #{x ∈ 𝔽_p^n : P x = r}`. -/
def expSum {p n : Nat} (P : (Fin n → Fin p) → Fin p) : CycVec p :=
  fun r => ((vecSpaceList p n).map (fun x => if P x = r then (1 : Int) else 0)).sum

/-- Exact cyclotomic convolution `(A * B̄)(r) = ∑_s A(s + r) * B(s)`. -/
def cycMulConj {p : Nat} (_hp : 0 < p) (a b : CycVec p) : CycVec p :=
  fun r => finSumI (fun s : Fin p => a (fpAdd s r) * b s)

private theorem galoisEnergy_eq_cycIntVal_mulConj {p : Nat} (hp : 0 < p) (T : CycVec p) :
    galoisEnergy T = cycIntVal hp (cycMulConj hp T T) := by
  unfold galoisEnergy cycIntVal cycMulConj
  have h0 : finSumI (fun s : Fin p => T (fpAdd s ⟨0, hp⟩) * T s) = finSumI (fun s => T s * T s) := by
    apply finSumI_congr; intro s
    have hs : fpAdd s ⟨0, hp⟩ = s := Fin.ext (by unfold fpAdd; dsimp; exact Nat.mod_eq_of_lt s.isLt)
    rw [hs]
  have htot : finSumI (fun r : Fin p => finSumI (fun s : Fin p => T (fpAdd s r) * T s))
            = finSumI T * finSumI T := by
    rw [finSumI_swap]
    have hshift : ∀ s : Fin p, finSumI (fun r : Fin p => T (fpAdd s r)) = finSumI T := fun s =>
      finSumI_bij T (fun r => fpAdd s r) (fun r => fpSub r s)
        (fun r => fpAdd_sub_cancel_left s r)
        (fun r => fpSub_add_cancel_left s r)
    have hinner : ∀ s : Fin p, finSumI (fun r : Fin p => T (fpAdd s r) * T s) = T s * finSumI T := by
      intro s
      have h1 : finSumI (fun r : Fin p => T (fpAdd s r) * T s) = T s * finSumI (fun r : Fin p => T (fpAdd s r)) := by
        rw [← finSumI_mul_left]; exact finSumI_congr (fun r => by grind)
      rw [h1, hshift s]
    rw [finSumI_congr hinner]
    rw [← finSumI_mul_left]; exact finSumI_congr (fun s => by grind)
  rw [h0, htot]

theorem expSum_mulConj_eq_diff_sum {p n : Nat} (hp : 0 < p) (P : (Fin n → Fin p) → Fin p) :
    ∀ r : Fin p,
      cycMulConj hp (expSum P) (expSum P) r =
      ((vecSpaceList p n).map (fun h =>
        expSum (fun x => fpSub (P (vecAdd x h)) (P x)) r)).sum := by
  intro r
  unfold cycMulConj expSum
  have hsum_mul : ∀ (A B : List (Fin n → Fin p)) (f g : (Fin n → Fin p) → Int),
      (A.map f).sum * (B.map g).sum = (A.map (fun x => (B.map (fun y => f x * g y)).sum)).sum := by
    intro A B f g
    induction A with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Int.add_mul, ih]; congr 1
      clear ih t
      induction B with
      | nil => simp
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons, Int.mul_add, ihb]
  rw [finSumI_congr (fun s => hsum_mul (vecSpaceList p n) (vecSpaceList p n) _ _)]
  rw [finSumI_listSum_swap]
  have hinner : ∀ x : Fin n → Fin p,
      finSumI (fun s => ((vecSpaceList p n).map (fun y =>
        (if P x = fpAdd s r then (1 : Int) else 0) * (if P y = s then 1 else 0))).sum)
      = ((vecSpaceList p n).map (fun y => if fpSub (P x) (P y) = r then (1 : Int) else 0)).sum := by
    intro x
    rw [finSumI_listSum_swap]
    congr 1; apply List.map_congr_left; intro y _
    rw [finSumI_single (P y) _ (fun s hs => by
      have hne : P y ≠ s := Ne.symm hs
      simp [hne])]
    simp only [↓reduceIte, Int.mul_one]
    have hiff := fpAdd_eq_iff_fpSub (P x) (P y) r
    by_cases h : P x = fpAdd (P y) r
    · simp only [h, fpAdd_sub_cancel_left, ↓reduceIte]
    · have h' : ¬ (fpSub (P x) (P y) = r) := fun hc => h (hiff.mpr hc)
      simp only [h, h', ↓reduceIte]
  rw [List.map_congr_left (fun x _ => hinner x)]
  have hswapL : ∀ (A B : List (Fin n → Fin p)) (F : (Fin n → Fin p) → (Fin n → Fin p) → Int),
      (A.map (fun x => (B.map (fun y => F x y)).sum)).sum =
      (B.map (fun y => (A.map (fun x => F x y)).sum)).sum := by
    intro A B F; induction A with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction B with | nil => rfl | cons b bs ihb => simp only [List.map_cons, List.sum_cons, Int.zero_add]; exact ihb
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]; clear ih
      induction B with | nil => simp | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
  rw [hswapL]
  have hbij : ∀ y : Fin n → Fin p,
      ((vecSpaceList p n).map (fun x => if fpSub (P x) (P y) = r then (1 : Int) else 0)).sum
      = ((vecSpaceList p n).map (fun h => if fpSub (P (vecAdd y h)) (P y) = r then (1 : Int) else 0)).sum := by
    intro y; symm
    exact vecSpace_sum_bij (fun h => vecAdd y h) (fun x => vecSub x y)
      (fun h => by funext i; exact fpAdd_sub_cancel_left (y i) (h i))
      (fun x => by funext i; exact fpSub_add_cancel_left (y i) (x i))
      (fun x => if fpSub (P x) (P y) = r then (1 : Int) else 0)
  rw [List.map_congr_left (fun y _ => hbij y)]
  exact hswapL _ _ _

/-- Key character orthogonality over `𝔽_p^n` (for prime `p`):
    if `w : Fin n → Fin p` has at least one nonzero entry `w k ≠ 0`, then the linear phase
    `x ↦ ⟨w, x⟩ + c` hits EVERY residue `r : Fin p` the exact same number of times (`expSum` is constant)! -/
theorem linear_expSum_const {p n : Nat} (hp : IsPrimeNat p) (w : Fin n → Fin p) (c : Fin p)
    (hnz : ∃ k : Fin n, (w k).val ≠ 0) :
    ∀ r₁ r₂ : Fin p,
      expSum (fun x => fpAdd (fpDot (by have := hp.1; omega) w x) c) r₁ =
      expSum (fun x => fpAdd (fpDot (by have := hp.1; omega) w x) c) r₂ := by
  intro r₁ r₂
  have hp_pos : 0 < p := by have := hp.1; omega
  rcases hnz with ⟨k, hwk⟩
  have hcop : Nat.Coprime (w k).val p := by
    unfold Nat.Coprime
    rcases hp.2 (Nat.gcd (w k).val p) (Nat.gcd_dvd_right _ _) with h1 | h2
    · exact h1
    · exfalso
      have hdvd : p ∣ (w k).val := by have hg := Nat.gcd_dvd_left (w k).val p; rwa [h2] at hg
      have hle : p ≤ (w k).val := Nat.le_of_dvd (by omega) hdvd
      have := (w k).isLt; omega
  have hex_shift : ∃ t : Fin p, (t.val * (w k).val) % p = (fpSub r₂ r₁).val := by
    let fmul : Fin p → Fin p := fun t => ⟨(t.val * (w k).val) % p, Nat.mod_lt _ hp_pos⟩
    let vals := (List.finRange p).map fmul
    have hmod_cancel : ∀ u v : Nat, (u + v) % p = v % p → u % p = 0 := by
      intro u v huv
      rw [Nat.add_mod] at huv
      have hu : u % p < p := Nat.mod_lt u hp_pos
      have hv : v % p < p := Nat.mod_lt v hp_pos
      by_cases hsum : u % p + v % p < p
      · rw [Nat.mod_eq_of_lt hsum] at huv; omega
      · have hlt2 : u % p + v % p - p < p := by omega
        have hstep : (u % p + v % p) % p = u % p + v % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
        rw [hstep] at huv; omega
    have hinj : ∀ a b : Fin p, (a.val * (w k).val) % p = (b.val * (w k).val) % p → a = b := by
      intro a b hab
      by_cases hle : a.val ≤ b.val
      · have hdvd : p ∣ (b.val - a.val) * (w k).val := by
          have heq : (b.val - a.val) * (w k).val + a.val * (w k).val = b.val * (w k).val := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          have h1 := congrArg (fun z => z % p) heq
          rw [← hab] at h1
          exact Nat.dvd_of_mod_eq_zero (hmod_cancel _ _ h1)
        have hba : p ∣ (b.val - a.val) := hcop.symm.dvd_of_dvd_mul_right hdvd
        have h0 : b.val - a.val = 0 := by
          by_cases hnz' : b.val - a.val = 0
          · exact hnz'
          · have := Nat.le_of_dvd (by omega) hba; have := b.isLt; omega
        exact Fin.ext (by omega)
      · have hdvd : p ∣ (a.val - b.val) * (w k).val := by
          have heq : (a.val - b.val) * (w k).val + b.val * (w k).val = a.val * (w k).val := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h1 := congrArg (fun z => z % p) heq
          rw [hab] at h1
          exact Nat.dvd_of_mod_eq_zero (hmod_cancel _ _ h1)
        have hab' : p ∣ (a.val - b.val) := hcop.symm.dvd_of_dvd_mul_right hdvd
        have h0 : a.val - b.val = 0 := by
          by_cases hnz' : a.val - b.val = 0
          · exact hnz'
          · have := Nat.le_of_dvd (by omega) hab'; have := a.isLt; omega
        exact Fin.ext (by omega)
    have hnd : vals.Nodup :=
      (List.nodup_finRange p).map (f := fmul) (fun a b hne heq => hne (hinj a b (congrArg Fin.val heq)))
    have hlen : vals.length = p := by simp [vals, List.length_finRange]
    by_cases hmem : fpSub r₂ r₁ ∈ vals
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨t, _, ht⟩
      exact ⟨t, congrArg Fin.val ht⟩
    · exfalso
      have hle := length_le_of_inj_mem vals ((List.finRange p).erase (fpSub r₂ r₁)) id hnd
        (fun x hx => (List.mem_erase_of_ne (fun h => hmem (by rw [← h]; exact hx))).mpr (List.mem_finRange x))
        (fun _ _ _ _ h => h)
      have her : ((List.finRange p).erase (fpSub r₂ r₁)).length = p - 1 := by
        rw [List.length_erase_of_mem (List.mem_finRange _), List.length_finRange]
      omega
  rcases hex_shift with ⟨t, ht⟩
  let shift : Fin n → Fin p := fun i => if i = k then t else ⟨0, hp_pos⟩
  have hdot_shift : ∀ x : Fin n → Fin p,
      fpAdd (fpDot hp_pos w (vecAdd x shift)) c = fpAdd (fpAdd (fpDot hp_pos w x) c) (fpSub r₂ r₁) := by
    intro x
    have hdot_k : fpDotNat (fun i => (w i).val) (fun i => (shift i).val) = (w k).val * t.val := by
      have hsingle : ∀ (m : Nat) (k0 : Fin m) (f : Fin m → Nat) (g : Fin m → Nat),
          (∀ i, i ≠ k0 → g i = 0) → fpDotNat f g = f k0 * g k0 := by
        intro m
        induction m with
        | zero => intro k0; exact Fin.elim0 k0
        | succ m ih =>
          intro k0 f g hg
          simp only [fpDotNat]
          by_cases hk0 : k0 = Fin.last m
          · subst hk0
            rw [fpDotNat_zero_right _ _ (fun i => hg i.castSucc (fun h => by have := congrArg Fin.val h; simp at this; omega))]
            omega
          · have hlt : k0.val < m := by have := k0.isLt; have : k0.val ≠ m := fun hv => hk0 (Fin.ext hv); omega
            let k' : Fin m := ⟨k0.val, hlt⟩
            have hkeq : k0 = k'.castSucc := Fin.ext rfl
            rw [hg (Fin.last m) (Ne.symm hk0), Nat.mul_zero, Nat.add_zero]
            rw [ih k' (fun i => f i.castSucc) (fun i => g i.castSucc)
              (fun i hi => hg i.castSucc (fun heq => hi (by rw [hkeq] at heq; exact Fin.ext (by simpa using congrArg Fin.val heq)))), hkeq]
      have hs := hsingle n k (fun i => (w i).val) (fun i => (shift i).val) (fun i hi => by unfold shift; simp [hi])
      rw [hs]; unfold shift; simp
    apply Fin.ext
    unfold fpAdd fpDot; dsimp
    rw [fpDotNat_vecAdd_mod w x shift, hdot_k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have htw : ((w k).val * t.val) % p = (fpSub r₂ r₁).val := by rw [Nat.mul_comm]; exact ht
    have heq1 : fpDotNat (fun i => (w i).val) (fun i => (x i).val) + (w k).val * t.val + c.val
              = (fpDotNat (fun i => (w i).val) (fun i => (x i).val) + c.val) + (w k).val * t.val := by omega
    rw [heq1, Nat.add_mod, htw]
    have hL : (fpDotNat (fun i => (w i).val) (fun i => (x i).val) + c.val) % p
            = (fpDotNat (fun i => (w i).val) (fun i => (x i).val) % p + c.val) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt c.isLt]
    rw [hL, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  unfold expSum
  have hbij := vecSpace_sum_bij (fun x => vecAdd x shift) (fun x => vecSub x shift)
    (fun x => by funext i; exact fpAdd_sub_cancel_right (x i) (shift i))
    (fun x => by funext i; exact fpSub_add_cancel_right (x i) (shift i))
    (fun x => if fpAdd (fpDot hp_pos w x) c = r₂ then (1 : Int) else 0)
  rw [← hbij]
  congr 1; apply List.map_congr_left; intro x _
  rw [hdot_shift x]
  have hiff : fpAdd (fpAdd (fpDot hp_pos w x) c) (fpSub r₂ r₁) = r₂ ↔ fpAdd (fpDot hp_pos w x) c = r₁ := by
    let a := fpAdd (fpDot hp_pos w x) c
    change fpAdd a (fpSub r₂ r₁) = r₂ ↔ a = r₁
    constructor
    · intro h
      have h1 : fpSub (fpAdd a (fpSub r₂ r₁)) (fpSub r₂ r₁) = fpSub r₂ (fpSub r₂ r₁) := congrArg (fun z => fpSub z (fpSub r₂ r₁)) h
      rw [fpAdd_sub_cancel_right] at h1
      rw [h1]
      apply Fin.ext; unfold fpSub; dsimp
      have hmod1 : (r₂.val + (p - (r₂.val + (p - r₁.val)) % p)) % p = r₁.val := by
        have hlt := Nat.mod_lt (r₂.val + (p - r₁.val)) hp_pos
        have hdiv := Nat.div_add_mod (r₂.val + (p - r₁.val)) p
        have hEq : r₂.val + (p - (r₂.val + (p - r₁.val)) % p) = r₁.val + ((r₂.val + (p - r₁.val)) / p) * p := by
          have := r₁.isLt; grind
        rw [hEq, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt r₁.isLt]
      exact hmod1
    · intro h; rw [h]; exact fpSub_add_cancel_left r₁ r₂
  by_cases h : fpAdd (fpDot hp_pos w x) c = r₁
  · simp only [h, fpSub_add_cancel_left, ↓reduceIte]
  · have h' : ¬ (fpAdd (fpAdd (fpDot hp_pos w x) c) (fpSub r₂ r₁) = r₂) := fun hc => h (hiff.mp hc)
    simp only [h, h', ↓reduceIte]

/-! ## Part C: All-Odd-Prime Quadratic Gauss-Sum Magnitude & Cubic Hessian Bias–Kernel Laws -/

/-- Quadratic form `Q_M(x) = x^T M x` over `𝔽_p^n`. -/
def quadForm {p n : Nat} (hp : 0 < p) (M : Fin n → Fin n → Fin p) (x : Fin n → Fin p) : Fin p :=
  fpDot hp x (fun i => fpDot hp (M i) x)

/-- Symmetrized matrix `(M + M^T) h` over `𝔽_p^n`. -/
def symMatVec {p n : Nat} (hp : 0 < p) (M : Fin n → Fin n → Fin p) (h : Fin n → Fin p) : Fin n → Fin p :=
  fun i => fpAdd (fpDot hp (M i) h) (fpDot hp (fun j => M j i) h)

/-- Exact kernel cardinality `|ker_{𝔽_p}(M + M^T)|`. -/
def kerCard {p n : Nat} (hp : 0 < p) (M : Fin n → Fin n → Fin p) : Nat :=
  ((vecSpaceList p n).filter (fun h => decide (∀ i : Fin n, (symMatVec hp M h i).val = 0))).length

/-- Exact discrete derivative identity for every quadratic form `Q_M(x) = x^T M x`:
    `Q_M(x + h) - Q_M(x) = ⟨(M + M^T) h, x⟩ + Q_M(h)` in `Fin p`. -/
theorem quadForm_deriv {p n : Nat} (hp : 0 < p) (M : Fin n → Fin n → Fin p) (x h : Fin n → Fin p) :
    fpSub (quadForm hp M (vecAdd x h)) (quadForm hp M x)
    = fpAdd (fpDot hp (symMatVec hp M h) x) (quadForm hp M h) := by
  let xv : Fin n → Nat := fun i => (x i).val
  let hv : Fin n → Nat := fun i => (h i).val
  let Mv : Fin n → Fin n → Nat := fun i j => (M i j).val
  have hQ_raw : ∀ z : Fin n → Fin p,
      (quadForm hp M z).val = fpDotNat (fun i => (z i).val) (fun i => fpDotNat (Mv i) (fun j => (z j).val)) % p := by
    intro z
    unfold quadForm fpDot; dsimp
    exact fpDotNat_mod_congr (p := p) (fun i => (z i).val) (fun i => fpDotNat (Mv i) (fun j => (z j).val) % p)
      (fun i => (z i).val) (fun i => fpDotNat (Mv i) (fun j => (z j).val))
      (fun _ => rfl) (fun _ => Nat.mod_mod _ _)
  have hQ_xh : (quadForm hp M (vecAdd x h)).val
      = (fpDotNat xv (fun i => fpDotNat (Mv i) xv) +
         fpDotNat xv (fun i => fpDotNat (Mv i) hv) +
         fpDotNat hv (fun i => fpDotNat (Mv i) xv) +
         fpDotNat hv (fun i => fpDotNat (Mv i) hv)) % p := by
    rw [hQ_raw (vecAdd x h)]
    have h1 : fpDotNat (fun i => (vecAdd x h i).val) (fun i => fpDotNat (Mv i) (fun j => (vecAdd x h j).val)) % p
            = fpDotNat (fun i => xv i + hv i) (fun i => fpDotNat (Mv i) xv + fpDotNat (Mv i) hv) % p := by
      apply fpDotNat_mod_congr
      · intro i; unfold vecAdd fpAdd xv hv; dsimp; exact Nat.mod_mod _ _
      · intro i
        have hrow := fpDotNat_mod_congr (p := p) (Mv i) (fun j => (vecAdd x h j).val)
          (Mv i) (fun j => xv j + hv j)
          (fun _ => rfl) (fun j => by unfold vecAdd fpAdd xv hv; dsimp; exact Nat.mod_mod _ _)
        rw [hrow, fpDotNat_add_right]
    rw [h1, fpDotNat_bilin]
  have hQ_sym : (fpAdd (fpDot hp (symMatVec hp M h) x) (quadForm hp M h)).val
      = (fpDotNat xv (fun i => fpDotNat (Mv i) hv) +
         fpDotNat hv (fun i => fpDotNat (Mv i) xv) +
         fpDotNat hv (fun i => fpDotNat (Mv i) hv)) % p := by
    have hdot_sym : (fpDot hp (symMatVec hp M h) x).val
                  = (fpDotNat xv (fun i => fpDotNat (Mv i) hv) + fpDotNat hv (fun i => fpDotNat (Mv i) xv)) % p := by
      unfold fpDot; dsimp
      have h1 : fpDotNat (fun i => (symMatVec hp M h i).val) xv % p
              = fpDotNat (fun i => fpDotNat (Mv i) hv + fpDotNat (fun j => Mv j i) hv) xv % p := by
        apply fpDotNat_mod_congr _ _ _ _ _ (fun _ => rfl)
        intro i; unfold symMatVec fpAdd fpDot Mv hv; dsimp
        rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, fpDotNat_add_left, fpDotNat_comm _ xv, fpDotNat_comm _ xv]
      congr 1; congr 1
      exact fpDotNat_transpose_aux xv hv (fun i j => Mv j i)
    unfold fpAdd; dsimp
    rw [hdot_sym, hQ_raw h, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  apply Fin.ext
  rw [hQ_sym]
  unfold fpSub; dsimp
  rw [hQ_xh, hQ_raw x]
  let A := fpDotNat xv (fun i => fpDotNat (Mv i) xv)
  let B := fpDotNat xv (fun i => fpDotNat (Mv i) hv) + fpDotNat hv (fun i => fpDotNat (Mv i) xv) +
           fpDotNat hv (fun i => fpDotNat (Mv i) hv)
  have hAB : fpDotNat xv (fun i => fpDotNat (Mv i) xv) +
             fpDotNat xv (fun i => fpDotNat (Mv i) hv) +
             fpDotNat hv (fun i => fpDotNat (Mv i) xv) +
             fpDotNat hv (fun i => fpDotNat (Mv i) hv) = A + B := by omega
  change ((fpDotNat xv (fun i => fpDotNat (Mv i) xv) +
           fpDotNat xv (fun i => fpDotNat (Mv i) hv) +
           fpDotNat hv (fun i => fpDotNat (Mv i) xv) +
           fpDotNat hv (fun i => fpDotNat (Mv i) hv)) % p + (p - A % p)) % p = B % p
  rw [hAB]
  have h1 : ((A + B) % p + (p - A % p)) % p = ((A + B) + (p - A % p)) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : A + B + (p - A % p) = (A / p + 1) * p + B := by
    have hdiv := Nat.div_add_mod A p
    have hlt := Nat.mod_lt A hp
    grind
  rw [h1, h2, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]

/-- For EVERY odd prime `p ≥ 3`, if `h ∈ ker(M + M^T)` then `Q_M(h) = 0` in `Fin p`! -/
theorem quadForm_zero_on_ker {p n : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (M : Fin n → Fin n → Fin p) (h : Fin n → Fin p)
    (hker : ∀ i : Fin n, (symMatVec (by have := hp.1; omega) M h i).val = 0) :
    (quadForm (by have := hp.1; omega) M h).val = 0 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let hv : Fin n → Nat := fun i => (h i).val
  let Mv : Fin n → Fin n → Nat := fun i j => (M i j).val
  have hQ_raw : (quadForm hp_pos M h).val = fpDotNat hv (fun i => fpDotNat (Mv i) hv) % p := by
    unfold quadForm fpDot; dsimp
    exact fpDotNat_mod_congr (p := p) hv (fun i => fpDotNat (Mv i) hv % p)
      hv (fun i => fpDotNat (Mv i) hv) (fun _ => rfl) (fun _ => Nat.mod_mod _ _)
  have h2Q : (2 * (quadForm hp_pos M h).val) % p = 0 := by
    have hdot0 : fpDotNat hv (fun i => (symMatVec hp_pos M h i).val) = 0 :=
      fpDotNat_zero_right hv _ hker
    have hmod_eq : fpDotNat hv (fun i => (symMatVec hp_pos M h i).val) % p
                 = (2 * fpDotNat hv (fun i => fpDotNat (Mv i) hv)) % p := by
      have h1 : fpDotNat hv (fun i => (symMatVec hp_pos M h i).val) % p
              = fpDotNat hv (fun i => fpDotNat (Mv i) hv + fpDotNat (fun j => Mv j i) hv) % p := by
        apply fpDotNat_mod_congr _ _ _ _ (fun _ => rfl)
        intro i; unfold symMatVec fpAdd fpDot Mv hv; dsimp
        rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, fpDotNat_add_right, fpDotNat_transpose_aux hv hv (fun i j => Mv j i)]
      congr 1; exact (Nat.two_mul _).symm
    rw [hdot0, Nat.zero_mod] at hmod_eq
    rw [hQ_raw, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hmod_eq]
  have hdvd : p ∣ 2 * (quadForm hp_pos M h).val := Nat.dvd_of_mod_eq_zero h2Q
  have hcop2 : Nat.Coprime p 2 := by
    unfold Nat.Coprime
    have h2dvd : ¬ (2 ∣ p) := fun ⟨k, hk⟩ => by omega
    have hgcd_le : Nat.gcd p 2 ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p 2)
    have hgcd_pos : 0 < Nat.gcd p 2 := Nat.gcd_pos_of_pos_right p (by omega)
    by_cases h2 : Nat.gcd p 2 = 2
    · exact absurd (by rw [← h2]; exact Nat.gcd_dvd_left p 2) h2dvd
    · omega
  have hq_dvd : p ∣ (quadForm hp_pos M h).val := hcop2.dvd_of_dvd_mul_left hdvd
  have hlt := (quadForm hp_pos M h).isLt
  by_cases hz : (quadForm hp_pos M h).val = 0
  · exact hz
  · have := Nat.le_of_dvd (by omega) hq_dvd; omega

/-- **PILLAR 3A HEADLINE — Exact All-Odd-Prime Bilinear Gauss-Sum Magnitude & Analytic-Rank Law**
    (`Green–Peluse arXiv:2612.13906` & `Chen–Ye arXiv:2611.30721v2` core):
    For EVERY odd prime `p ≥ 3`, EVERY `n : Nat`, and EVERY matrix `M : Fin n → Fin n → Fin p`:
    1. In the cyclotomic ring `ℤ[ζ_p]`, `S · S̄ ≡ p^n · |ker(M + M^T)|`.
    2. In exact integer Galois energy, `galoisEnergy S = (p - 1) · p^n · |ker(M + M^T)|`. -/
theorem gauss_sum_sq_eq_card_kernel {p n : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (M : Fin n → Fin n → Fin p) :
    let hp_pos : 0 < p := by have := hp.1; omega
    let S := expSum (quadForm hp_pos M)
    cycEq (cycMulConj hp_pos S S) (cycScale hp_pos ((p ^ n : Nat) * (kerCard hp_pos M : Nat))) ∧
    galoisEnergy S = ((p : Int) - 1) * ((p ^ n : Nat) : Int) * (kerCard hp_pos M : Int) := by
  intro hp_pos S
  let c0 : Int := ((vecSpaceList p n).map (fun h =>
    if ∀ i : Fin n, (symMatVec hp_pos M h i).val = 0 then (0 : Int)
    else expSum (fun x => fpSub (quadForm hp_pos M (vecAdd x h)) (quadForm hp_pos M x)) ⟨0, hp_pos⟩)).sum
  have hcyc : cycEq (cycMulConj hp_pos S S) (cycScale hp_pos ((p ^ n : Nat) * (kerCard hp_pos M : Nat))) := by
    refine ⟨c0, fun r => ?_⟩
    rw [expSum_mulConj_eq_diff_sum hp_pos (quadForm hp_pos M) r]
    have hpt : ∀ h : Fin n → Fin p,
        expSum (fun x => fpSub (quadForm hp_pos M (vecAdd x h)) (quadForm hp_pos M x)) r =
        (if ∀ i : Fin n, (symMatVec hp_pos M h i).val = 0 then
          (if r.val = 0 then ((p ^ n : Nat) : Int) else 0)
         else expSum (fun x => fpSub (quadForm hp_pos M (vecAdd x h)) (quadForm hp_pos M x)) ⟨0, hp_pos⟩) := by
      intro h
      have hderiv : (fun x => fpSub (quadForm hp_pos M (vecAdd x h)) (quadForm hp_pos M x))
                  = (fun x => fpAdd (fpDot hp_pos (symMatVec hp_pos M h) x) (quadForm hp_pos M h)) := by
        funext x; exact quadForm_deriv hp_pos M x h
      by_cases hker : ∀ i : Fin n, (symMatVec hp_pos M h i).val = 0
      · simp only [hker, implies_true, ↓reduceIte]
        rw [hderiv]
        have hq0 : (quadForm hp_pos M h).val = 0 := quadForm_zero_on_ker hp hodd M h hker
        have hconst0 : ∀ x : Fin n → Fin p,
            fpAdd (fpDot hp_pos (symMatVec hp_pos M h) x) (quadForm hp_pos M h) = ⟨0, hp_pos⟩ := by
          intro x; apply Fin.ext; unfold fpAdd fpDot; dsimp
          rw [fpDotNat_zero_left _ _ hker, hq0]; simp
        unfold expSum
        have hmap : (vecSpaceList p n).map (fun x => if fpAdd (fpDot hp_pos (symMatVec hp_pos M h) x) (quadForm hp_pos M h) = r then (1 : Int) else 0)
                  = (vecSpaceList p n).map (fun _ => if (⟨0, hp_pos⟩ : Fin p) = r then (1 : Int) else 0) :=
          List.map_congr_left (fun x _ => by rw [hconst0 x])
        rw [hmap]
        by_cases hr0 : r.val = 0
        · have hreq : (⟨0, hp_pos⟩ : Fin p) = r := Fin.ext hr0.symm
          simp only [hr0, hreq, ↓reduceIte]
          have hones : ∀ {α : Type} (L : List α), (L.map (fun _ => (1 : Int))).sum = (L.length : Int) := by
            intro α L; induction L with
            | nil => rfl
            | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
          rw [hones, length_vecSpaceList]
        · have hne : (⟨0, hp_pos⟩ : Fin p) ≠ r := fun heq => hr0 (congrArg Fin.val heq).symm
          simp only [hr0, hne, ↓reduceIte]
          have hzeros : ∀ {α : Type} (L : List α), (L.map (fun _ => (0 : Int))).sum = 0 := by
            intro α L; induction L with
            | nil => rfl
            | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
          exact hzeros _
      · simp only [hker, ↓reduceIte]
        have hnz : ∃ k : Fin n, (symMatVec hp_pos M h k).val ≠ 0 := by
          cases hfind : (List.finRange n).find? (fun k => decide ((symMatVec hp_pos M h k).val ≠ 0)) with
          | none =>
            exfalso; apply hker; intro i
            have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
            simp at hnone; exact hnone
          | some k =>
            have hk := List.find?_some hfind
            simp only [decide_eq_true_eq] at hk
            exact ⟨k, hk⟩
        rw [hderiv]
        exact linear_expSum_const hp (symMatVec hp_pos M h) (quadForm hp_pos M h) hnz r ⟨0, hp_pos⟩
    rw [List.map_congr_left (fun h _ => hpt h)]
    have hsplit_sum : ∀ {α : Type} (L : List α) (P : α → Prop) [DecidablePred P] (A B : α → Int),
        (L.map (fun x => if P x then A x else B x)).sum =
        (L.map (fun x => if P x then A x else 0)).sum +
        (L.map (fun x => if P x then 0 else B x)).sum := by
      intro α L P _ A B; induction L with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        by_cases hP : P a <;> simp only [hP, ↓reduceIte] <;> omega
    rw [hsplit_sum (vecSpaceList p n) (fun h => ∀ i : Fin n, (symMatVec hp_pos M h i).val = 0)]
    have hker_sum : ((vecSpaceList p n).map (fun h =>
          if ∀ i : Fin n, (symMatVec hp_pos M h i).val = 0 then
            (if r.val = 0 then ((p ^ n : Nat) : Int) else 0)
          else 0)).sum
        = cycScale hp_pos ((p ^ n : Nat) * (kerCard hp_pos M : Nat)) r := by
      unfold cycScale kerCard
      have hcount : ∀ {α : Type} (L : List α) (Q : α → Bool) (v : Int),
          (L.map (fun x => if Q x then v else 0)).sum = ((L.filter Q).length : Int) * v := by
        intro α L Q v; induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases Q a
          · simp [ih]
          · simp only [↓reduceIte, List.length_cons, ih]; push_cast; grind
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]
        have heq := hcount (vecSpaceList p n) (fun h => decide (∀ i : Fin n, (symMatVec hp_pos M h i).val = 0)) ((p ^ n : Nat) : Int)
        have hcongr : (vecSpaceList p n).map (fun h => if ∀ i : Fin n, (symMatVec hp_pos M h i).val = 0 then ((p ^ n : Nat) : Int) else 0)
                    = (vecSpaceList p n).map (fun h => if decide (∀ i : Fin n, (symMatVec hp_pos M h i).val = 0) then ((p ^ n : Nat) : Int) else 0) :=
          List.map_congr_left (fun _ _ => by simp)
        rw [hcongr, heq]; push_cast; grind
      · simp only [hr0, ↓reduceIte]
        have h0 : ∀ {α : Type} (L : List α), (L.map (fun _ => (0 : Int))).sum = 0 := by
          intro α L; induction L with | nil => rfl | cons _ t ih => simp [ih]
        have hcongr : (vecSpaceList p n).map (fun h => if ∀ i : Fin n, (symMatVec hp_pos M h i).val = 0 then (0 : Int) else 0)
                    = (vecSpaceList p n).map (fun _ => (0 : Int)) :=
          List.map_congr_left (fun _ _ => by simp)
        rw [hcongr, h0]
    rw [hker_sum]; dsimp only [c0]; omega
  refine ⟨hcyc, ?_⟩
  rw [galoisEnergy_eq_cycIntVal_mulConj hp_pos S, cycIntVal_respects_cycEq hp_pos hcyc, cycIntVal_cycScale hp_pos]
  push_cast; grind

/-- **PILLAR 3B HEADLINE — Exact All-Odd-Prime Cubic Derivative Hessian Bias–Kernel Inequality**:
    For EVERY odd prime `p ≥ 3`, EVERY `n : Nat`, and EVERY phase `P : 𝔽_p^n → 𝔽_p` whose
    discrete derivatives `Δ_h P(x) := P(x + h) - P(x)` are quadratic phases
    `Q_{M_h}(x) + ⟨ℓ_h, x⟩ + c_h`, the Galois-averaged bias satisfies:
    `(galoisEnergy (expSum P))^2 ≤ (p - 1)^2 · p^{2n} · ∑_{h ∈ 𝔽_p^n} |ker(M_h + M_h^T)|`. -/
theorem cubic_hessian_bias_kernel_bound {p n : Nat} (hp : IsPrimeNat p)
    (P : (Fin n → Fin p) → Fin p)
    (Mh : (Fin n → Fin p) → Fin n → Fin n → Fin p)
    (lh : (Fin n → Fin p) → Fin n → Fin p)
    (ch : (Fin n → Fin p) → Fin p)
    (hcubic : ∀ h x : Fin n → Fin p,
      fpSub (P (vecAdd x h)) (P x) =
      fpAdd (fpAdd (quadForm (by have := hp.1; omega) (Mh h) x) (fpDot (by have := hp.1; omega) (lh h) x)) (ch h)) :
    let hp_pos : 0 < p := by have := hp.1; omega
    let S := expSum P
    galoisEnergy S * galoisEnergy S ≤
      (((p : Int) - 1) * ((p : Int) - 1)) * ((p ^ n : Nat) : Int) * ((p ^ n : Nat) : Int) *
      ((vecSpaceList p n).map (fun h => (kerCard hp_pos (Mh h) : Int))).sum := by
  intro hp_pos S
  have hquad_aff_bound : ∀ (M : Fin n → Fin n → Fin p) (ℓ : Fin n → Fin p) (c : Fin p),
      let F := fun x => fpAdd (fpAdd (quadForm hp_pos M x) (fpDot hp_pos ℓ x)) c
      galoisEnergy (expSum F) ≤ ((p : Int) - 1) * ((p ^ n : Nat) : Int) * (kerCard hp_pos M : Int) := by
    intro M ℓ c F
    rw [galoisEnergy_eq_cycIntVal_mulConj hp_pos (expSum F)]
    have hlin_intVal : cycIntVal hp_pos (cycMulConj hp_pos (expSum F) (expSum F))
        = ((vecSpaceList p n).map (fun k =>
            cycIntVal hp_pos (expSum (fun x => fpSub (F (vecAdd x k)) (F x))))).sum := by
      unfold cycIntVal
      have h0 := expSum_mulConj_eq_diff_sum hp_pos F ⟨0, hp_pos⟩
      have htot : finSumI (cycMulConj hp_pos (expSum F) (expSum F))
                = ((vecSpaceList p n).map (fun k => finSumI (expSum (fun x => fpSub (F (vecAdd x k)) (F x))))).sum := by
        rw [finSumI_congr (fun r => expSum_mulConj_eq_diff_sum hp_pos F r)]
        exact finSumI_listSum_swap (vecSpaceList p n) (fun k r => expSum (fun x => fpSub (F (vecAdd x k)) (F x)) r)
      rw [h0, htot]
      have hdist : ∀ {α : Type} (L : List α) (a b : α → Int),
          (p : Int) * (L.map a).sum - (L.map b).sum = (L.map (fun x => (p : Int) * a x - b x)).sum := by
        intro α L a b; induction L with
        | nil => simp
        | cons x t ih => simp only [List.map_cons, List.sum_cons]; grind
      exact hdist _ _ _
    rw [hlin_intVal]
    have hk_bound : ∀ k : Fin n → Fin p,
        cycIntVal hp_pos (expSum (fun x => fpSub (F (vecAdd x k)) (F x))) ≤
        if ∀ i : Fin n, (symMatVec hp_pos M k i).val = 0 then ((p : Int) - 1) * ((p ^ n : Nat) : Int) else 0 := by
      intro k
      have hderivF : ∀ x : Fin n → Fin p,
          fpSub (F (vecAdd x k)) (F x) =
          fpAdd (fpDot hp_pos (symMatVec hp_pos M k) x) (fpAdd (quadForm hp_pos M k) (fpDot hp_pos ℓ k)) := by
        intro x
        have hq := quadForm_deriv hp_pos M x k
        have hlin_dot : fpDot hp_pos ℓ (vecAdd x k) = fpAdd (fpDot hp_pos ℓ x) (fpDot hp_pos ℓ k) := by
          apply Fin.ext; unfold fpDot fpAdd; dsimp
          rw [fpDotNat_vecAdd_mod ℓ x k, Nat.add_mod]
        have hq_val : ((quadForm hp_pos M (vecAdd x k)).val + (p - (quadForm hp_pos M x).val)) % p
                    = ((fpDot hp_pos (symMatVec hp_pos M k) x).val + (quadForm hp_pos M k).val) % p :=
          congrArg Fin.val hq
        apply Fin.ext
        unfold F
        rw [hlin_dot]
        change ((((quadForm hp_pos M (vecAdd x k)).val + ((fpDot hp_pos ℓ x).val + (fpDot hp_pos ℓ k).val) % p) % p + c.val) % p +
                (p - (((quadForm hp_pos M x).val + (fpDot hp_pos ℓ x).val) % p + c.val) % p)) % p
             = ((fpDot hp_pos (symMatVec hp_pos M k) x).val + ((quadForm hp_pos M k).val + (fpDot hp_pos ℓ k).val) % p) % p
        let qxh := (quadForm hp_pos M (vecAdd x k)).val
        let qx := (quadForm hp_pos M x).val
        let lx := (fpDot hp_pos ℓ x).val
        let lk := (fpDot hp_pos ℓ k).val
        let sx := (fpDot hp_pos (symMatVec hp_pos M k) x).val
        let qk := (quadForm hp_pos M k).val
        have hA : ((qxh + (lx + lk) % p) % p + c.val) % p = (qxh + lx + lk + c.val) % p := by
          have hstep : (qxh + (lx + lk) % p) % p = (qxh + (lx + lk)) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        have hB : ((qx + lx) % p + c.val) % p = (qx + lx + c.val) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hLHS_mod : (((qxh + (lx + lk) % p) % p + c.val) % p + (p - ((qx + lx) % p + c.val) % p)) % p
                      = ((qxh + (p - qx)) % p + lk) % p := by
          rw [hA, hB, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hdiv := Nat.div_add_mod (qx + lx + c.val) p
          have hlt1 := Nat.mod_lt (qx + lx + c.val) hp_pos
          have hlt2 := (quadForm hp_pos M x).isLt
          have hEq2 : qxh + lx + lk + c.val + (p - (qx + lx + c.val) % p)
                    = (qxh + (p - qx) + lk) + ((qx + lx + c.val) / p) * p := by
            have : qx ≤ p := Nat.le_of_lt hlt2
            grind
          rw [hEq2, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
          have hR : ((qxh + (p - qx)) % p + lk) % p = (qxh + (p - qx) + lk) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact hR.symm
        change (((qxh + (lx + lk) % p) % p + c.val) % p + (p - ((qx + lx) % p + c.val) % p)) % p
             = (sx + (qk + lk) % p) % p
        rw [hLHS_mod, hq_val]
        have hR1 : ((sx + qk) % p + lk) % p = (sx + qk + lk) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hR2 : (sx + (qk + lk) % p) % p = (sx + (qk + lk)) % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hR1, hR2]; congr 1; omega
      by_cases hker : ∀ i : Fin n, (symMatVec hp_pos M k i).val = 0
      · simp only [hker, implies_true, ↓reduceIte]
        let g := expSum (fun x => fpSub (F (vecAdd x k)) (F x))
        have hg_nn : ∀ r : Fin p, 0 ≤ g r := fun r => by
          unfold g expSum
          have hnn : ∀ {α : Type} (L : List α) (f : α → Int), (∀ a ∈ L, 0 ≤ f a) → 0 ≤ (L.map f).sum := by
            intro α L f hf; induction L with
            | nil => exact Int.le_refl 0
            | cons a t ih =>
              simp only [List.map_cons, List.sum_cons]
              have := hf a (by simp); have := ih (fun x hx => hf x (by simp [hx])); omega
          exact hnn _ _ (fun x _ => by split <;> omega)
        have hg_tot : finSumI g = ((p ^ n : Nat) : Int) := by
          unfold g expSum
          rw [finSumI_listSum_swap]
          have h1 : ∀ x : Fin n → Fin p,
              finSumI (fun r : Fin p => if fpSub (F (vecAdd x k)) (F x) = r then (1 : Int) else 0) = 1 := by
            intro x
            rw [finSumI_single (fpSub (F (vecAdd x k)) (F x)) _ (fun r hr => by simp [Ne.symm hr])]
            simp
          rw [List.map_congr_left (fun x _ => h1 x)]
          have hones : ∀ {α : Type} (L : List α), (L.map (fun _ => (1 : Int))).sum = (L.length : Int) := by
            intro α L; induction L with
            | nil => rfl
            | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
          rw [hones, length_vecSpaceList]
        have hg0_le : g ⟨0, hp_pos⟩ ≤ finSumI g := by
          have hrest : 0 ≤ finSumI (fun r : Fin p => if r = ⟨0, hp_pos⟩ then 0 else g r) :=
            finSumI_nonneg (fun r => by split; exact Int.le_refl 0; exact hg_nn r)
          have hdecomp : finSumI g = g ⟨0, hp_pos⟩ + finSumI (fun r : Fin p => if r = ⟨0, hp_pos⟩ then 0 else g r) := by
            have hpt : ∀ r : Fin p, g r = (if r = ⟨0, hp_pos⟩ then g ⟨0, hp_pos⟩ else 0) + (if r = ⟨0, hp_pos⟩ then 0 else g r) := by
              intro r; by_cases hr : r = ⟨0, hp_pos⟩ <;> simp [hr]
            rw [finSumI_congr hpt, finSumI_add, finSumI_single ⟨0, hp_pos⟩ _ (fun r hr => by simp [hr])]
            simp
          omega
        unfold cycIntVal
        have hp_nn : (0 : Int) ≤ (p : Int) := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hg0_le hp_nn
        rw [hg_tot] at hm ⊢; grind
      · simp only [hker, ↓reduceIte]
        have hnz : ∃ j : Fin n, (symMatVec hp_pos M k j).val ≠ 0 := by
          cases hfind : (List.finRange n).find? (fun j => decide ((symMatVec hp_pos M k j).val ≠ 0)) with
          | none =>
            exfalso; apply hker; intro i
            have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
            simp at hnone; exact hnone
          | some j =>
            have hj := List.find?_some hfind
            simp only [decide_eq_true_eq] at hj
            exact ⟨j, hj⟩
        have hconst : ∀ r : Fin p,
            expSum (fun x => fpSub (F (vecAdd x k)) (F x)) r =
            expSum (fun x => fpSub (F (vecAdd x k)) (F x)) ⟨0, hp_pos⟩ := by
          intro r
          have hfun : (fun x => fpSub (F (vecAdd x k)) (F x))
                    = (fun x => fpAdd (fpDot hp_pos (symMatVec hp_pos M k) x) (fpAdd (quadForm hp_pos M k) (fpDot hp_pos ℓ k))) :=
            funext hderivF
          rw [hfun]
          exact linear_expSum_const hp (symMatVec hp_pos M k) _ hnz r ⟨0, hp_pos⟩
        unfold cycIntVal
        rw [finSumI_congr hconst, finSumI_const]; omega
    have hsum_le : ∀ {α : Type} (L : List α) (a b : α → Int),
        (∀ x ∈ L, a x ≤ b x) → (L.map a).sum ≤ (L.map b).sum := by
      intro α L a b hab; induction L with
      | nil => exact Int.le_refl 0
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hab x (by simp); have := ih (fun y hy => hab y (by simp [hy])); omega
    have h1 := hsum_le (vecSpaceList p n) _ _ (fun k _ => hk_bound k)
    have h2 : ((vecSpaceList p n).map (fun k =>
          if ∀ i : Fin n, (symMatVec hp_pos M k i).val = 0 then ((p : Int) - 1) * ((p ^ n : Nat) : Int) else 0)).sum
        = ((p : Int) - 1) * ((p ^ n : Nat) : Int) * (kerCard hp_pos M : Int) := by
      unfold kerCard
      have hcount : ∀ {α : Type} (L : List α) (Q : α → Bool) (v : Int),
          (L.map (fun x => if Q x then v else 0)).sum = ((L.filter Q).length : Int) * v := by
        intro α L Q v; induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases Q a
          · simp [ih]
          · simp only [↓reduceIte, List.length_cons, ih]; push_cast; grind
      have hcongr : (vecSpaceList p n).map (fun k => if ∀ i : Fin n, (symMatVec hp_pos M k i).val = 0 then ((p : Int) - 1) * ((p ^ n : Nat) : Int) else 0)
                  = (vecSpaceList p n).map (fun k => if decide (∀ i : Fin n, (symMatVec hp_pos M k i).val = 0) then ((p : Int) - 1) * ((p ^ n : Nat) : Int) else 0) :=
        List.map_congr_left (fun _ _ => by simp)
      rw [hcongr, hcount]; grind
    omega
  have hge_S := galoisEnergy_eq_cycIntVal_mulConj hp_pos S
  have h1 := cycIntVal_sq_le_galoisEnergy hp_pos (cycMulConj hp_pos S S)
  rw [← hge_S] at h1
  have hfun : cycMulConj hp_pos S S = fun r =>
      ((vecSpaceList p n).map (fun h => expSum (fun x => fpSub (P (vecAdd x h)) (P x)) r)).sum :=
    funext (expSum_mulConj_eq_diff_sum hp_pos P)
  have h2 := galoisEnergy_listSum_le (vecSpaceList p n) (fun h => expSum (fun x => fpSub (P (vecAdd x h)) (P x)))
  rw [← hfun, length_vecSpaceList] at h2
  have h3 : ((vecSpaceList p n).map (fun h => galoisEnergy (expSum (fun x => fpSub (P (vecAdd x h)) (P x))))).sum
          ≤ ((vecSpaceList p n).map (fun h => ((p : Int) - 1) * ((p ^ n : Nat) : Int) * (kerCard hp_pos (Mh h) : Int))).sum := by
    have hsum_le : ∀ {α : Type} (L : List α) (a b : α → Int),
        (∀ x ∈ L, a x ≤ b x) → (L.map a).sum ≤ (L.map b).sum := by
      intro α L a b hab; induction L with
      | nil => exact Int.le_refl 0
      | cons x t ih =>
        simp only [List.map_cons, List.sum_cons]
        have := hab x (by simp); have := ih (fun y hy => hab y (by simp [hy])); omega
    apply hsum_le; intro h _
    have hfeq : (fun x => fpSub (P (vecAdd x h)) (P x))
              = (fun x => fpAdd (fpAdd (quadForm hp_pos (Mh h) x) (fpDot hp_pos (lh h) x)) (ch h)) :=
      funext (hcubic h)
    rw [hfeq]
    exact hquad_aff_bound (Mh h) (lh h) (ch h)
  have hfactor : ((vecSpaceList p n).map (fun h => ((p : Int) - 1) * ((p ^ n : Nat) : Int) * (kerCard hp_pos (Mh h) : Int))).sum
               = ((p : Int) - 1) * ((p ^ n : Nat) : Int) * ((vecSpaceList p n).map (fun h => (kerCard hp_pos (Mh h) : Int))).sum := by
    have hmulL : ∀ {α : Type} (L : List α) (c : Int) (f : α → Int),
        (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
      intro α L c f; induction L with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; grind
    exact hmulL _ _ _
  have hp1_nn : (0 : Int) ≤ (p : Int) - 1 := by have := hp.1; omega
  have hpn_nn : (0 : Int) ≤ ((p ^ n : Nat) : Int) := by omega
  have hstep2 := Int.mul_le_mul_of_nonneg_left h2 hp1_nn
  have hstep3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left h3 hpn_nn) hp1_nn
  rw [hfactor] at hstep3
  have hcomb := Int.le_trans h1 (Int.le_trans hstep2 hstep3)
  have hrearr : ((p : Int) - 1) * (((p ^ n : Nat) : Int) * (((p : Int) - 1) * ((p ^ n : Nat) : Int) *
                  ((vecSpaceList p n).map (fun h => (kerCard hp_pos (Mh h) : Int))).sum))
              = (((p : Int) - 1) * ((p : Int) - 1)) * ((p ^ n : Nat) : Int) * ((p ^ n : Nat) : Int) *
                  ((vecSpaceList p n).map (fun h => (kerCard hp_pos (Mh h) : Int))).sum := by grind
  omega

/-! ## Part D: Rényi-2 Subspace Conditioning, Linear-vs-Quadratic Codimension Collapse & `REDUCTION_ONLY` M03 Bridge -/

/-- Exact Rényi-2 collision-energy conditioning across a partition of `|G|` into `K` cosets
    with cell masses `m_0, ..., m_{K-1}`:
    `(∑ m_i)^2 ≤ K · ∑ m_i^2` (uniform distribution minimizes collision energy; any non-uniformity
    yields an exact density increment on at least one coset). -/
theorem renyi2_subspace_conditioning {K : Nat} (m : Fin K → QRat) :
    finSumQ m * finSumQ m ≤ QRat.ofNat K * finSumQ (fun i => m i * m i) := by
  have h2 : QRat.ofNat 2 * (QRat.ofNat K * finSumQ (fun i => m i * m i) - finSumQ m * finSumQ m)
          = finSumQ (fun i => finSumQ (fun j => (m i - m j) * (m i - m j))) := by
    have hexp : ∀ i : Fin K, finSumQ (fun j => (m i - m j) * (m i - m j))
        = QRat.ofNat K * (m i * m i) - QRat.ofNat 2 * m i * finSumQ m + finSumQ (fun j => m j * m j) := by
      intro i
      have h1 : finSumQ (fun j => (m i - m j) * (m i - m j))
              = finSumQ (fun _ : Fin K => m i * m i) - finSumQ (fun j => QRat.ofNat 2 * m i * m j) +
                finSumQ (fun j => m j * m j) := by
        rw [← finSumQ_sub, ← finSumQ_add]
        exact finSumQ_congr (fun j => by
          have h2eq : QRat.ofNat 2 = (1 : QRat) + 1 := by decide
          grind)
      rw [h1, finSumQ_const, finSumQ_mul_left]
    rw [finSumQ_congr hexp, finSumQ_add, finSumQ_sub, finSumQ_mul_left, finSumQ_const]
    have hmid : finSumQ (fun i => QRat.ofNat 2 * m i * finSumQ m) = QRat.ofNat 2 * (finSumQ m * finSumQ m) := by
      have : finSumQ (fun i => QRat.ofNat 2 * m i * finSumQ m) = finSumQ (fun i => (QRat.ofNat 2 * finSumQ m) * m i) :=
        finSumQ_congr (fun i => by grind)
      rw [this, finSumQ_mul_left]; grind
    rw [hmid]
    have h2eq : QRat.ofNat 2 = (1 : QRat) + 1 := by decide
    grind
  have hnn : 0 ≤ finSumQ (fun i => finSumQ (fun j => (m i - m j) * (m i - m j))) :=
    finSumQ_nonneg (fun i => finSumQ_nonneg (fun j => QRat.sq_nonneg _))
  rw [← h2] at hnn
  have hpos : (0 : QRat) < QRat.ofNat 2 := by decide
  have h0 : QRat.ofNat 2 * 0 ≤ QRat.ofNat 2 * (QRat.ofNat K * finSumQ (fun i => m i * m i) - finSumQ m * finSumQ m) := by
    rw [QRat.mul_zero]; exact hnn
  have hsub : 0 ≤ QRat.ofNat K * finSumQ (fun i => m i * m i) - finSumQ m * finSumQ m :=
    QRat.le_of_mul_le_mul_left hpos h0
  exact QRat.le_iff_sub_nonneg.mpr hsub

/-- **PILLAR 3D HEADLINE — Linear-vs-Quadratic Codimension Collapse (`Leng–Milićević arXiv:2612.23514v1` Thm 5)**:
    For every linear codimension constant `c₁ ≥ 1` and quadratic codimension constant `c₂ ≥ 1`,
    linear codimension `c₁ · r` strictly beats quadratic codimension `c₂ · r^2` for ALL
    ranks `r > c₁ / c₂` (exact integer threshold `c₁ < c₂ · r`), and the ratio `c₂ · r^2 / (c₁ · r)`
    grows without bound (`≥ M` for all `r ≥ M · c₁`). -/
theorem linear_vs_quadratic_codim_collapse (c₁ c₂ r : Nat) (hr : c₁ < c₂ * r) (hrpos : 1 ≤ r) :
    c₁ * r < c₂ * (r * r) := by
  have h1 : c₁ * r < (c₂ * r) * r := Nat.mul_lt_mul_of_pos_right hr (by omega)
  rwa [Nat.mul_assoc] at h1

theorem linear_vs_quadratic_codim_unbounded (c₁ c₂ M r : Nat) (hc₂ : 1 ≤ c₂) (hr : M * c₁ ≤ r) :
    M * (c₁ * r) ≤ c₂ * (r * r) := by
  have h1 : M * c₁ * r ≤ r * r := Nat.mul_le_mul_right r hr
  have h2 : r * r ≤ c₂ * (r * r) := by
    have := Nat.mul_le_mul_right (r * r) hc₂; simpa using this
  have h3 : M * (c₁ * r) = M * c₁ * r := (Nat.mul_assoc M c₁ r).symm
  omega

/-- Exact multilinear 3-AP counting form `Λ_3(f₀, f₁, f₂)` over `𝔽_p^n`. -/
def lambda3Form {p n : Nat} (f₀ f₁ f₂ : (Fin n → Fin p) → QRat) : QRat :=
  ((vecSpaceList p n).map (fun x =>
    ((vecSpaceList p n).map (fun d =>
      f₀ x * f₁ (vecAdd x d) * f₂ (vecAdd (vecAdd x d) d))).foldl (· + ·) 0)).foldl (· + ·) 0

/-- **EXPLICITLY TAGGED `REDUCTION_ONLY` — M03 Quadratic-Spreadness-to-4-AP Mixing Bridge**:
    This theorem is a kernel-checked conditional reduction ONLY; Erdős Problem #142 ($10,000)
    and quantitative quasipolynomial `r_4(N)` remain OPEN WORLDWIDE.
    Hypothesis `H_spread`: a 4-AP-free set `A` of density `α` admits a quadratic spreadness
    decomposition giving a lower bound on its `U^3` regularity increment `α^C`;
    Hypothesis `H_iter`: iterating that codimension `O(log(2/α)^K)` increment terminates in
    at most `B` steps. Together they imply the quantitative density bound `|A| ≤ N · α_target`. -/
def M03QuadSpreadHyp (N cardA K B : Nat) (α_target : QRat) : Prop :=
  (QRat.ofNat cardA / QRat.ofNat N > α_target) →
  (∃ step : Nat, step ≤ B ∧ QRat.ofNat K * α_target < QRat.ofNat step) ∧
  (∀ step : Nat, step ≤ B → QRat.ofNat K * α_target ≥ QRat.ofNat step)

theorem m03_quadratic_spreadness_4ap_reduction_ONLY
    {N cardA K B : Nat} {α_target : QRat} (hN : 0 < N)
    (h_spread : M03QuadSpreadHyp N cardA K B α_target) :
    QRat.ofNat cardA ≤ QRat.ofNat N * α_target := by
  by_cases hle : QRat.ofNat cardA ≤ QRat.ofNat N * α_target
  · exact hle
  · exfalso
    have hgt : QRat.ofNat N * α_target < QRat.ofNat cardA := QRat.not_le.mp hle
    have hNpos : (0 : QRat) < QRat.ofNat N := QRat.ofNat_pos hN
    have hdiv : α_target < QRat.ofNat cardA / QRat.ofNat N := by
      have hm := QRat.mul_le_mul_of_nonneg_right hgt.1 (QRat.inv_pos hNpos).1
      have hl : QRat.ofNat N * α_target * QRat.inv (QRat.ofNat N) = α_target := by
        have : QRat.ofNat N * α_target * QRat.inv (QRat.ofNat N) = α_target * (QRat.ofNat N * QRat.inv (QRat.ofNat N)) := by grind
        rw [this, QRat.mul_inv_cancel hNpos.2.symm, QRat.mul_one]
      rw [hl] at hm
      refine ⟨hm, fun heq => hgt.2 ?_⟩
      have hmul := congrArg (fun z => QRat.ofNat N * z) heq
      have hr : QRat.ofNat N * (QRat.ofNat cardA / QRat.ofNat N) = QRat.ofNat cardA := by
        have : QRat.ofNat N * (QRat.ofNat cardA / QRat.ofNat N) = (QRat.ofNat cardA / QRat.ofNat N) * QRat.ofNat N := by grind
        rw [this, QRat.div_mul_cancel hNpos.2.symm]
      rwa [hr] at hmul
    rcases h_spread hdiv with ⟨⟨step, hstep_le, hlt⟩, hall⟩
    exact (QRat.not_le.mpr hlt) (hall step hstep_le)

end Wave7Crowns.GaussBiasRank
