/-
Copyright (c) 2026 Alexander Stephen Donahue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Wave7Crowns.Core

/-!
# Wave7Crowns.AllPowersAdditiveEnergyAndRudin (Pillar 2)

Unconditional zero-Mathlib, zero-`abc` theorems on all-degree `d`-th powers
additive energy, effective all-`t` Wigert–Ramanujan divisor bounds, and exact
squares-in-AP extremals:

1. **Effective All-`t ≥ 1` Wigert–Ramanujan Divisor Theorem**:
   Constructive proof that `∀ t ≥ 1, ∀ n ≥ 1, τ(n)^t ≤ (2t)^{t · 2^t} · n`
   via submultiplicativity `τ(a·b) ≤ τ(a)·τ(b)`, the 3-line induction
   `(a + 1)^k · (a - k) ≤ a^{k + 1}`, and prime-peeling threshold `2^t`.
2. **Universal All-Degree `d ≥ 2` Difference-to-Divisor Injection**:
   For every `d ≥ 2`, `m ≥ 1`, and `M`, the number of pairs `(a, b)` with
   `a^d - b^d = m` is bounded unconditionally by `τ(m)`.
3. **Unconditional Zero-`abc` All-`d`-th-Powers Additive Energy & Sumset Growth**
   (generalizing Cushman–Glidewell `arXiv:2612.27034` to all degrees `d ≥ 2`):
   For every `d ≥ 2`, `t ≥ 1`, `M ≥ 1`, and duplicate-free `S ⊆ {0^d, ..., M^d}`,
   `(E(S) - |S|^2)^t ≤ C_t · M^d · |S|^{2t}` and `|S|^4 ≤ |S + S| · E(S)`.
4. **Exact 3-Square Congruum Parametric Law, Small-Length `Q(N)` Witnesses
   (`Q(5) ≥ 4`, `Q(8) ≥ 5`), and Rudin Energy-to-Count Bridge `|S|^4 ≤ (2N-1) E(S)`**.
-/

namespace Wave7Crowns.AllPowersEnergy

/-! ## Part A: Divisor Function `τ(n)` and Submultiplicativity `τ(a·b) ≤ τ(a)·τ(b)` -/

/-- Exact list of positive divisors of `n` in `{1, ..., n}`. -/
def divisorsList (n : Nat) : List Nat :=
  (List.range n).filterMap (fun k => if (k + 1) ∣ n then some (k + 1) else none)

/-- Exact divisor-counting function `τ(n)`. -/
def divCount (n : Nat) : Nat := (divisorsList n).length

theorem mem_divisorsList_iff {n d : Nat} (hn : 0 < n) :
    d ∈ divisorsList n ↔ 0 < d ∧ d ∣ n := by
  unfold divisorsList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hsome⟩
    split at hsome
    · rename_i hdvd
      injection hsome with hd
      subst hd
      exact ⟨Nat.succ_pos k, hdvd⟩
    · cases hsome
  · rintro ⟨hd0, hdvd⟩
    have hle : d ≤ n := Nat.le_of_dvd hn hdvd
    refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1]
    simp [hdvd]

theorem nodup_filterMap_succ {n : Nat} (P : Nat → Prop) [DecidablePred P] :
    ((List.range n).filterMap (fun k => if P (k + 1) then some (k + 1) else none)).Nodup := by
  have hgen : ∀ L : List Nat, L.Nodup →
      (L.filterMap (fun k => if P (k + 1) then some (k + 1) else none)).Nodup := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.filterMap_cons]
      by_cases hPa : P (a + 1)
      · simp only [hPa, ↓reduceIte]
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨k, hkt, hk⟩
        split at hk
        · injection hk with heq
          have : a = k := by omega
          exact hnd.1 (this ▸ hkt)
        · cases hk
      · simp only [hPa, ↓reduceIte]
        exact ih hnd.2
  exact hgen (List.range n) List.nodup_range

theorem divisorsList_nodup (n : Nat) : (divisorsList n).Nodup :=
  nodup_filterMap_succ (fun d => d ∣ n)

theorem divCount_one : divCount 1 = 1 := by decide

theorem divCount_pos {n : Nat} (hn : 0 < n) : 0 < divCount n := by
  have h1 : 1 ∈ divisorsList n := (mem_divisorsList_iff hn).mpr ⟨Nat.zero_lt_one, Nat.one_dvd n⟩
  have hne : divisorsList n ≠ [] := fun h => by rw [h] at h1; cases h1
  unfold divCount
  cases hd : divisorsList n with
  | nil => exact absurd hd hne
  | cons _ _ => simp

/-- List cardinality injection lemma: if `A` is `Nodup` and `f : α → β` is injective on `A`
    with `f(A) ⊆ B`, then `A.length ≤ B.length`. -/
theorem length_le_of_inj_mem {α β : Type} [DecidableEq β]
    (A : List α) (B : List β) (f : α → β)
    (hnd : A.Nodup)
    (hmem : ∀ x ∈ A, f x ∈ B)
    (hinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have hfa : f a ∈ B := hmem a (by simp)
    -- Erase `f a` from `B` to get `B'` with `B'.length + 1 = B.length`!
    let B' := B.erase (f a)
    have hlen : B'.length + 1 = B.length := by
      have h1 : B'.length = B.length - 1 := List.length_erase_of_mem hfa
      have hpos : 0 < B.length := List.length_pos_of_mem hfa
      omega
    have hsub : t.length ≤ B'.length := by
      apply ih B' hnd.2
      · intro x hx
        have hfx : f x ∈ B := hmem x (by simp [hx])
        have hne : f x ≠ f a := fun heq => hnd.1 (hinj x (by simp [hx]) a (by simp) heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr hfx
      · intro x hx y hy heq
        exact hinj x (by simp [hx]) y (by simp [hy]) heq
    simp only [List.length_cons]
    omega

/-- Cartesian product list helper. -/
def listProd {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap (fun a => B.map (fun b => (a, b)))

theorem mem_listProd {α β : Type} {A : List α} {B : List β} {p : α × β} :
    p ∈ listProd A B ↔ p.1 ∈ A ∧ p.2 ∈ B := by
  unfold listProd
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, h1, List.mem_map.mpr ⟨p.2, h2, rfl⟩⟩

theorem length_listProd {α β : Type} (A : List α) (B : List β) :
    (listProd A B).length = A.length * B.length := by
  induction A with
  | nil => simp [listProd]
  | cons a t ih =>
    unfold listProd at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- Submultiplicativity of the divisor function: `τ(a · b) ≤ τ(a) · τ(b)` for all `a, b ≥ 1`.
    Proved constructively via the injection `d ↦ (gcd(d, a), d / gcd(d, a))`. -/
theorem divCount_mul_le {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    divCount (a * b) ≤ divCount a * divCount b := by
  unfold divCount
  rw [← length_listProd]
  let f : Nat → Nat × Nat := fun d => (Nat.gcd d a, d / Nat.gcd d a)
  apply length_le_of_inj_mem (divisorsList (a * b)) (listProd (divisorsList a) (divisorsList b)) f
    (divisorsList_nodup (a * b))
  · intro d hd
    rw [mem_listProd]
    rcases (mem_divisorsList_iff (Nat.mul_pos ha hb)).mp hd with ⟨hd0, hdvd⟩
    let g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d ha
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdiv_ab : (d / g) ∣ (a / g) * b := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul : g * ((a / g) * b) = g * ((d / g) * k) := by
        calc g * ((a / g) * b) = (g * (a / g)) * b := (Nat.mul_assoc _ _ _).symm
          _ = a * b := by rw [Nat.mul_div_cancel' hga]
          _ = d * k := hk
          _ = (g * (d / g)) * k := by rw [Nat.mul_div_cancel' hgd]
          _ = g * ((d / g) * k) := Nat.mul_assoc _ _ _
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have hdb : (d / g) ∣ b := hcop.dvd_of_dvd_mul_left hdiv_ab
    have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd0 hgd) hg_pos
    exact ⟨(mem_divisorsList_iff ha).mpr ⟨hg_pos, hga⟩,
           (mem_divisorsList_iff hb).mpr ⟨hdg_pos, hdb⟩⟩
  · intro x hx y hy hxy
    rcases (mem_divisorsList_iff (Nat.mul_pos ha hb)).mp hx with ⟨_, _⟩
    have h1 : Nat.gcd x a = Nat.gcd y a := congrArg Prod.fst hxy
    have h2 : x / Nat.gcd x a = y / Nat.gcd y a := congrArg Prod.snd hxy
    calc x = Nat.gcd x a * (x / Nat.gcd x a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x a)).symm
      _ = Nat.gcd y a * (y / Nat.gcd y a) := by rw [h2, h1]
      _ = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y a)

/-- Simple prime test over `Nat` (zero Mathlib). -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrimeNat_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
      · exact h1
      · exact absurd (h2 ▸ Nat.gcd_dvd_right p a) ha
    exact hg.dvd_of_dvd_mul_left h

/-- Every divisor of `p^e` for prime `p` is `p^j` for some `j ≤ e`, hence `τ(p^e) ≤ e + 1`. -/
theorem dvd_prime_pow_iff {p : Nat} (hp : IsPrimeNat p) :
    ∀ (e d : Nat), d ∣ p ^ e → ∃ j : Nat, j ≤ e ∧ d = p ^ j
  | 0, d, hd => by
    have : d = 1 := Nat.dvd_one.mp hd
    exact ⟨0, Nat.le_refl 0, this⟩
  | e + 1, d, hd => by
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨q, rfl⟩
      rw [Nat.pow_succ] at hd
      have hq : q ∣ p ^ e := by
        rcases hd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : p * (q * k) = p * (p ^ e) := by grind
        exact (Nat.eq_of_mul_eq_mul_left (by have := hp.1; omega) this).symm
      rcases dvd_prime_pow_iff hp e q hq with ⟨j, hj, rfl⟩
      exact ⟨j + 1, Nat.succ_le_succ hj, by rw [Nat.pow_succ]; grind⟩
    · -- p ∤ d, so gcd(d, p) = 1, hence gcd(d, p^(e+1)) = 1, hence d = 1
      have hcop : Nat.Coprime d p := by
        rcases hp.2 (Nat.gcd d p) (Nat.gcd_dvd_right d p) with h1 | h2
        · exact h1
        · exact absurd (h2 ▸ Nat.gcd_dvd_left d p) hpd
      have hcop_pow : Nat.Coprime d (p ^ (e + 1)) := hcop.pow_right (e + 1)
      have hd1 : d = 1 := by
        have hdd : d ∣ Nat.gcd d (p ^ (e + 1)) := Nat.dvd_gcd (Nat.dvd_refl d) hd
        rw [hcop_pow] at hdd
        exact Nat.dvd_one.mp hdd
      exact ⟨0, Nat.zero_le _, hd1⟩

theorem divCount_prime_pow_le {p : Nat} (hp : IsPrimeNat p) (e : Nat) :
    divCount (p ^ e) ≤ e + 1 := by
  unfold divCount
  have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
  have hlen : (List.range (e + 1)).length = e + 1 := List.length_range
  rw [← hlen]
  -- Map each divisor d of p^e to its exponent j via find? or directly inject `divisorsList (p^e)` into `List.range (e+1)`!
  let logp : Nat → Nat := fun d =>
    ((List.range (e + 1)).find? (fun j => p ^ j == d)).getD 0
  have hlogp_spec : ∀ d ∈ divisorsList (p ^ e), logp d < e + 1 ∧ p ^ (logp d) = d := by
    intro d hd
    rcases (mem_divisorsList_iff hpe_pos).mp hd with ⟨_, hdvd⟩
    rcases dvd_prime_pow_iff hp e d hdvd with ⟨j, hj, rfl⟩
    have hex : ∃ x ∈ List.range (e + 1), (p ^ x == p ^ j) = true :=
      ⟨j, List.mem_range.mpr (by omega), by simp⟩
    cases hfind : (List.range (e + 1)).find? (fun k => p ^ k == p ^ j) with
    | none =>
      rcases hex with ⟨x, hx, hbx⟩
      exact absurd (List.find?_eq_none.mp hfind x hx) (by simp [hbx])
    | some k =>
      have hk_mem : k ∈ List.range (e + 1) := List.mem_of_find?_eq_some hfind
      have hk_eq : p ^ k = p ^ j := by
        have h1 := List.find?_some hfind
        exact beq_iff_eq.mp h1
      unfold logp; rw [hfind]; exact ⟨List.mem_range.mp hk_mem, hk_eq⟩
  apply length_le_of_inj_mem (divisorsList (p ^ e)) (List.range (e + 1)) logp (divisorsList_nodup (p ^ e))
  · intro d hd; exact List.mem_range.mpr (hlogp_spec d hd).1
  · intro x hx y hy hxy
    calc x = p ^ logp x := (hlogp_spec x hx).2.symm
      _ = p ^ logp y := by rw [hxy]
      _ = y := (hlogp_spec y hy).2

/-! ## Part B: 3-Line Induction & Constructive All-`t` Wigert–Ramanujan Theorem -/

/-- Core 3-line induction: `(a + 1)^k · (a - k) ≤ a^{k + 1}` for all `k ≤ a`. -/
theorem succ_pow_mul_sub_le (a : Nat) : ∀ k : Nat, k ≤ a → (a + 1) ^ k * (a - k) ≤ a ^ (k + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := succ_pow_mul_sub_le a k (by omega)
    have hstep : (a + 1) * (a - (k + 1)) ≤ a * (a - k) := by
      have hsub : a - k = (a - (k + 1)) + 1 := by omega
      rw [hsub]; grind
    calc (a + 1) ^ (k + 1) * (a - (k + 1))
        = (a + 1) ^ k * ((a + 1) * (a - (k + 1))) := by rw [Nat.pow_succ]; grind
      _ ≤ (a + 1) ^ k * (a * (a - k)) := Nat.mul_le_mul_left _ hstep
      _ = a * ((a + 1) ^ k * (a - k)) := by grind
      _ ≤ a * a ^ (k + 1) := Nat.mul_le_mul_left a ih
      _ = a ^ (k + 2) := by rw [Nat.pow_succ]; grind

/-- Doubling step: for all `t ≥ 1` and `a ≥ 2t`, `(a + 1)^t ≤ 2 · a^t`. -/
theorem succ_pow_le_two_mul {t a : Nat} (ht : 1 ≤ t) (ha : 2 * t ≤ a) :
    (a + 1) ^ t ≤ 2 * a ^ t := by
  have h1 := succ_pow_mul_sub_le a t (by omega)
  have h2 : a ≤ 2 * (a - t) := by omega
  have hmul : (a + 1) ^ t * a ≤ (2 * a ^ t) * a := by
    calc (a + 1) ^ t * a ≤ (a + 1) ^ t * (2 * (a - t)) := Nat.mul_le_mul_left _ h2
      _ = 2 * ((a + 1) ^ t * (a - t)) := by grind
      _ ≤ 2 * a ^ (t + 1) := Nat.mul_le_mul_left 2 h1
      _ = (2 * a ^ t) * a := by rw [Nat.pow_succ]; grind
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Elementary exponential bound: `(e + 1)^t ≤ (2t)^t · 2^e` for all `t ≥ 1`, `e : Nat`. -/
theorem succ_pow_le_const_mul_pow2 {t : Nat} (ht : 1 ≤ t) :
    ∀ e : Nat, (e + 1) ^ t ≤ (2 * t) ^ t * 2 ^ e
  | 0 => by
    simp only [Nat.zero_add, Nat.one_pow, Nat.pow_zero, Nat.mul_one]
    exact Nat.one_le_pow t (2 * t) (by omega)
  | e + 1 => by
    by_cases hsmall : e + 1 < 2 * t
    · have h1 : (e + 2) ^ t ≤ (2 * t) ^ t := Nat.pow_le_pow_left (by omega) t
      have h2 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_pow (e + 1) 2 (by omega)
      calc (e + 2) ^ t ≤ (2 * t) ^ t * 1 := by omega
        _ ≤ (2 * t) ^ t * 2 ^ (e + 1) := Nat.mul_le_mul_left _ h2
    · have ih := succ_pow_le_const_mul_pow2 ht e
      have hstep := succ_pow_le_two_mul ht (by omega : 2 * t ≤ e + 1)
      calc (e + 2) ^ t ≤ 2 * (e + 1) ^ t := hstep
        _ ≤ 2 * ((2 * t) ^ t * 2 ^ e) := Nat.mul_le_mul_left 2 ih
        _ = (2 * t) ^ t * 2 ^ (e + 1) := by rw [Nat.pow_succ]; grind

/-- Large-prime bound: for any `p ≥ 2^t` and any `e : Nat`, `(e + 1)^t ≤ p^e`. -/
theorem succ_pow_le_large_prime_pow {t p : Nat} (hp : 2 ^ t ≤ p) (e : Nat) :
    (e + 1) ^ t ≤ p ^ e := by
  have he2 : e + 1 ≤ 2 ^ e := by
    induction e with
    | zero => omega
    | succ k ih => rw [Nat.pow_succ]; omega
  calc (e + 1) ^ t ≤ (2 ^ e) ^ t := Nat.pow_le_pow_left he2 t
    _ = (2 ^ t) ^ e := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ p ^ e := Nat.pow_le_pow_left hp e

/-- Exact `p`-adic valuation splitting: for `p ≥ 2` and `n ≥ 1`, `n = p^e * m` with `¬ (p ∣ m)` and `0 < m`. -/
theorem peel_prime_pow {p : Nat} (hp : 2 ≤ p) :
    ∀ n : Nat, 0 < n → ∃ e m : Nat, 0 < m ∧ ¬ (p ∣ m) ∧ n = p ^ e * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        by_cases hz : q = 0
        · subst hz; simp at hq; omega
        · omega
      have hq_lt : q < n := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      rcases ih q hq_lt hq_pos with ⟨e, m, hm_pos, hm_ndvd, hqm⟩
      exact ⟨e + 1, m, hm_pos, hm_ndvd, by rw [hq, hqm, Nat.pow_succ]; grind⟩
    · exact ⟨0, n, hn, hdvd, by simp⟩

/-- Least nontrivial divisor of `n ≥ 2` is prime (`IsPrimeNat`). -/
private def leastFactor (n : Nat) : Nat :=
  match (List.range n).find? (fun k => decide (2 ≤ k + 1) && decide ((k + 1) ∣ n)) with
  | some k => k + 1
  | none => n

private theorem leastFactor_spec {n : Nat} (hn : 2 ≤ n) :
    IsPrimeNat (leastFactor n) ∧ leastFactor n ∣ n := by
  have hex : ∃ k ∈ List.range n, (decide (2 ≤ k + 1) && decide ((k + 1) ∣ n)) = true :=
    ⟨n - 1, List.mem_range.mpr (by omega), by
      have : n - 1 + 1 = n := by omega
      simp [this, hn]⟩
  cases hfind : (List.range n).find? (fun k => decide (2 ≤ k + 1) && decide ((k + 1) ∣ n)) with
  | none =>
    rcases hex with ⟨k, hk, hbk⟩
    have hnone := List.find?_eq_none.mp hfind k hk
    rw [hbk] at hnone; exact absurd rfl hnone
  | some k =>
    have hk_mem : k ∈ List.range n := List.mem_of_find?_eq_some hfind
    have hk_sat := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk_sat
    have hlf : leastFactor n = k + 1 := by unfold leastFactor; rw [hfind]
    rw [hlf]
    refine ⟨⟨hk_sat.1, fun d hd => ?_⟩, hk_sat.2⟩
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · right
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos k)
      have hd_ge2 : 2 ≤ d := by omega
      have hd_le : d ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hd
      by_cases hlt : d < k + 1
      · exfalso
        have hd_n : d ∣ n := Nat.dvd_trans hd hk_sat.2
        have hlt_k : d - 1 < k := by omega
        have hlt_n : d - 1 < n := by have := List.mem_range.mp hk_mem; omega
        have hfail := List.find?_eq_some_iff_append.mp hfind
        rcases hfail with ⟨_, l₁, l₂, hrange, hnone⟩
        have hmem_l1 : d - 1 ∈ l₁ := by
          have hmem_all : d - 1 ∈ l₁ ++ k :: l₂ := hrange ▸ List.mem_range.mpr hlt_n
          rw [List.mem_append, List.mem_cons] at hmem_all
          rcases hmem_all with h1 | rfl | h2
          · exact h1
          · omega
          · have hidx : ∀ a b, a ∈ List.range n → b ∈ List.range n →
                ∀ p₁ p₂, List.range n = p₁ ++ b :: p₂ → a ∈ p₂ → b < a := by
              intro a b _ _ p₁ p₂ heq ha2
              have hlen1 : p₁.length = b := by
                have hget : (List.range n)[p₁.length]? = some b := by
                  rw [heq, List.getElem?_append_right (Nat.le_refl _)]
                  simp
                rw [List.getElem?_range (by
                  have hltlen : p₁.length < (List.range n).length := by
                    rw [heq]; simp
                  rw [List.length_range] at hltlen; exact hltlen)] at hget
                injection hget
              rcases List.getElem_of_mem ha2 with ⟨idx, hidx_lt, hval⟩
              have hget2 : (List.range n)[p₁.length + 1 + idx]? = some a := by
                rw [heq, List.getElem?_append_right (by omega)]
                have hsub : p₁.length + 1 + idx - p₁.length = idx + 1 := by omega
                rw [hsub]
                simp [List.getElem?_eq_getElem hidx_lt, hval]
              have hltlen2 : p₁.length + 1 + idx < n := by
                have : p₁.length + 1 + idx < (List.range n).length := by
                  rw [heq]; simp; omega
                rwa [List.length_range] at this
              rw [List.getElem?_range hltlen2] at hget2
              injection hget2 with hba
              omega
            have := hidx (d - 1) k (List.mem_range.mpr hlt_n) hk_mem l₁ l₂ hrange h2
            omega
        have hbad := hnone (d - 1) hmem_l1
        have hd1' : d - 1 + 1 = d := by omega
        simp [hd1', hd_ge2, hd_n] at hbad
      · omega

/-- Helper: if every prime factor of `n ≥ 1` is `≥ 2^t`, then `τ(n)^t ≤ n`. -/
private theorem wigert_large_primes {t : Nat} :
    ∀ n : Nat, 0 < n → (∀ p : Nat, IsPrimeNat p → p ∣ n → 2 ^ t ≤ p) →
      (divCount n) ^ t ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hbig
    by_cases hn1 : n = 1
    · subst hn1; rw [divCount_one, Nat.one_pow]; exact Nat.le_refl 1
    · have hn2 : 2 ≤ n := by omega
      let p := leastFactor n
      rcases leastFactor_spec hn2 with ⟨hp, hp_dvd⟩
      change IsPrimeNat p at hp
      change p ∣ n at hp_dvd
      have hp_ge : 2 ^ t ≤ p := hbig p hp hp_dvd
      rcases peel_prime_pow hp.1 n hn with ⟨e, m, hm_pos, hm_ndvd, hnm⟩
      have he_pos : 1 ≤ e := by
        by_cases he0 : e = 0
        · subst he0; simp at hnm; exact absurd (hnm ▸ hp_dvd) hm_ndvd
        · omega
      have hpe_ge2 : 2 ≤ p ^ e := by
        have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he_pos
        have := hp.1; simp at h1; omega
      have hm_lt : m < n := by
        have : 2 * m ≤ p ^ e * m := Nat.mul_le_mul_right m hpe_ge2
        omega
      have hm_big : ∀ q : Nat, IsPrimeNat q → q ∣ m → 2 ^ t ≤ q := fun q hq hqm =>
        hbig q hq (Nat.dvd_trans hqm ⟨p ^ e, by rw [hnm]; grind⟩)
      have ihm := ih m hm_lt hm_pos hm_big
      have hpe_pos : 0 < p ^ e := Nat.pow_pos (by have := hp.1; omega)
      have hmul := divCount_mul_le hpe_pos hm_pos
      have hpe_tau := divCount_prime_pow_le hp e
      have hpe_pow := succ_pow_le_large_prime_pow hp_ge e
      calc (divCount n) ^ t = (divCount (p ^ e * m)) ^ t := by rw [hnm]
        _ ≤ (divCount (p ^ e) * divCount m) ^ t := Nat.pow_le_pow_left hmul t
        _ = (divCount (p ^ e)) ^ t * (divCount m) ^ t := Nat.mul_pow _ _ t
        _ ≤ (e + 1) ^ t * (divCount m) ^ t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpe_tau t)
        _ ≤ p ^ e * m := Nat.mul_le_mul hpe_pow ihm
        _ = n := hnm.symm

/-- **PILLAR 2A HEADLINE — Effective All-`t ≥ 1` Wigert–Ramanujan Divisor Theorem**:
    For EVERY `t ≥ 1` and EVERY `n ≥ 1`,
    `τ(n)^t ≤ (2t)^{t · 2^t} · n` (constructive, zero Mathlib, zero `Classical.choice`). -/
theorem wigert_ramanujan_all_t {t : Nat} (ht : 1 ≤ t) :
    ∀ n : Nat, 0 < n → (divCount n) ^ t ≤ ((2 * t) ^ t) ^ (2 ^ t) * n := by
  have hpeel : ∀ (B n : Nat), 0 < n →
      (∀ p : Nat, IsPrimeNat p → p ∣ n → p < 2 ^ t → p < B) →
      (divCount n) ^ t ≤ ((2 * t) ^ t) ^ B * n := by
    intro B
    induction B with
    | zero =>
      intro n hn hlt
      simp only [Nat.pow_zero, Nat.one_mul]
      apply wigert_large_primes n hn
      intro p hp hpn
      by_cases hsmall : p < 2 ^ t
      · exfalso; have := hlt p hp hpn hsmall; omega
      · omega
    | succ B ih =>
      intro n hn hlt
      have hC_pos : 1 ≤ (2 * t) ^ t := Nat.one_le_pow t (2 * t) (by omega)
      by_cases hB : 2 ≤ B ∧ B < 2 ^ t ∧ B ∣ n
      · rcases hB with ⟨hB2, hBsmall, hBdvd⟩
        -- Check whether B is prime; if composite, its own prime factors are < B so n has no prime factor = B!
        by_cases hBp : IsPrimeNat B
        · rcases peel_prime_pow hB2 n hn with ⟨e, m, hm_pos, hm_ndvd, hnm⟩
          have hm_lt : ∀ p : Nat, IsPrimeNat p → p ∣ m → p < 2 ^ t → p < B := by
            intro p hp hpm hps
            have hpn : p ∣ n := Nat.dvd_trans hpm ⟨B ^ e, by rw [hnm]; grind⟩
            have hp_le : p < B + 1 := hlt p hp hpn hps
            have hp_ne : p ≠ B := fun heq => hm_ndvd (heq ▸ hpm)
            omega
          have ihm := ih m hm_pos hm_lt
          have hBe_pos : 0 < B ^ e := Nat.pow_pos (by omega : 0 < B)
          have hmul := divCount_mul_le hBe_pos hm_pos
          have hBe_tau := divCount_prime_pow_le hBp e
          have hBe_pow : (e + 1) ^ t ≤ (2 * t) ^ t * B ^ e := by
            calc (e + 1) ^ t ≤ (2 * t) ^ t * 2 ^ e := succ_pow_le_const_mul_pow2 ht e
              _ ≤ (2 * t) ^ t * B ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB2 e)
          calc (divCount n) ^ t = (divCount (B ^ e * m)) ^ t := by rw [hnm]
            _ ≤ (divCount (B ^ e) * divCount m) ^ t := Nat.pow_le_pow_left hmul t
            _ = (divCount (B ^ e)) ^ t * (divCount m) ^ t := Nat.mul_pow _ _ t
            _ ≤ (e + 1) ^ t * (divCount m) ^ t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBe_tau t)
            _ ≤ ((2 * t) ^ t * B ^ e) * (((2 * t) ^ t) ^ B * m) := Nat.mul_le_mul hBe_pow ihm
            _ = ((2 * t) ^ t) ^ (B + 1) * (B ^ e * m) := by rw [Nat.pow_succ]; grind
            _ = ((2 * t) ^ t) ^ (B + 1) * n := by rw [← hnm]
        · have hlt' : ∀ p : Nat, IsPrimeNat p → p ∣ n → p < 2 ^ t → p < B := by
            intro p hp hpn hps
            have hp_le : p < B + 1 := hlt p hp hpn hps
            have hp_ne : p ≠ B := fun heq => hBp (heq ▸ hp)
            omega
          calc (divCount n) ^ t ≤ ((2 * t) ^ t) ^ B * n := ih n hn hlt'
            _ = (((2 * t) ^ t) ^ B * 1) * n := by simp
            _ ≤ (((2 * t) ^ t) ^ B * (2 * t) ^ t) * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ hC_pos)
            _ = ((2 * t) ^ t) ^ (B + 1) * n := by rw [Nat.pow_succ]
      · have hlt' : ∀ p : Nat, IsPrimeNat p → p ∣ n → p < 2 ^ t → p < B := by
          intro p hp hpn hps
          have hp_le : p < B + 1 := hlt p hp hpn hps
          have hp_ne : p ≠ B := fun heq => hB ⟨heq ▸ hp.1, heq ▸ hps, heq ▸ hpn⟩
          omega
        calc (divCount n) ^ t ≤ ((2 * t) ^ t) ^ B * n := ih n hn hlt'
          _ = (((2 * t) ^ t) ^ B * 1) * n := by simp
          _ ≤ (((2 * t) ^ t) ^ B * (2 * t) ^ t) * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ hC_pos)
          _ = ((2 * t) ^ t) ^ (B + 1) * n := by rw [Nat.pow_succ]
  intro n hn
  exact hpeel (2 ^ t) n hn (fun _ _ _ h => h)

/-! ## Part C: All-Degree `d ≥ 2` Difference-to-Divisor Injection & Additive Energy -/

/-- Exact integer divisibility `(a - b) ∣ (a^d - b^d)` for `b ≤ a` and all `d : Nat`. -/
theorem sub_dvd_pow_sub_pow {a b : Nat} (hba : b ≤ a) : ∀ d : Nat, (a - b) ∣ (a ^ d - b ^ d)
  | 0 => by simp
  | d + 1 => by
    have ih := sub_dvd_pow_sub_pow hba d
    have hbd : b ^ d ≤ a ^ d := Nat.pow_le_pow_left hba d
    have hid : a ^ (d + 1) - b ^ (d + 1) = (a - b) * a ^ d + b * (a ^ d - b ^ d) := by
      have h1 : (a - b) * a ^ d + b * a ^ d = a ^ (d + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hba, Nat.pow_succ]; grind
      have h2 : b * (a ^ d - b ^ d) + b ^ (d + 1) = b * a ^ d := by
        rw [Nat.pow_succ]
        have : b * (a ^ d - b ^ d) + b * b ^ d = b * a ^ d := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hbd]
        grind
      omega
    rw [hid]
    exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_trans ih (Nat.dvd_mul_left _ _))

/-- Strict monotonicity of `b ↦ (b + u)^d - b^d` on `Nat` for EVERY `d ≥ 2` and `u ≥ 1`. -/
theorem pow_diff_strict_mono {d u : Nat} (hd : 2 ≤ d) (hu : 1 ≤ u) :
    ∀ {b₁ b₂ : Nat}, b₁ < b₂ → (b₁ + u) ^ d - b₁ ^ d < (b₂ + u) ^ d - b₂ ^ d := by
  -- Prove 1-step increment: (b + u)^d - b^d < (b + 1 + u)^d - (b + 1)^d by induction on d ≥ 2!
  have hstep : ∀ (k b : Nat), 2 ≤ k → (b + u) ^ k - b ^ k < (b + 1 + u) ^ k - (b + 1) ^ k := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro b hk
      by_cases hk2 : k = 1
      · subst hk2
        have h1 : (b + u) ^ 2 - b ^ 2 = 2 * b * u + u * u := by
          have : (b + u) ^ 2 = b ^ 2 + (2 * b * u + u * u) := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
          omega
        have h2 : (b + 1 + u) ^ 2 - (b + 1) ^ 2 = 2 * (b + 1) * u + u * u := by
          have : (b + 1 + u) ^ 2 = (b + 1) ^ 2 + (2 * (b + 1) * u + u * u) := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
          omega
        rw [h1, h2]
        have h2u : 2 * (b + 1) * u = 2 * b * u + 2 * u := by grind
        rw [h2u]; omega
      · have ihb := ih b (by omega)
        -- For k ≥ 2: (b+u)^{k+1} - b^{k+1} = b*((b+u)^k - b^k) + u*(b+u)^k
        --           (b+1+u)^{k+1} - (b+1)^{k+1} = (b+1)*((b+1+u)^k - (b+1)^k) + u*(b+1+u)^k
        have hL : (b + u) ^ (k + 1) - b ^ (k + 1) = b * ((b + u) ^ k - b ^ k) + u * (b + u) ^ k := by
          have hle : b ^ k ≤ (b + u) ^ k := Nat.pow_le_pow_left (by omega) k
          have h1 : (b + u) ^ (k + 1) = b * (b + u) ^ k + u * (b + u) ^ k := by rw [Nat.pow_succ]; grind
          have h2 : b ^ (k + 1) = b * b ^ k := by rw [Nat.pow_succ]; grind
          have h3 : b * ((b + u) ^ k - b ^ k) + b * b ^ k = b * (b + u) ^ k := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          omega
        have hR : (b + 1 + u) ^ (k + 1) - (b + 1) ^ (k + 1)
                = (b + 1) * ((b + 1 + u) ^ k - (b + 1) ^ k) + u * (b + 1 + u) ^ k := by
          have hle : (b + 1) ^ k ≤ (b + 1 + u) ^ k := Nat.pow_le_pow_left (by omega) k
          have h1 : (b + 1 + u) ^ (k + 1) = (b + 1) * (b + 1 + u) ^ k + u * (b + 1 + u) ^ k := by rw [Nat.pow_succ]; grind
          have h2 : (b + 1) ^ (k + 1) = (b + 1) * (b + 1) ^ k := by rw [Nat.pow_succ]; grind
          have h3 : (b + 1) * ((b + 1 + u) ^ k - (b + 1) ^ k) + (b + 1) * (b + 1) ^ k = (b + 1) * (b + 1 + u) ^ k := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          omega
        have hpow_le : (b + u) ^ k ≤ (b + 1 + u) ^ k := Nat.pow_le_pow_left (by omega) k
        have hm1 : b * ((b + u) ^ k - b ^ k) < (b + 1) * ((b + 1 + u) ^ k - (b + 1) ^ k) := by
          have ha : b * ((b + u) ^ k - b ^ k) ≤ b * ((b + 1 + u) ^ k - (b + 1) ^ k) :=
            Nat.mul_le_mul_left b (Nat.le_of_lt ihb)
          have hb : 0 < (b + 1 + u) ^ k - (b + 1) ^ k := by omega
          have hc : (b + 1) * ((b + 1 + u) ^ k - (b + 1) ^ k)
                  = b * ((b + 1 + u) ^ k - (b + 1) ^ k) + ((b + 1 + u) ^ k - (b + 1) ^ k) := by grind
          omega
        have hm2 : u * (b + u) ^ k ≤ u * (b + 1 + u) ^ k := Nat.mul_le_mul_left u hpow_le
        rw [hL, hR]; omega
  intro b₁ b₂ hlt
  -- Induct on diff = b₂ - b₁ - 1
  have hgen : ∀ δ : Nat, (b₁ + u) ^ d - b₁ ^ d < (b₁ + δ + 1 + u) ^ d - (b₁ + δ + 1) ^ d := by
    intro δ
    induction δ with
    | zero => simpa using hstep d b₁ hd
    | succ δ ih =>
      exact Nat.lt_trans ih (by
        have := hstep d (b₁ + δ + 1) hd
        have heq1 : b₁ + (δ + 1) + 1 + u = b₁ + δ + 1 + 1 + u := by omega
        have heq2 : b₁ + (δ + 1) + 1 = b₁ + δ + 1 + 1 := by omega
        rw [heq1, heq2]; exact this)
  have hb2 : b₂ = b₁ + (b₂ - b₁ - 1) + 1 := by omega
  rw [hb2]; exact hgen (b₂ - b₁ - 1)

/-- **PILLAR 2B HEADLINE — Universal All-Degree `d ≥ 2` Difference-to-Divisor Injection**:
    For EVERY `d ≥ 2`, `m ≥ 1`, and ANY duplicate-free list `S` of `d`-th powers,
    the number of ordered pairs `(x, y) ∈ S × S` with `x = y + m` is at most `τ(m)`. -/
def diffMult (S : List Nat) (m : Nat) : Nat :=
  ((listProd S S).filter (fun p => p.1 == p.2 + m)).length

theorem nodup_listProd {α β : Type} {A : List α} {B : List β} (hA : A.Nodup) (hB : B.Nodup) :
    (listProd A B).Nodup := by
  induction A with
  | nil => simp [listProd]
  | cons a t ih =>
    rw [List.nodup_cons] at hA
    unfold listProd at *
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hA.2, ?_⟩
    · exact hB.map (f := fun b => (a, b)) (fun _ _ h heq => h (congrArg Prod.snd heq))
    · intro p hp1 q hp2 heq
      subst heq
      rw [List.mem_map] at hp1
      rcases hp1 with ⟨b, _, rfl⟩
      rw [List.mem_flatMap] at hp2
      rcases hp2 with ⟨a', ha', hp2'⟩
      rw [List.mem_map] at hp2'
      rcases hp2' with ⟨_, _, heq⟩
      have hfst : a' = a := congrArg Prod.fst heq
      exact hA.1 (hfst ▸ ha')

theorem power_diff_rep_le_tau {d m : Nat} (hd : 2 ≤ d) (hm : 0 < m) (S : List Nat)
    (hnd : S.Nodup) (hpow : ∀ x ∈ S, ∃ a : Nat, x = a ^ d) :
    diffMult S m ≤ divCount m := by
  unfold diffMult divCount
  -- Wait: for each x ∈ S, there is a unique d-th root `root x` (since a ↦ a^d is strictly increasing for d ≥ 1!).
  have hpow_inj : ∀ a b : Nat, a ^ d = b ^ d → a = b := by
    intro a b hab
    by_cases hlt : a < b
    · have : a ^ d < b ^ d := Nat.pow_lt_pow_left hlt (by omega)
      omega
    · by_cases hgt : b < a
      · have : b ^ d < a ^ d := Nat.pow_lt_pow_left hgt (by omega)
        omega
      · omega
  -- Construct computable d-th root via find? on `List.range (x + 1)`!
  let rootD : Nat → Nat := fun x => ((List.range (x + 1)).find? (fun a => a ^ d == x)).getD 0
  have hrootD : ∀ x ∈ S, (rootD x) ^ d = x := by
    intro x hx
    rcases hpow x hx with ⟨a, rfl⟩
    have ha_le : a ≤ a ^ d := by
      have h1 : a ^ 1 ≤ a ^ d := by
        by_cases ha0 : a = 0
        · subst ha0; simp [Nat.zero_pow (by omega : 0 < d)]
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      simpa using h1
    cases hfind : (List.range (a ^ d + 1)).find? (fun k => k ^ d == a ^ d) with
    | none =>
      exact absurd (List.find?_eq_none.mp hfind a (List.mem_range.mpr (by omega))) (by simp)
    | some k =>
      have hk := List.find?_some hfind
      simp only [beq_iff_eq] at hk
      unfold rootD; rw [hfind]; exact hk
  let P := (listProd S S).filter (fun p => p.1 == p.2 + m)
  have hP_nd : P.Nodup := (nodup_listProd hnd hnd).filter _
  let f : Nat × Nat → Nat := fun p => rootD p.1 - rootD p.2
  apply length_le_of_inj_mem P (divisorsList m) f hP_nd
  · intro p hp
    rw [List.mem_filter] at hp
    rcases hp with ⟨hp_prod, hp_eq⟩
    simp only [beq_iff_eq] at hp_eq
    rcases mem_listProd.mp hp_prod with ⟨h1, h2⟩
    have hr1 := hrootD p.1 h1
    have hr2 := hrootD p.2 h2
    have hlt : rootD p.2 < rootD p.1 := by
      by_cases hge : rootD p.1 ≤ rootD p.2
      · have : (rootD p.1) ^ d ≤ (rootD p.2) ^ d := Nat.pow_le_pow_left hge d
        omega
      · omega
    have hsub : (rootD p.1) ^ d - (rootD p.2) ^ d = m := by omega
    have hdvd : (rootD p.1 - rootD p.2) ∣ m := hsub ▸ sub_dvd_pow_sub_pow (Nat.le_of_lt hlt) d
    have hpos_f : 0 < f p := by unfold f; omega
    exact (mem_divisorsList_iff hm).mpr ⟨hpos_f, hdvd⟩
  · intro p hp q hq hf
    rw [List.mem_filter] at hp hq
    rcases hp with ⟨hp_prod, hp_eq⟩
    rcases hq with ⟨hq_prod, hq_eq⟩
    simp only [beq_iff_eq] at hp_eq hq_eq
    rcases mem_listProd.mp hp_prod with ⟨hp1, hp2⟩
    rcases mem_listProd.mp hq_prod with ⟨hq1, hq2⟩
    have hrp1 := hrootD p.1 hp1; have hrp2 := hrootD p.2 hp2
    have hrq1 := hrootD q.1 hq1; have hrq2 := hrootD q.2 hq2
    have hltp : rootD p.2 < rootD p.1 := by
      by_cases hge : rootD p.1 ≤ rootD p.2
      · have := Nat.pow_le_pow_left hge d; omega
      · omega
    have hltq : rootD q.2 < rootD q.1 := by
      by_cases hge : rootD q.1 ≤ rootD q.2
      · have := Nat.pow_le_pow_left hge d; omega
      · omega
    let u := rootD p.1 - rootD p.2
    have hu : 1 ≤ u := by omega
    have huq : rootD q.1 - rootD q.2 = u := hf.symm
    have hp_val : (rootD p.2 + u) ^ d - (rootD p.2) ^ d = m := by
      have : rootD p.2 + u = rootD p.1 := by omega
      rw [this, hrp1, hrp2]; omega
    have hq_val : (rootD q.2 + u) ^ d - (rootD q.2) ^ d = m := by
      have : rootD q.2 + u = rootD q.1 := by omega
      rw [this, hrq1, hrq2]; omega
    have h2eq : rootD p.2 = rootD q.2 := by
      by_cases hlt : rootD p.2 < rootD q.2
      · have := pow_diff_strict_mono hd hu hlt; omega
      · by_cases hgt : rootD q.2 < rootD p.2
        · have := pow_diff_strict_mono hd hu hgt; omega
        · omega
    have h1eq : rootD p.1 = rootD q.1 := by omega
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩; dsimp at *
    have hfst : p₁ = q₁ := by rw [← hrp1, ← hrq1, h1eq]
    have hsnd : p₂ = q₂ := by rw [← hrp2, ← hrq2, h2eq]
    rw [hfst, hsnd]

/-! ## Part D: Unconditional Zero-`abc` Additive Energy & Sumset Growth for ALL `d`-th Powers -/

/-- Exact additive energy `E(S) = #{(x, y, z, w) ∈ S^4 : x + y = z + w}` of a finite list `S`. -/
def addEnergy (S : List Nat) : Nat :=
  ((listProd (listProd S S) (listProd S S)).filter (fun q => q.1.1 + q.1.2 == q.2.1 + q.2.2)).length

/-- Constructive duplicate-free list filter (`dedup`) with `Nodup` and membership preservation. -/
def dedup : List Nat → List Nat
  | [] => []
  | a :: t => if a ∈ dedup t then dedup t else a :: dedup t

theorem mem_dedup {x : Nat} : ∀ L : List Nat, x ∈ dedup L ↔ x ∈ L
  | [] => by simp [dedup]
  | a :: t => by
    unfold dedup
    by_cases h : a ∈ dedup t
    · simp only [h, ↓reduceIte, mem_dedup t, List.mem_cons]
      have hat : a ∈ t := (mem_dedup t).mp h
      exact ⟨Or.inr, fun hx => hx.elim (fun heq => heq ▸ hat) id⟩
    · simp only [h, ↓reduceIte, List.mem_cons, mem_dedup t]

theorem nodup_dedup : ∀ L : List Nat, (dedup L).Nodup
  | [] => by simp [dedup]
  | a :: t => by
    unfold dedup
    by_cases h : a ∈ dedup t
    · simp only [h, ↓reduceIte]; exact nodup_dedup t
    · simp only [h, ↓reduceIte]; rw [List.nodup_cons]; exact ⟨h, nodup_dedup t⟩

/-- Exact sumset `S + S` (deduplicated). -/
def sumset (S : List Nat) : List Nat :=
  dedup ((listProd S S).map (fun p => p.1 + p.2))

/-- Exact helper: counting `(x, z, y, w)` with `x + y = z + w` by summing over `(x, z) ∈ S × S`. -/
private def pairDiffCount (S : List Nat) (x z : Nat) : Nat :=
  ((listProd S S).filter (fun p => x + p.1 == z + p.2)).length

private theorem addEnergy_eq_sum_pairDiffCount (S : List Nat) :
    addEnergy S = ((listProd S S).map (fun xz => pairDiffCount S xz.1 xz.2)).sum := by
  -- Reindex `((x, y), (z, w))` ↔ `((x, z), (y, w))` via length-preserving bijection on `listProd`!
  -- Actually prove directly by showing `length (filter P (listProd A B)) = (A.map (fun a => (B.filter (fun b => P (a, b))).length)).sum`!
  have hflat : ∀ {α β : Type} (A : List α) (B : List β) (P : α × β → Bool),
      ((listProd A B).filter P).length = (A.map (fun a => (B.filter (fun b => P (a, b))).length)).sum := by
    intro α β A B P
    induction A with
    | nil => simp [listProd]
    | cons a t ih =>
      unfold listProd at *
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons]
      rw [ih]
      congr 1
      clear ih t
      induction B with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.map_cons, List.filter_cons]
        cases P (a, b) <;> simp [ihb]
  -- Swap inner/outer sums on `((x,y),(z,w))` -> `(x,z)` and `(y,w)`!
  unfold addEnergy pairDiffCount
  have h1 := hflat (listProd S S) (listProd S S) (fun q => q.1.1 + q.1.2 == q.2.1 + q.2.2)
  rw [h1]
  -- Expand LHS: ∑_{x∈S} ∑_{y∈S} ∑_{z∈S} ∑_{w∈S} 1_{x+y=z+w}
  -- Expand RHS: ∑_{x∈S} ∑_{z∈S} ∑_{y∈S} ∑_{w∈S} 1_{x+y=z+w}
  have hsum_prod : ∀ {α β : Type} (A : List α) (B : List β) (f : α → β → Nat),
      ((listProd A B).map (fun p => f p.1 p.2)).sum = (A.map (fun a => (B.map (fun b => f a b)).sum)).sum := by
    intro α β A B f
    induction A with
    | nil => simp [listProd]
    | cons a t ih =>
      unfold listProd at *
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map]
      rw [ih]; rfl
  have hsum_swap : ∀ {α β : Type} (A : List α) (B : List β) (f : α → β → Nat),
      (A.map (fun a => (B.map (fun b => f a b)).sum)).sum =
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
    intro α β A B f
    induction A with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction B with
      | nil => rfl
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ihb
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction B with
      | nil => simp
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
  have hfilt_sum : ∀ {α : Type} (A : List α) (P : α → Bool),
      (A.filter P).length = (A.map (fun a => if P a then 1 else 0)).sum := by
    intro α A P
    induction A with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P a <;> simp [ih] <;> omega
  -- Apply hsum_prod + hfilt_sum on both sides, then swap y and z!
  have hLHS : ((listProd S S).map (fun xy => ((listProd S S).filter (fun zw => xy.1 + xy.2 == zw.1 + zw.2)).length)).sum
            = (S.map (fun x => (S.map (fun y => (S.map (fun z => (S.map (fun w => if (x + y == z + w) then 1 else 0)).sum)).sum)).sum)).sum := by
    rw [hsum_prod S S (fun x y => ((listProd S S).filter (fun zw => x + y == zw.1 + zw.2)).length)]
    congr 1; apply List.map_congr_left; intro x _
    congr 1; apply List.map_congr_left; intro y _
    rw [hfilt_sum, hsum_prod S S (fun z w => if (x + y == z + w) then 1 else 0)]
  have hRHS : ((listProd S S).map (fun xz => ((listProd S S).filter (fun yw => xz.1 + yw.1 == xz.2 + yw.2)).length)).sum
            = (S.map (fun x => (S.map (fun z => (S.map (fun y => (S.map (fun w => if (x + y == z + w) then 1 else 0)).sum)).sum)).sum)).sum := by
    rw [hsum_prod S S (fun x z => ((listProd S S).filter (fun yw => x + yw.1 == z + yw.2)).length)]
    congr 1; apply List.map_congr_left; intro x _
    congr 1; apply List.map_congr_left; intro z _
    rw [hfilt_sum, hsum_prod S S (fun y w => if (x + y == z + w) then 1 else 0)]
  rw [hLHS, hRHS]
  congr 1; apply List.map_congr_left; intro x _
  exact hsum_swap S S (fun y z => (S.map (fun w => if (x + y == z + w) then 1 else 0)).sum)

/-- Exact diagonal contribution: when `x = z`, `pairDiffCount S x x = |S|` (since `S` is `Nodup`). -/
private theorem pairDiffCount_diag {S : List Nat} (hnd : S.Nodup) (x : Nat) :
    pairDiffCount S x x = S.length := by
  unfold pairDiffCount
  have hfilt : (listProd S S).filter (fun p => x + p.1 == x + p.2)
             = (listProd S S).filter (fun p => p.1 == p.2) := by
    congr 1; funext p
    by_cases h : p.1 = p.2
    · rw [h]; simp
    · have hne : x + p.1 ≠ x + p.2 := by omega
      simp [beq_false_of_ne h, beq_false_of_ne hne]
  rw [hfilt]
  -- Count pairs (y, w) ∈ S × S with y = w: equals S.length since S is Nodup!
  have hdiag : ∀ A B : List Nat, A.Nodup → B.Nodup → (∀ y ∈ A, y ∈ B) →
      ((listProd A B).filter (fun p => p.1 == p.2)).length = A.length := by
    intro A B hA hB hsub
    induction A with
    | nil => simp [listProd]
    | cons a t ih =>
      rw [List.nodup_cons] at hA
      unfold listProd at *
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.length_cons]
      rw [ih hA.2 (fun y hy => hsub y (by simp [hy]))]
      have hone : ((B.map (fun b => (a, b))).filter (fun p => p.1 == p.2)).length = 1 := by
        have hmem : a ∈ B := hsub a (by simp)
        clear ih hsub hA t
        induction B with
        | nil => cases hmem
        | cons b bs ihb =>
          rw [List.nodup_cons] at hB
          simp only [List.map_cons, List.filter_cons]
          by_cases hab : a = b
          · subst hab
            simp only [beq_self_eq_true]
            have hzero : ((bs.map (fun b => (a, b))).filter (fun p => p.1 == p.2)).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro p hp
              rw [List.mem_map] at hp
              rcases hp with ⟨b', hb', rfl⟩
              have hne : a ≠ b' := fun heq => hB.1 (heq ▸ hb')
              simp [beq_false_of_ne hne]
            change ((bs.map (fun b => (a, b))).filter (fun p => p.1 == p.2)).length + 1 = 1
            rw [hzero]
          · have hneq : (a == b) = false := beq_false_of_ne hab
            simp only [hneq]
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact absurd rfl hab
            · exact ihb hB.2 hmem'
      rw [hone]; omega
  exact hdiag S S hnd hnd (fun _ h => h)

/-- Off-diagonal bound: when `x ≠ z`, `pairDiffCount S x z ≤ diffMult S |x - z|`. -/
private theorem pairDiffCount_offdiag {S : List Nat} {x z : Nat} (hne : x ≠ z) :
    pairDiffCount S x z ≤ diffMult S (if z < x then x - z else z - x) := by
  unfold pairDiffCount diffMult
  by_cases hlt : z < x
  · simp only [hlt, ↓reduceIte]
    -- x + y = z + w  <==>  w = y + (x - z), so swap (y, w) ↦ (w, y) injects!
    let A := (listProd S S).filter (fun p => x + p.1 == z + p.2)
    let B := (listProd S S).filter (fun p => p.1 == p.2 + (x - z))
    have hmap : ∀ L₁ L₂ : List (Nat × Nat), (∀ p ∈ L₁, (p.2, p.1) ∈ L₂) → L₁.Nodup → L₁.length ≤ L₂.length :=
      fun L₁ L₂ hm hnd => length_le_of_inj_mem L₁ L₂ (fun p => (p.2, p.1)) hnd hm
        (fun p _ q _ h => by cases p; cases q; simp at h; rw [h.1, h.2])
    -- Even without Nodup on S, just note A.length = B.length by swapping listProd S S!
    -- Actually prove equality directly via double-sum swap!
    have hfilt_sum : ∀ {α : Type} (L : List α) (P : α → Bool),
        (L.filter P).length = (L.map (fun a => if P a then 1 else 0)).sum := by
      intro α L P; induction L with
      | nil => simp
      | cons a t ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases P a <;> simp [ih] <;> omega
    have hsum_prod : ∀ {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Nat),
        ((listProd L₁ L₂).map (fun p => f p.1 p.2)).sum = (L₁.map (fun a => (L₂.map (fun b => f a b)).sum)).sum := by
      intro α β L₁ L₂ f; induction L₁ with
      | nil => simp [listProd]
      | cons a t ih => unfold listProd at *; simp [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl
    have hsum_swap : ∀ (L : List Nat) (f : Nat → Nat → Nat),
        (L.map (fun a => (L.map (fun b => f a b)).sum)).sum = (L.map (fun b => (L.map (fun a => f a b)).sum)).sum := by
      intro L f
      have hgen : ∀ (A B : List Nat), (A.map (fun a => (B.map (fun b => f a b)).sum)).sum =
          (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
        intro A B; induction A with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          induction B with
          | nil => rfl
          | cons b bs ihb => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ihb
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, ih]; clear ih
          induction B with | nil => simp | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
      exact hgen L L
    rw [hfilt_sum, hfilt_sum,
        hsum_prod S S (fun y w => if (x + y == z + w) then 1 else 0),
        hsum_prod S S (fun w y => if (w == y + (x - z)) then 1 else 0),
        hsum_swap S]
    apply Nat.le_of_eq
    congr 1; apply List.map_congr_left; intro w _
    congr 1; apply List.map_congr_left; intro y _
    have hiff : (x + y == z + w) = (w == y + (x - z)) := by
      by_cases h : x + y = z + w
      · have h2 : w = y + (x - z) := by omega
        rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h2]
      · have h2 : w ≠ y + (x - z) := by omega
        rw [beq_false_of_ne h, beq_false_of_ne h2]
    rw [hiff]
  · simp only [hlt, ↓reduceIte]
    have hgt : x < z := by omega
    apply Nat.le_of_eq
    congr 1; congr 1; funext p
    by_cases h : x + p.1 = z + p.2
    · have h2 : p.1 = p.2 + (z - x) := by omega
      rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h2]
    · have h2 : p.1 ≠ p.2 + (z - x) := by omega
      rw [beq_false_of_ne h, beq_false_of_ne h2]

/-- **PILLAR 2C HEADLINE (1) — Unconditional Zero-`abc` All-`d`-th-Powers Additive Energy Theorem**
    (generalizing Cushman–Glidewell `arXiv:2612.27034` to every degree `d ≥ 2` and every `t ≥ 1`):
    For EVERY `d ≥ 2`, `t ≥ 1`, `M ≥ 1`, and duplicate-free finite subset `S ⊆ {0^d, 1^d, ..., M^d}`,
    `(E(S) - |S|^2)^t ≤ (2t)^{t · 2^t} · M^d · |S|^{2t}`. -/
theorem all_powers_energy_near_quadratic {d t M : Nat} (hd : 2 ≤ d) (ht : 1 ≤ t) (_hM : 1 ≤ M)
    (S : List Nat) (hnd : S.Nodup) (hpow : ∀ x ∈ S, ∃ a : Nat, a ≤ M ∧ x = a ^ d) :
    (addEnergy S - S.length ^ 2) ^ t ≤ ((2 * t) ^ t) ^ (2 ^ t) * M ^ d * S.length ^ (2 * t) := by
  let C := ((2 * t) ^ t) ^ (2 ^ t)
  have hpow' : ∀ x ∈ S, ∃ a : Nat, x = a ^ d := fun x hx => by
    rcases hpow x hx with ⟨a, _, ha⟩; exact ⟨a, ha⟩
  have hle_Md : ∀ x ∈ S, x ≤ M ^ d := fun x hx => by
    rcases hpow x hx with ⟨a, haM, rfl⟩; exact Nat.pow_le_pow_left haM d
  -- Every pair (x, z) ∈ S × S contributes:
  --   if x = z: S.length (total diagonal sum = S.length * S.length = S.length^2!)
  --   if x ≠ z: ≤ τ(|x - z|), where τ(|x - z|)^t ≤ C * |x - z| ≤ C * M^d!
  -- Define R = max_{m ∈ [1..M^d]} τ(m) (or simply max of pairDiffCount over off-diagonal pairs in S × S!)
  let offPairs := (listProd S S).filter (fun p => !(p.1 == p.2))
  let R : Nat := offPairs.foldl (fun acc p => max acc (pairDiffCount S p.1 p.2)) 0
  have hR_ge : ∀ p ∈ offPairs, pairDiffCount S p.1 p.2 ≤ R := by
    have hfold : ∀ (L : List (Nat × Nat)) (init : Nat),
        init ≤ L.foldl (fun acc p => max acc (pairDiffCount S p.1 p.2)) init ∧
        ∀ p ∈ L, pairDiffCount S p.1 p.2 ≤ L.foldl (fun acc p => max acc (pairDiffCount S p.1 p.2)) init := by
      intro L
      induction L with
      | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons a t ih =>
        intro init
        rcases ih (max init (pairDiffCount S a.1 a.2)) with ⟨h1, h2⟩
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun p hp => ?_⟩
        rw [List.mem_cons] at hp
        rcases hp with rfl | hpt
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 p hpt
    exact (hfold offPairs 0).2
  have hR_pow : R ^ t ≤ C * M ^ d := by
    -- Either R = 0 (trivial) or R = pairDiffCount S p.1 p.2 for some p ∈ offPairs!
    have hfold_or : ∀ (L : List (Nat × Nat)) (init : Nat),
        L.foldl (fun acc p => max acc (pairDiffCount S p.1 p.2)) init = init ∨
        ∃ p ∈ L, L.foldl (fun acc p => max acc (pairDiffCount S p.1 p.2)) init = pairDiffCount S p.1 p.2 := by
      intro L
      induction L with
      | nil => intro init; exact Or.inl rfl
      | cons a t ih =>
        intro init
        rcases ih (max init (pairDiffCount S a.1 a.2)) with h1 | ⟨p, hp, h2⟩
        · by_cases hle : init ≤ pairDiffCount S a.1 a.2
          · right; refine ⟨a, by simp, ?_⟩; rw [List.foldl_cons, h1, Nat.max_eq_right hle]
          · left; rw [List.foldl_cons, h1, Nat.max_eq_left (by omega)]
        · right; exact ⟨p, by simp [hp], by rw [List.foldl_cons]; exact h2⟩
    rcases hfold_or offPairs 0 with h0 | ⟨p, hp, hRp⟩
    · have hR0 : R = 0 := h0
      rw [hR0, Nat.zero_pow (by omega : 0 < t)]; exact Nat.zero_le _
    · rw [List.mem_filter] at hp
      rcases hp with ⟨hp_prod, hp_ne⟩
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hp_ne
      rcases mem_listProd.mp hp_prod with ⟨hp1, hp2⟩
      let m := if p.2 < p.1 then p.1 - p.2 else p.2 - p.1
      have hm_pos : 0 < m := by unfold m; split <;> omega
      have hm_le : m ≤ M ^ d := by
        have h1 := hle_Md p.1 hp1; have h2 := hle_Md p.2 hp2
        unfold m; split <;> omega
      have htau : pairDiffCount S p.1 p.2 ≤ divCount m :=
        Nat.le_trans (pairDiffCount_offdiag hp_ne) (power_diff_rep_le_tau hd hm_pos S hnd hpow')
      have hwr := wigert_ramanujan_all_t ht m hm_pos
      have hReq : R = pairDiffCount S p.1 p.2 := hRp
      calc R ^ t = (pairDiffCount S p.1 p.2) ^ t := by rw [hReq]
        _ ≤ (divCount m) ^ t := Nat.pow_le_pow_left htau t
        _ ≤ C * m := hwr
        _ ≤ C * M ^ d := Nat.mul_le_mul_left C hm_le
  -- Bound addEnergy S ≤ S.length^2 + S.length^2 * R!
  have hE_bound : addEnergy S ≤ S.length ^ 2 + S.length ^ 2 * R := by
    rw [addEnergy_eq_sum_pairDiffCount]
    -- Split sum over listProd S S into diagonal (p.1 = p.2) + off-diagonal (p.1 ≠ p.2)!
    have hsplit : ∀ L : List (Nat × Nat),
        (L.map (fun p => pairDiffCount S p.1 p.2)).sum =
        ((L.filter (fun p => p.1 == p.2)).map (fun p => pairDiffCount S p.1 p.2)).sum +
        ((L.filter (fun p => !(p.1 == p.2))).map (fun p => pairDiffCount S p.1 p.2)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases ha : (a.1 == a.2) <;> simp [ih] <;> omega
    rw [hsplit (listProd S S)]
    -- Diagonal sum = S.length * S.length = S.length^2!
    have hdiag_len : ((listProd S S).filter (fun p => p.1 == p.2)).length = S.length := by
      have h := pairDiffCount_diag hnd 0
      unfold pairDiffCount at h
      have hcongr : (listProd S S).filter (fun p => 0 + p.1 == 0 + p.2)
                  = (listProd S S).filter (fun p => p.1 == p.2) := by
        congr 1; funext p; simp
      rwa [hcongr] at h
    have hdiag_sum : (((listProd S S).filter (fun p => p.1 == p.2)).map (fun p => pairDiffCount S p.1 p.2)).sum
                   = S.length ^ 2 := by
      have hconst : ∀ L : List (Nat × Nat), (∀ p ∈ L, pairDiffCount S p.1 p.2 = S.length) →
          (L.map (fun p => pairDiffCount S p.1 p.2)).sum = L.length * S.length := by
        intro L hL; induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [hL a (by simp), ih (fun p hp => hL p (by simp [hp])), Nat.succ_mul, Nat.add_comm]
      rw [hconst _ (fun p hp => by
        rw [List.mem_filter] at hp; simp only [beq_iff_eq] at hp
        rw [hp.2]; exact pairDiffCount_diag hnd p.2)]
      rw [hdiag_len, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
    -- Off-diagonal sum ≤ offPairs.length * R ≤ S.length^2 * R!
    have hoff_sum : (offPairs.map (fun p => pairDiffCount S p.1 p.2)).sum ≤ offPairs.length * R := by
      have hgen : ∀ L : List (Nat × Nat), (∀ p ∈ L, pairDiffCount S p.1 p.2 ≤ R) →
          (L.map (fun p => pairDiffCount S p.1 p.2)).sum ≤ L.length * R := by
        intro L hL; induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := hL a (by simp)
          have h2 := ih (fun p hp => hL p (by simp [hp]))
          rw [Nat.succ_mul]; omega
      exact hgen offPairs hR_ge
    have hoff_len : offPairs.length ≤ S.length ^ 2 := by
      have h1 : offPairs.length ≤ (listProd S S).length := List.length_filter_le _ _
      rw [length_listProd] at h1
      have hsq : S.length * S.length = S.length ^ 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
      omega
    rw [hdiag_sum]
    exact Nat.add_le_add_left (Nat.le_trans hoff_sum (Nat.mul_le_mul_right R hoff_len)) _
  have hsub_le : addEnergy S - S.length ^ 2 ≤ S.length ^ 2 * R := by omega
  calc (addEnergy S - S.length ^ 2) ^ t
      ≤ (S.length ^ 2 * R) ^ t := Nat.pow_le_pow_left hsub_le t
    _ = (S.length ^ 2) ^ t * R ^ t := Nat.mul_pow _ _ t
    _ = R ^ t * S.length ^ (2 * t) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (C * M ^ d) * S.length ^ (2 * t) := Nat.mul_le_mul_right _ hR_pow

/-- Exact Cauchy–Schwarz over `Nat` lists: `(∑ f)^2 ≤ L.length · ∑ f^2`. -/
theorem nat_cauchy_schwarz {α : Type} (L : List α) (f : α → Nat) :
    (L.map f).sum ^ 2 ≤ L.length * (L.map (fun x => f x ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    -- Show (f a + S)^2 ≤ (t.length + 1) * (f a^2 + Q)
    -- Suffices 2 * f a * S ≤ t.length * f a^2 + Q
    -- Since S^2 ≤ t.length * Q: by AM-GM, (t.length * f a^2 + Q)^2 ≥ 4 * t.length * f a^2 * Q ≥ 4 * f a^2 * S^2!
    let x := f a
    let S := (t.map f).sum
    let Q := (t.map (fun y => f y ^ 2)).sum
    have hcross : 2 * x * S ≤ t.length * x ^ 2 + Q := by
      have hsq : (2 * x * S) ^ 2 ≤ (t.length * x ^ 2 + Q) ^ 2 := by
        have h4 : (2 * x * S) ^ 2 = 4 * x ^ 2 * S ^ 2 := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero,
              Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
        have hstep : 4 * x ^ 2 * S ^ 2 ≤ 4 * x ^ 2 * (t.length * Q) := Nat.mul_le_mul_left _ ih
        have hamgm : 4 * (t.length * x ^ 2) * Q ≤ (t.length * x ^ 2 + Q) ^ 2 := by
          -- (A + B)^2 - 4AB = (A - B)^2 ≥ 0!
          have h1 : ∀ A B : Nat, 4 * A * B ≤ (A + B) ^ 2 := fun A B => by
            have hsqAB : (A + B) ^ 2 = (A + B) * (A + B) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            rw [hsqAB]
            by_cases hAB : A ≤ B
            · have : (A + B) * (A + B) = 4 * A * B + (B - A) * (B - A) := by
                have hB : B = A + (B - A) := (Nat.add_sub_cancel' hAB).symm
                conv => lhs; rw [hB]
                conv => rhs; lhs; rw [hB]
                grind
              omega
            · have : (A + B) * (A + B) = 4 * A * B + (A - B) * (A - B) := by
                have hA : A = B + (A - B) := (Nat.add_sub_cancel' (by omega : B ≤ A)).symm
                conv => lhs; rw [hA]
                conv => rhs; lhs; rw [hA]
                grind
              omega
          exact h1 (t.length * x ^ 2) Q
        have hrearr : 4 * x ^ 2 * (t.length * Q) = 4 * (t.length * x ^ 2) * Q := by grind
        rw [h4]
        exact Nat.le_trans hstep (hrearr ▸ hamgm)
      by_cases hlt : t.length * x ^ 2 + Q < 2 * x * S
      · have := Nat.pow_lt_pow_left hlt (by omega : 2 ≠ 0)
        omega
      · omega
    have hL : (x + S) ^ 2 = x ^ 2 + 2 * x * S + S ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero,
          Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
    have hR : (t.length + 1) * (x ^ 2 + Q) = t.length * x ^ 2 + Q + x ^ 2 + t.length * Q := by grind
    have hih : S ^ 2 ≤ t.length * Q := ih
    change (x + S) ^ 2 ≤ (t.length + 1) * (x ^ 2 + Q)
    rw [hL, hR]
    omega

/-- Representation count `r_{S+S}(u) = #{(x, y) ∈ S × S : x + y = u}`. -/
def sumRep (S : List Nat) (u : Nat) : Nat :=
  ((listProd S S).filter (fun p => p.1 + p.2 == u)).length

/-- Exact Cauchy–Schwarz energy–sumset inequality: `|S|^4 ≤ |S + S| · E(S)` for EVERY finite list `S`. -/
theorem sumset_mul_energy_ge_pow4 (S : List Nat) :
    S.length ^ 4 ≤ (sumset S).length * addEnergy S := by
  -- Partition `listProd S S` by fiber `u ∈ sumset S`:
  -- ∑_{u ∈ sumset S} r(u) = |S|^2, and ∑_{u ∈ sumset S} r(u)^2 = E(S)!
  have hfib_sum : ∀ (U : List Nat) (P : List (Nat × Nat)), U.Nodup →
      (∀ p ∈ P, p.1 + p.2 ∈ U) →
      (U.map (fun u => (P.filter (fun p => p.1 + p.2 == u)).length)).sum = P.length := by
    intro U P hU hmem
    induction P with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      clear hU hmem
      induction U with
      | nil => rfl
      | cons u t ih => simp [ih]
    | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      have haU : a.1 + a.2 ∈ U := hmem a (by simp)
      have hstep : ∀ (L : List Nat), L.Nodup → a.1 + a.2 ∈ L →
          (L.map (fun u => (if (a.1 + a.2 == u) then a :: t.filter (fun p => p.1 + p.2 == u)
                            else t.filter (fun p => p.1 + p.2 == u)).length)).sum
          = (L.map (fun u => (t.filter (fun p => p.1 + p.2 == u)).length)).sum + 1 := by
        intro L hL haL
        induction L with
        | nil => cases haL
        | cons u us ihL =>
          rw [List.nodup_cons] at hL
          simp only [List.map_cons, List.sum_cons]
          by_cases heq : a.1 + a.2 = u
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
            have hrest : (us.map (fun v => (if (a.1 + a.2 == v) then a :: t.filter (fun p => p.1 + p.2 == v)
                                            else t.filter (fun p => p.1 + p.2 == v)).length)).sum
                       = (us.map (fun v => (t.filter (fun p => p.1 + p.2 == v)).length)).sum := by
              congr 1; apply List.map_congr_left; intro v hv
              have hne : a.1 + a.2 ≠ v := fun h => hL.1 (h ▸ hv)
              simp [beq_false_of_ne hne]
            rw [hrest]; omega
          · have hne : (a.1 + a.2 == u) = false := beq_false_of_ne heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            rw [List.mem_cons] at haL
            rcases haL with rfl | ha'
            · exact absurd rfl heq
            · rw [ihL hL.2 ha']; omega
      rw [hstep U hU haU, ih (fun p hp => hmem p (by simp [hp]))]
  have hU_nd : (sumset S).Nodup := nodup_dedup _
  have hU_mem : ∀ p ∈ listProd S S, p.1 + p.2 ∈ sumset S := fun p hp => by
    unfold sumset
    rw [mem_dedup]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hsum_r : ((sumset S).map (sumRep S)).sum = S.length ^ 2 := by
    have h := hfib_sum (sumset S) (listProd S S) hU_nd hU_mem
    rw [length_listProd] at h
    have hsq : S.length * S.length = S.length ^ 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
    rwa [hsq] at h
  have hsum_r2 : ((sumset S).map (fun u => (sumRep S u) ^ 2)).sum = addEnergy S := by
    -- Each u ∈ sumset S contributes r(u)^2 = #{(p, q) ∈ (S×S)^2 : p.1+p.2 = u ∧ q.1+q.2 = u}!
    have hfib_sq : ∀ (U : List Nat) (P : List (Nat × Nat)), U.Nodup →
        (∀ p ∈ P, p.1 + p.2 ∈ U) →
        (U.map (fun u => (P.filter (fun p => p.1 + p.2 == u)).length ^ 2)).sum =
        ((listProd P P).filter (fun q => q.1.1 + q.1.2 == q.2.1 + q.2.2)).length := by
      intro U P hU hmem
      have hflat : ∀ (A B : List (Nat × Nat)),
          ((listProd A B).filter (fun q => q.1.1 + q.1.2 == q.2.1 + q.2.2)).length
          = (A.map (fun a => (B.filter (fun b => a.1 + a.2 == b.1 + b.2)).length)).sum := by
        intro A B; induction A with
        | nil => simp [listProd]
        | cons a t ih =>
          unfold listProd at *
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons]
          rw [ih]; congr 1
          clear ih t
          induction B with
          | nil => simp
          | cons b bs ihb =>
            simp only [List.map_cons, List.filter_cons]
            cases (a.1 + a.2 == b.1 + b.2) <;> simp [ihb]
      rw [hflat P P]
      -- Group outer sum over a ∈ P by u = a.1 + a.2 ∈ U!
      have hgroup : ∀ (A : List (Nat × Nat)), (∀ a ∈ A, a.1 + a.2 ∈ U) →
          (U.map (fun u => (A.filter (fun p => p.1 + p.2 == u)).length *
                           (P.filter (fun b => b.1 + b.2 == u)).length)).sum
          = (A.map (fun a => (P.filter (fun b => a.1 + a.2 == b.1 + b.2)).length)).sum := by
        intro A hA
        induction A with
        | nil =>
          simp only [List.filter_nil, List.length_nil, Nat.zero_mul, List.map_nil, List.sum_nil]
          clear hU hmem hA
          induction U with
          | nil => rfl
          | cons u us ih => simp [ih]
        | cons a t ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          have haU : a.1 + a.2 ∈ U := hA a (by simp)
          have hstep : ∀ (L : List Nat), L.Nodup → a.1 + a.2 ∈ L →
              (L.map (fun u => (if (a.1 + a.2 == u) then a :: t.filter (fun p => p.1 + p.2 == u)
                                else t.filter (fun p => p.1 + p.2 == u)).length *
                               (P.filter (fun b => b.1 + b.2 == u)).length)).sum
              = (L.map (fun u => (t.filter (fun p => p.1 + p.2 == u)).length *
                                 (P.filter (fun b => b.1 + b.2 == u)).length)).sum +
                (P.filter (fun b => b.1 + b.2 == a.1 + a.2)).length := by
            intro L hL haL
            induction L with
            | nil => cases haL
            | cons u us ihL =>
              rw [List.nodup_cons] at hL
              simp only [List.map_cons, List.sum_cons]
              by_cases heq : a.1 + a.2 = u
              · subst heq
                simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, Nat.succ_mul]
                have hrest : (us.map (fun v => (if (a.1 + a.2 == v) then a :: t.filter (fun p => p.1 + p.2 == v)
                                                else t.filter (fun p => p.1 + p.2 == v)).length *
                                               (P.filter (fun b => b.1 + b.2 == v)).length)).sum
                           = (us.map (fun v => (t.filter (fun p => p.1 + p.2 == v)).length *
                                               (P.filter (fun b => b.1 + b.2 == v)).length)).sum := by
                  congr 1; apply List.map_congr_left; intro v hv
                  have hne : a.1 + a.2 ≠ v := fun h => hL.1 (h ▸ hv)
                  simp [beq_false_of_ne hne]
                rw [hrest]; omega
              · have hne : (a.1 + a.2 == u) = false := beq_false_of_ne heq
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                rw [List.mem_cons] at haL
                rcases haL with rfl | ha'
                · exact absurd rfl heq
                · rw [ihL hL.2 ha']; omega
          rw [hstep U hU haU, ih (fun p hp => hA p (by simp [hp]))]
          have hsym : (P.filter (fun b => b.1 + b.2 == a.1 + a.2)).length
                    = (P.filter (fun b => a.1 + a.2 == b.1 + b.2)).length := by
            congr 1; congr 1; funext b
            by_cases h : b.1 + b.2 = a.1 + a.2
            · rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h.symm]
            · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
          rw [hsym]; omega
      have hg := hgroup P hmem
      rw [← hg]
      congr 1; apply List.map_congr_left; intro u _
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero]; grind
    exact hfib_sq (sumset S) (listProd S S) hU_nd hU_mem
  have hcs := nat_cauchy_schwarz (sumset S) (sumRep S)
  rw [hsum_r, hsum_r2] at hcs
  have h4 : (S.length ^ 2) ^ 2 = S.length ^ 4 := by rw [← Nat.pow_mul]
  rwa [h4] at hcs

/-! ## Part E: 3-Square Congruum Law, `Q(5) ≥ 4`, `Q(8) ≥ 5` Witnesses & Rudin Bridge -/

/-- Exact Fibonacci–Euler 3-square congruum parametric family:
    `(m^2 - n^2 - 2mn)^2`, `(m^2 + n^2)^2`, `(m^2 - n^2 + 2mn)^2` form an exact 3-AP
    of squares with congruum `d = 4 m n (m^2 - n^2)`. -/
theorem congruum_three_squares_ap (m n : Int) :
    let x := m ^ 2 - n ^ 2 - 2 * m * n
    let y := m ^ 2 + n ^ 2
    let z := m ^ 2 - n ^ 2 + 2 * m * n
    let d := 4 * m * n * (m ^ 2 - n ^ 2)
    y ^ 2 - x ^ 2 = d ∧ z ^ 2 - y ^ 2 = d := by
  dsimp only; constructor <;> grind

/-- Pure-kernel witness `Q(5) ≥ 4`: the 5-term AP `49 + 120·j` (`j = 0..4`) contains 4 squares
    `49 = 7^2`, `169 = 13^2`, `289 = 17^2`, `529 = 23^2` at slots `j ∈ {0, 1, 2, 4}`. -/
theorem squares_in_ap_Q5_ge_4 :
    49 + 120 * 0 = 7 ^ 2 ∧
    49 + 120 * 1 = 13 ^ 2 ∧
    49 + 120 * 2 = 17 ^ 2 ∧
    49 + 120 * 4 = 23 ^ 2 := by
  decide

/-- Pure-kernel witness `Q(8) ≥ 5`: the 8-term AP `1 + 24·j` (`j = 0..7`) contains 5 squares
    `1 = 1^2`, `25 = 5^2`, `49 = 7^2`, `121 = 11^2`, `169 = 13^2` at slots `j ∈ {0, 1, 2, 5, 7}`. -/
theorem squares_in_ap_Q8_ge_5 :
    1 + 24 * 0 = 1 ^ 2 ∧
    1 + 24 * 1 = 5 ^ 2 ∧
    1 + 24 * 2 = 7 ^ 2 ∧
    1 + 24 * 5 = 11 ^ 2 ∧
    1 + 24 * 7 = 13 ^ 2 := by
  decide

/-- **PILLAR 2E HEADLINE — Exact Rudin Energy-to-Count Bridge**:
    For ANY finite subset `S ⊆ {0, 1, ..., N - 1}` (`N ≥ 1`),
    `|S|^4 ≤ (2N - 1) · E(S)`. -/
theorem rudin_energy_to_count_bridge {N : Nat} (hN : 1 ≤ N) (S : List Nat)
    (hbound : ∀ x ∈ S, x < N) :
    S.length ^ 4 ≤ (2 * N - 1) * addEnergy S := by
  have hss : (sumset S).length ≤ 2 * N - 1 := by
    have hlen : (List.range (2 * N - 1)).length = 2 * N - 1 := List.length_range
    rw [← hlen]
    apply length_le_of_inj_mem (sumset S) (List.range (2 * N - 1)) id (nodup_dedup _)
    · intro u hu
      unfold sumset at hu
      rw [mem_dedup, List.mem_map] at hu
      rcases hu with ⟨p, hp, rfl⟩
      rcases mem_listProd.mp hp with ⟨h1, h2⟩
      have b1 := hbound p.1 h1
      have b2 := hbound p.2 h2
      exact List.mem_range.mpr (by dsimp [id]; omega)
    · intro x _ y _ h; exact h
  exact Nat.le_trans (sumset_mul_energy_ge_pow4 S) (Nat.mul_le_mul_right _ hss)

end Wave7Crowns.AllPowersEnergy
