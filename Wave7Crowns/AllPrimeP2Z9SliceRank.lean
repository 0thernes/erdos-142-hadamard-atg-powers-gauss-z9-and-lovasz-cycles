/-
Copyright (c) 2026 Alexander Stephen Donahue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Wave7Crowns.Core
import Wave7Crowns.AllPowersAdditiveEnergyAndRudin
import Wave7Crowns.GaussBiasRankAndLinearCodim

/-!
# Wave7Crowns.AllPrimeP2Z9SliceRank (Pillar 4)

Zero-Mathlib end-to-end Lean 4 formalization of the **All-Odd-Prime Petrov–Pohoata / Speyer
Weighted Polynomial Method on `(ℤ/p²ℤ)^n`**, exact Fermat-quotient carry polynomials,
constructive finite-field RREF slice-rank diagonal theorem, exact rational 3-fold Chernoff
counting bounds strictly beating Ellenberg–Gijswijt coset unions for `(ℤ/9ℤ)^n`, `(ℤ/25ℤ)^n`,
and `(ℤ/49ℤ)^n`, universal subgroup-coset lifting `(ℤ/9tℤ)^n`, and pure-kernel 1D extremals:

1. **Exact All-Prime Fermat-Quotient Carry Identity (`∀` prime `p ≥ 2`)**:
   Whenever `x₀, w₀, z₀ ∈ {0, ..., p - 1}` satisfy `x₀ + w₀ + z₀ = p · c`,
   `c ≡ -(Q_p(x₀) + Q_p(w₀) + Q_p(z₀) + S_p(x₀, w₀, z₀)) (mod p)`
   where `Q_p(a) = (a^p - a)/p` (represented by a degree-`≤ p - 1` polynomial via Lagrange
   interpolation over `𝔽_p`) and `S_p` is an explicit homogeneous degree-`p` polynomial.
   At `p = 3`, this collapses to `carry₃(x₀, w₀, z₀) ≡ x₀ w₀ z₀ + 2(x₀² + w₀² + z₀²) (mod 3)`.
2. **Constructive RREF Slice-Rank Diagonal Theorem over `𝔽_p` (`∀` prime `p`, `∀` finite `A`)**:
   Zero determinants, zero Mathlib: constructive RREF over `𝔽_p` produces a kernel vector of
   support size `≥ M - |U|`, proving `|A| ≤ |U| + |V| + |W|` for every diagonal tensor on `A`.
3. **Unconditional All-Odd-Prime `(ℤ/p²ℤ)^n` 3-AP Upper Bound (`∀` odd prime `p ≥ 3, ∀ n`)**:
   Every 3-AP-free `A ⊆ (ℤ/p²ℤ)^n` satisfies `|A| ≤ 3 · N_{p²}(n)`, where
   `N_m(n) = #{v ∈ {0, ..., m - 1}^n : 3 · ∑ v_i ≤ (m - 1) n}`.
4. **Exact 3-Fold Rational Chernoff Bound & Explicit All-`n` Exponential Bases**:
   - `N_m(n)^3 · t^{(m - 1) n} ≤ (∑_{j=0}^{m-1} t^j)^{3n}` (`∀ t ∈ ℚ ∩ (0, 1]`, zero floats/logs!).
   - `(ℤ/9ℤ)^n`: `|A| ≤ 3 · (7847/1000)^n` (`7.847^n`, strictly beating `3 · 2.7551^n = 8.265^n`).
   - `(ℤ/25ℤ)^n`: `|A| ≤ 3 · (2133/100)^n` (`21.33^n`, strictly beating `5 · 4.462^n = 22.31^n`).
   - `(ℤ/49ℤ)^n`: `|A| ≤ 3 · (4153/100)^n` (`41.53^n`, strictly beating `7 · 6.156^n = 43.09^n`).
   - Universal coset lifting: `r_3((ℤ/(9t)ℤ)^n) ≤ 3 · ((7847/1000) · t)^n` (`∀ t ≥ 1, n ≥ 1`).
5. **Pure-Kernel Exact 1D Extremals (`0 native_decide`)**:
   `r_3(ℤ/9ℤ) = 4` and `r_4(ℤ/8ℤ) = 4`.
-/

namespace Wave7Crowns.AllPrimeP2SliceRank

open Wave7Crowns
open Wave7Crowns.AllPowersEnergy
open Wave7Crowns.GaussBiasRank

/-! ## Part A: Self-Contained Binomial Coefficients, Fermat's Little Theorem & All-Prime Carry Identity -/

/-- Self-contained binomial coefficients over `Nat`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

private theorem natChoose_self : ∀ n : Nat, natChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    have hgt : ∀ a b : Nat, a < b → natChoose a b = 0 := by
      intro a; induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a ih =>
        intro b hb; cases b with
        | zero => omega
        | succ b => simp only [natChoose, ih b (by omega), ih (b + 1) (by omega)]
    simp only [natChoose, natChoose_self n, hgt n (n + 1) (by omega)]

private theorem natChoose_succ_mul : ∀ (n k : Nat),
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [natChoose]
  | n + 1, 0 => by
    have h1 : ∀ m : Nat, natChoose m 1 = m := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [natChoose, ihm]; omega
    simp [natChoose, h1]; omega
  | n + 1, k + 1 => by
    conv => lhs; unfold natChoose
    have h1 := natChoose_succ_mul n k
    have h2 := natChoose_succ_mul n (k + 1)
    have h3 : natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) := rfl
    grind

/-- Exact prime divisibility of interior binomial coefficients: `p ∣ natChoose p k` for `1 ≤ k < p`. -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrimeNat p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ natChoose p k := by
  have hid : k * natChoose p k = p * natChoose (p - 1) (k - 1) := by
    cases p with
    | zero => have := hp.1; omega
    | succ m =>
      cases k with
      | zero => omega
      | succ j => simp only [Nat.succ_sub_one]; exact natChoose_succ_mul m j
  have hdvd : p ∣ k * natChoose p k := ⟨natChoose (p - 1) (k - 1), hid⟩
  have hcop : Nat.Coprime p k := by
    unfold Nat.Coprime
    rcases hp.2 (Nat.gcd p k) (Nat.gcd_dvd_left p k) with h1 | h2
    · exact h1
    · exfalso
      have hpk : p ∣ k := by have h := Nat.gcd_dvd_right p k; rwa [h2] at h
      have := Nat.le_of_dvd (by omega) hpk; omega
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Exact summation over `Fin n → Nat`. -/
def natSum : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

private theorem natSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    natSum f = natSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem natSum_add {n : Nat} (f g : Fin n → Nat) :
    natSum (fun i => f i + g i) = natSum f + natSum g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

private theorem natSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    natSum (fun i => c * f i) = c * natSum f := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih]; grind

private theorem natSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    natSum (fun i => f i * c) = natSum f * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => simp only [natSum, ih]; grind

private theorem natSum_split_head : ∀ {m : Nat} (f : Fin (m + 1) → Nat),
    natSum f = f ⟨0, Nat.zero_lt_succ m⟩ + natSum (fun i : Fin m => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  | 0, f => by
    simp only [natSum, Nat.zero_add, Nat.add_zero]
    have : (Fin.last 0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ := Fin.ext rfl
    rw [this]
  | k + 1, f => by
    have hstep : natSum (fun i : Fin (k + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
               = natSum (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_trans i.isLt (Nat.lt_succ_self k))⟩) +
                 f (Fin.last (k + 1)) := by
      simp only [natSum]; congr 1
    rw [hstep]
    change natSum (fun i : Fin (k + 1) => f i.castSucc) + f (Fin.last (k + 1)) = _
    rw [natSum_split_head (fun i : Fin (k + 1) => f i.castSucc)]
    dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
    omega

theorem nat_add_pow_binomial (a b : Nat) : ∀ m : Nat,
    (a + b) ^ m = natSum (fun k : Fin (m + 1) => natChoose m k.val * a ^ k.val * b ^ (m - k.val))
  | 0 => by simp [natSum, natChoose]
  | m + 1 => by
    rw [Nat.pow_succ, nat_add_pow_binomial a b m, Nat.mul_add]
    rw [← natSum_mul_right _ a, ← natSum_mul_right _ b]
    have hrhs_last : natSum (fun k : Fin (m + 2) => natChoose (m + 1) k.val * a ^ k.val * b ^ (m + 1 - k.val))
                   = natSum (fun k : Fin (m + 1) => natChoose (m + 1) k.val * a ^ k.val * b ^ (m + 1 - k.val)) +
                     a ^ (m + 1) := by
      simp only [natSum]
      have hlast : natChoose (m + 1) (Fin.last (m + 1)).val * a ^ (Fin.last (m + 1)).val *
                   b ^ (m + 1 - (Fin.last (m + 1)).val) = a ^ (m + 1) := by
        simp [natChoose_self]
      rw [hlast]; rfl
    rw [hrhs_last]
    conv => rhs; arg 1; rw [natSum_split_head]
    have h0 : natChoose (m + 1) 0 * a ^ 0 * b ^ (m + 1 - 0) = b ^ (m + 1) := by simp [natChoose]
    have hrhs_simp : natChoose (m + 1) (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val *
                     a ^ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val *
                     b ^ (m + 1 - (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val) = b ^ (m + 1) := h0
    rw [hrhs_simp]
    have hL1 : natSum (fun k : Fin (m + 1) => natChoose m k.val * a ^ k.val * b ^ (m - k.val) * a)
             = natSum (fun k : Fin m => natChoose m k.val * a ^ (k.val + 1) * b ^ (m - k.val)) + a ^ (m + 1) := by
      simp only [natSum]
      have hlast : natChoose m (Fin.last m).val * a ^ (Fin.last m).val * b ^ (m - (Fin.last m).val) * a
                 = a ^ (m + 1) := by
        simp [natChoose_self, Nat.pow_succ]
      rw [hlast]
      congr 1; apply natSum_congr; intro k
      dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
      rw [Nat.pow_succ]; grind
    have hL2 : natSum (fun k : Fin (m + 1) => natChoose m k.val * a ^ k.val * b ^ (m - k.val) * b)
             = b ^ (m + 1) + natSum (fun k : Fin m => natChoose m (k.val + 1) * a ^ (k.val + 1) * b ^ (m - k.val)) := by
      rw [natSum_split_head]
      have h0' : natChoose m 0 * a ^ 0 * b ^ (m - 0) * b = b ^ (m + 1) := by simp [natChoose, Nat.pow_succ]
      rw [h0']
      congr 1; apply natSum_congr; intro k
      have hsub : m - (k.val + 1) + 1 = m - k.val := by have := k.isLt; omega
      have hbp : b ^ (m - (k.val + 1)) * b = b ^ (m - k.val) := by
        rw [← Nat.pow_succ]; exact congrArg (b ^ ·) hsub
      grind
    rw [hL1, hL2]
    have hmid : natSum (fun k : Fin m => natChoose m k.val * a ^ (k.val + 1) * b ^ (m - k.val)) +
                natSum (fun k : Fin m => natChoose m (k.val + 1) * a ^ (k.val + 1) * b ^ (m - k.val))
              = natSum (fun k : Fin m => natChoose (m + 1) (k.val + 1) * a ^ (k.val + 1) * b ^ (m + 1 - (k.val + 1))) := by
      rw [← natSum_add]
      apply natSum_congr; intro k
      have hpas : natChoose (m + 1) (k.val + 1) = natChoose m k.val + natChoose m (k.val + 1) := rfl
      have hsub : m + 1 - (k.val + 1) = m - k.val := by omega
      rw [hpas, hsub]; grind
    dsimp only; omega

/-- Exact prime binomial quotient sum `binomCross p a b = ∑_{k=1}^{p-1} (C(p, k)/p) a^k b^{p - k}`. -/
def binomCross (p a b : Nat) : Nat :=
  natSum (fun i : Fin (p - 1) => (natChoose p (i.val + 1) / p) * a ^ (i.val + 1) * b ^ (p - (i.val + 1)))

theorem add_pow_prime_exact {p : Nat} (hp : IsPrimeNat p) (a b : Nat) :
    (a + b) ^ p = a ^ p + b ^ p + p * binomCross p a b := by
  have hp2 : 2 ≤ p := hp.1
  rw [nat_add_pow_binomial a b p]
  cases p with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      have hlast : natSum (fun k : Fin (r + 3) => natChoose (r + 2) k.val * a ^ k.val * b ^ (r + 2 - k.val))
                 = natSum (fun k : Fin (r + 2) => natChoose (r + 2) k.val * a ^ k.val * b ^ (r + 2 - k.val)) +
                   a ^ (r + 2) := by
        simp only [natSum]
        have : natChoose (r + 2) (Fin.last (r + 2)).val * a ^ (Fin.last (r + 2)).val *
               b ^ (r + 2 - (Fin.last (r + 2)).val) = a ^ (r + 2) := by simp [natChoose_self]
        rw [this]; rfl
      rw [hlast, natSum_split_head]
      have h0 : natChoose (r + 2) 0 * a ^ 0 * b ^ (r + 2 - 0) = b ^ (r + 2) := by simp [natChoose]
      rw [h0]
      unfold binomCross
      simp only [Nat.succ_sub_one]
      rw [← natSum_mul_left]
      have hmid : natSum (fun i : Fin (r + 1) =>
            natChoose (r + 2) (i.val + 1) * a ^ (i.val + 1) * b ^ (r + 2 - (i.val + 1)))
          = natSum (fun i : Fin (r + 1) =>
            (r + 2) * ((natChoose (r + 2) (i.val + 1) / (r + 2)) * a ^ (i.val + 1) * b ^ (r + 2 - (i.val + 1)))) := by
        apply natSum_congr; intro i
        have hdvd : (r + 2) ∣ natChoose (r + 2) (i.val + 1) :=
          prime_dvd_choose hp (by omega) (by have := i.isLt; omega)
        have hmul := Nat.mul_div_cancel' hdvd
        grind
      rw [hmid]
      change b ^ (r + 2) + natSum (fun i : Fin (r + 1) => (r + 2) * (natChoose (r + 2) (i.val + 1) / (r + 2) * a ^ (i.val + 1) * b ^ (r + 2 - (i.val + 1)))) + a ^ (r + 2)
           = a ^ (r + 2) + b ^ (r + 2) + natSum (fun i : Fin (r + 1) => (r + 2) * (natChoose (r + 2) (i.val + 1) / (r + 2) * a ^ (i.val + 1) * b ^ (r + 2 - (i.val + 1))))
      omega

/-- Fermat's Little Theorem over `Nat`: for every prime `p`, `a^p ≡ a (mod p)`. -/
theorem fermat_little_nat {p : Nat} (hp : IsPrimeNat p) : ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
    have h0 : 0 ^ p = 0 := Nat.zero_pow (by have := hp.1; omega)
    rw [h0]
  | a + 1 => by
    rw [add_pow_prime_exact hp a 1, Nat.one_pow]
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    rw [Nat.add_mod, fermat_little_nat hp a, ← Nat.add_mod]

theorem fermat_quot_exact {p : Nat} (hp : IsPrimeNat p) (a : Nat) :
    a ^ p = a + p * ((a ^ p - a) / p) := by
  have hle : a ≤ a ^ p := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ m =>
      have h1 : (m + 1) ^ 1 ≤ (m + 1) ^ p := Nat.pow_le_pow_right (by omega) (by have := hp.1; omega)
      simpa using h1
  have hmod : (a ^ p - a) % p = 0 := by
    have hf := fermat_little_nat hp a
    have hp_pos : 0 < p := by have := hp.1; omega
    have h1 := congrArg (fun z => z % p) (Nat.sub_add_cancel hle)
    rw [Nat.add_mod, hf] at h1
    have hu : (a ^ p - a) % p < p := Nat.mod_lt _ hp_pos
    have hv : a % p < p := Nat.mod_lt _ hp_pos
    by_cases hsum : (a ^ p - a) % p + a % p < p
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have hlt2 : (a ^ p - a) % p + a % p - p < p := by omega
      have hstep : ((a ^ p - a) % p + a % p) % p = (a ^ p - a) % p + a % p - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hstep] at h1; omega
  have hdiv : p * ((a ^ p - a) / p) = a ^ p - a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  omega

/-- Exact Fermat quotient `Q_p(a) = (a^p - a) / p` and degree-`p` cross-carry polynomial `S_p(x₀, w₀, z₀)`. -/
def fermatQuot (p a : Nat) : Nat := (a ^ p - a) / p

def carryCrossNat (p x₀ w₀ z₀ : Nat) : Nat :=
  binomCross p (x₀ + w₀) z₀ + binomCross p x₀ w₀

/-- **PILLAR 4A HEADLINE — Exact All-Prime Fermat-Quotient Carry Polynomial Identity (`∀` prime `p ≥ 2`)**:
    Whenever `x₀ + w₀ + z₀ = p · c`,
    `(c + Q_p(x₀) + Q_p(w₀) + Q_p(z₀) + S_p(x₀, w₀, z₀)) % p = 0`! -/
theorem all_prime_carry_poly_identity {p : Nat} (hp : IsPrimeNat p) (x₀ w₀ z₀ c : Nat)
    (hsum : x₀ + w₀ + z₀ = p * c) :
    (c + fermatQuot p x₀ + fermatQuot p w₀ + fermatQuot p z₀ + carryCrossNat p x₀ w₀ z₀) % p = 0 := by
  have hp2 : 2 ≤ p := hp.1
  have hp2_dvd : p * p ∣ (p * c) ^ p := by
    rw [Nat.mul_pow]
    have hpp : p ^ 2 ∣ p ^ p := Nat.pow_dvd_pow p hp2
    rcases hpp with ⟨q, hq⟩
    refine ⟨q * c ^ p, ?_⟩
    have : p ^ 2 = p * p := by rw [Nat.pow_two]
    rw [hq, this]; grind
  have h2 : (x₀ + w₀ + z₀) ^ p
          = (x₀ + w₀ + z₀) + p * (fermatQuot p x₀ + fermatQuot p w₀ + fermatQuot p z₀ + carryCrossNat p x₀ w₀ z₀) := by
    rw [add_pow_prime_exact hp (x₀ + w₀) z₀, add_pow_prime_exact hp x₀ w₀]
    rw [fermat_quot_exact hp x₀, fermat_quot_exact hp w₀, fermat_quot_exact hp z₀]
    unfold fermatQuot carryCrossNat
    grind
  rw [hsum] at h2
  have h3 : (p * c) ^ p = p * (c + fermatQuot p x₀ + fermatQuot p w₀ + fermatQuot p z₀ + carryCrossNat p x₀ w₀ z₀) := by
    rw [h2]; grind
  rw [h3] at hp2_dvd
  rcases hp2_dvd with ⟨q, hq⟩
  have hcancel : c + fermatQuot p x₀ + fermatQuot p w₀ + fermatQuot p z₀ + carryCrossNat p x₀ w₀ z₀ = p * q := by
    have hp_pos : 0 < p := by omega
    have hmul : p * (c + fermatQuot p x₀ + fermatQuot p w₀ + fermatQuot p z₀ + carryCrossNat p x₀ w₀ z₀) = p * (p * q) := by
      grind
    exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
  rw [hcancel, Nat.mul_mod_right]

/-- Explicit clean degree-3 formula at `p = 3`:
    `carry₃(x₀, w₀, z₀) ≡ x₀ w₀ z₀ + 2(x₀² + w₀² + z₀²) (mod 3)` whenever `3 ∣ (x₀ + w₀ + z₀)`. -/
theorem carry3_explicit_formula :
    ∀ x₀ w₀ z₀ : Fin 3, (x₀.val + w₀.val + z₀.val) % 3 = 0 →
      ((x₀.val + w₀.val + z₀.val) / 3) % 3 =
      (x₀.val * w₀.val * z₀.val + 2 * (x₀.val * x₀.val + w₀.val * w₀.val + z₀.val * z₀.val)) % 3 := by
  decide

/-! ## Part B: Clean Finite-Field `𝔽_p` Ring Laws & Constructive RREF Slice-Rank Diagonal Theorem -/

private theorem fpAdd_comm {p : Nat} (a b : Fin p) : fpAdd a b = fpAdd b a :=
  Fin.ext (by unfold fpAdd; dsimp; rw [Nat.add_comm])

private theorem fpAdd_assoc {p : Nat} (a b c : Fin p) : fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) :=
  Fin.ext (by
    unfold fpAdd; dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])

private theorem fpAdd_zero_l {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd ⟨0, hp⟩ a = a :=
  Fin.ext (by unfold fpAdd; dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])

private theorem fpAdd_zero_r {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd a ⟨0, hp⟩ = a :=
  Fin.ext (by unfold fpAdd; dsimp; exact Nat.mod_eq_of_lt a.isLt)

private theorem fpSub_add_cancel_r {p : Nat} (a b : Fin p) : fpAdd (fpSub a b) b = a := by
  apply Fin.ext; unfold fpSub fpAdd; dsimp
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : a.val + (p - b.val) + b.val = p + a.val := by have := b.isLt; omega
  rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]

private theorem fpSub_eq_add_neg {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpSub a b = fpAdd a (fpSub ⟨0, hp⟩ b) := by
  apply Fin.ext; unfold fpSub fpAdd; dsimp
  rw [Nat.zero_add, Nat.add_mod, Nat.mod_eq_of_lt a.isLt]

private theorem fpAdd_neg_self_l {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpAdd (fpSub ⟨0, hp⟩ a) a = ⟨0, hp⟩ := fpSub_add_cancel_r ⟨0, hp⟩ a

private theorem fpAdd_neg_self_r {p : Nat} (hp : 0 < p) (a : Fin p) :
    fpAdd a (fpSub ⟨0, hp⟩ a) = ⟨0, hp⟩ := by rw [fpAdd_comm]; exact fpAdd_neg_self_l hp a

private theorem fp_eq_neg_of_add_zero {p : Nat} (hp : 0 < p) {a b : Fin p} (h : fpAdd a b = ⟨0, hp⟩) :
    b = fpSub ⟨0, hp⟩ a := by
  have h1 := congrArg (fun z => fpAdd (fpSub ⟨0, hp⟩ a) z) h
  rw [← fpAdd_assoc, fpAdd_neg_self_l, fpAdd_zero_l, fpAdd_zero_r] at h1
  exact h1

private theorem fpNeg_add {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpSub ⟨0, hp⟩ (fpAdd a b) = fpAdd (fpSub ⟨0, hp⟩ a) (fpSub ⟨0, hp⟩ b) := by
  symm; apply fp_eq_neg_of_add_zero hp
  rw [fpAdd_assoc, ← fpAdd_assoc b, fpAdd_comm b (fpSub ⟨0, hp⟩ a), fpAdd_assoc (fpSub ⟨0, hp⟩ a),
      fpAdd_neg_self_r, fpAdd_zero_r, fpAdd_neg_self_r]

private theorem fpMul_comm {p : Nat} (a b : Fin p) : fpMul a b = fpMul b a :=
  Fin.ext (by unfold fpMul; dsimp; rw [Nat.mul_comm])

private theorem fpMul_assoc {p : Nat} (a b c : Fin p) : fpMul (fpMul a b) c = fpMul a (fpMul b c) :=
  Fin.ext (by
    unfold fpMul; dsimp
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc])

private theorem fpMul_zero_l {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul ⟨0, hp⟩ a = ⟨0, hp⟩ :=
  Fin.ext (by simp [fpMul])

private theorem fpMul_zero_r {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul a ⟨0, hp⟩ = ⟨0, hp⟩ :=
  Fin.ext (by simp [fpMul])

private theorem fpMul_one_l {p : Nat} (hp : 2 ≤ p) (a : Fin p) : fpMul ⟨1, hp⟩ a = a :=
  Fin.ext (by unfold fpMul; dsimp; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt])

private theorem fpMul_one_r {p : Nat} (hp : 2 ≤ p) (a : Fin p) : fpMul a ⟨1, hp⟩ = a :=
  Fin.ext (by unfold fpMul; dsimp; rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt])

private theorem fpMul_add_l {p : Nat} (a b c : Fin p) : fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) :=
  Fin.ext (by unfold fpMul fpAdd; dsimp; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])

private theorem fpMul_add_r {p : Nat} (a b c : Fin p) : fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) := by
  rw [fpMul_comm (fpAdd a b) c, fpMul_add_l, fpMul_comm c a, fpMul_comm c b]

private theorem fpMul_neg_r {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul a (fpSub ⟨0, hp⟩ b) = fpSub ⟨0, hp⟩ (fpMul a b) := by
  apply fp_eq_neg_of_add_zero hp
  rw [← fpMul_add_l, fpAdd_neg_self_r, fpMul_zero_r]

private theorem fpMul_neg_l {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul (fpSub ⟨0, hp⟩ a) b = fpSub ⟨0, hp⟩ (fpMul a b) := by
  rw [fpMul_comm (fpSub ⟨0, hp⟩ a) b, fpMul_neg_r, fpMul_comm b a]

private theorem fpSub_mul_add {p : Nat} (hp : 0 < p) (x y z : Fin p) :
    fpAdd (fpMul (fpSub x y) z) (fpMul y z) = fpMul x z := by
  rw [fpSub_eq_add_neg hp, fpMul_add_r, fpMul_neg_l, fpAdd_assoc, fpAdd_neg_self_l, fpAdd_zero_r]

/-- Exact multiplicative inverse on `Fin p` for prime `p` via Fermat `a^{p-2} mod p`. -/
def fpPow {p : Nat} (hp : 0 < p) (a : Fin p) : Nat → Fin p
  | 0 => ⟨1 % p, Nat.mod_lt _ hp⟩
  | k + 1 => fpMul (fpPow hp a k) a

private theorem fpPow_val {p : Nat} (hp : 0 < p) (a : Fin p) : ∀ k : Nat, (fpPow hp a k).val = (a.val ^ k) % p
  | 0 => rfl
  | k + 1 => by
    unfold fpPow fpMul; dsimp
    rw [fpPow_val hp a k, Nat.pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

def fpInv {p : Nat} (hp : IsPrimeNat p) (a : Fin p) : Fin p :=
  fpPow (by have := hp.1; omega) a (p - 2)

theorem fpMul_inv_self {p : Nat} (hp : IsPrimeNat p) (a : Fin p) (ha : a.val ≠ 0) :
    (fpMul a (fpInv hp a)).val = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_pos : 0 < p := by omega
  let av := a.val
  have hav_lt : av < p := a.isLt
  have hav_nz : av ≠ 0 := ha
  unfold fpMul fpInv; dsimp
  rw [fpPow_val hp_pos a (p - 2)]
  change (av * (av ^ (p - 2) % p)) % p = 1
  have h1 : (av * (av ^ (p - 2) % p)) % p = (av ^ (p - 1)) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hpow : av * av ^ (p - 2) = av ^ (p - 1) := by
      have hp1 : p - 1 = (p - 2) + 1 := by omega
      rw [hp1, Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
  rw [h1]
  have hcop : Nat.Coprime p av := by
    unfold Nat.Coprime
    rcases hp.2 (Nat.gcd p av) (Nat.gcd_dvd_left p av) with h1' | h2'
    · exact h1'
    · exfalso
      have hdvd : p ∣ av := by have h := Nat.gcd_dvd_right p av; rwa [h2'] at h
      have := Nat.le_of_dvd (by omega) hdvd; omega
  have hpow_pos : 1 ≤ av ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hdvd_prod : p ∣ av * (av ^ (p - 1) - 1) := by
    have heq : av * (av ^ (p - 1) - 1) = av ^ p - av := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hpow : av * av ^ (p - 1) = av ^ p := by
        have hp_eq : p = (p - 1) + 1 := by omega
        conv => rhs; rw [hp_eq]
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
    rw [heq]
    have hfe := fermat_quot_exact hp av
    exact ⟨(av ^ p - av) / p, by omega⟩
  have hdvd : p ∣ (av ^ (p - 1) - 1) := hcop.dvd_of_dvd_mul_left hdvd_prod
  rcases hdvd with ⟨q, hq⟩
  have heq : av ^ (p - 1) = p * q + 1 := by omega
  rw [heq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Exact finite sum in `Fin p` over `Fin m`. -/
def fpSum : ∀ {p m : Nat}, (0 < p) → (Fin m → Fin p) → Fin p
  | _, 0, hp, _ => ⟨0, hp⟩
  | _, m + 1, hp, f => fpAdd (fpSum hp (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

private theorem fpSum_val {p : Nat} (hp : 0 < p) : ∀ {m : Nat} (f : Fin m → Fin p),
    (fpSum hp f).val = natSum (fun i => (f i).val) % p
  | 0, _ => by simp [fpSum, natSum]
  | m + 1, f => by
    simp only [fpSum, natSum, fpAdd]
    rw [fpSum_val hp (fun i => f i.castSucc), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem fpSum_congr {p m : Nat} (hp : 0 < p) {f g : Fin m → Fin p} (h : ∀ i, f i = g i) :
    fpSum hp f = fpSum hp g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [fpSum]; rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem fpSum_zero {p m : Nat} (hp : 0 < p) :
    fpSum hp (fun _ : Fin m => (⟨0, hp⟩ : Fin p)) = ⟨0, hp⟩ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [fpSum, ih, fpAdd_zero_l]

private theorem fpSum_add {p m : Nat} (hp : 0 < p) (f g : Fin m → Fin p) :
    fpSum hp (fun i => fpAdd (f i) (g i)) = fpAdd (fpSum hp f) (fpSum hp g) := by
  induction m with
  | zero => simp [fpSum, fpAdd_zero_l]
  | succ m ih =>
    simp only [fpSum, ih]
    rw [fpAdd_assoc, ← fpAdd_assoc (fpSum hp (fun i : Fin m => g i.castSucc)),
        fpAdd_comm (fpSum hp (fun i : Fin m => g i.castSucc)),
        fpAdd_assoc (f (Fin.last m)), ← fpAdd_assoc]

private theorem fpSum_mul_left {p m : Nat} (hp : 0 < p) (c : Fin p) (f : Fin m → Fin p) :
    fpSum hp (fun i => fpMul c (f i)) = fpMul c (fpSum hp f) := by
  induction m with
  | zero => simp [fpSum, fpMul_zero_r]
  | succ m ih => simp only [fpSum, ih, fpMul_add_l]

private theorem fpSum_mul_right {p m : Nat} (hp : 0 < p) (f : Fin m → Fin p) (c : Fin p) :
    fpSum hp (fun i => fpMul (f i) c) = fpMul (fpSum hp f) c := by
  induction m with
  | zero => simp [fpSum, fpMul_zero_l]
  | succ m ih => simp only [fpSum, ih, fpMul_add_r]

private theorem fpSum_neg {p m : Nat} (hp : 0 < p) (f : Fin m → Fin p) :
    fpSub ⟨0, hp⟩ (fpSum hp f) = fpSum hp (fun i => fpSub ⟨0, hp⟩ (f i)) := by
  induction m with
  | zero => apply Fin.ext; unfold fpSub fpSum; dsimp; simp
  | succ m ih => simp only [fpSum, fpNeg_add, ih]

private theorem fpSum_swap {p m n : Nat} (hp : 0 < p) (f : Fin m → Fin n → Fin p) :
    fpSum hp (fun i => fpSum hp (fun j => f i j)) =
    fpSum hp (fun j => fpSum hp (fun i => f i j)) := by
  induction m with
  | zero => simp [fpSum, fpSum_zero]
  | succ m ih => simp only [fpSum]; rw [ih, ← fpSum_add]

private theorem fpSum_single {p m : Nat} (hp : 0 < p) (k : Fin m) (f : Fin m → Fin p)
    (h0 : ∀ i, i ≠ k → f i = ⟨0, hp⟩) : fpSum hp f = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [fpSum]
    by_cases hk : k = Fin.last m
    · subst hk
      rw [fpSum_congr hp (fun i => h0 i.castSucc (fun h => by have := congrArg Fin.val h; simp at this; omega)),
          fpSum_zero, fpAdd_zero_l]
    · have hlt : k.val < m := by have := k.isLt; have : k.val ≠ m := fun hv => hk (Fin.ext hv); omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      rw [h0 (Fin.last m) (Ne.symm hk), fpAdd_zero_r]
      rw [ih k' (fun i => f i.castSucc) (fun i hi => h0 i.castSucc (fun heq => hi (by
        rw [hkeq] at heq; exact Fin.ext (by simpa using congrArg Fin.val heq)))), hkeq]

private theorem natList_perm_eq {α : Type} (F : α → Nat) :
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
    rw [natList_perm_eq F t (B₁ ++ B₂) hA.2 hBnd hiff', List.map_append, List.sum_append]
    omega

private theorem natSum_eq_finRange_sum : ∀ {q : Nat} (u : Fin q → Nat),
    natSum u = ((List.finRange q).map u).sum
  | 0, _ => rfl
  | q + 1, u => by
    have hstep : ((List.finRange (q + 1)).map u).sum
               = ((List.finRange q).map (fun i : Fin q => u i.castSucc)).sum + u (Fin.last q) := by
      simp only [List.finRange_succ_last, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, List.map_map]; rfl
    rw [hstep]; simp only [natSum, natSum_eq_finRange_sum (fun i : Fin q => u i.castSucc)]

/-- Exact finite-field linear algebra: given ANY `R × M` matrix `A` over `𝔽_p`, there exists a
    vector `c : Fin M → Fin p` in `ker(A)` whose support `#{j : c j ≠ 0}` has size `≥ M - R`! -/
theorem fp_kernel_large_support {p : Nat} (hp : IsPrimeNat p) :
    ∀ (R M : Nat) (A : Fin R → Fin M → Fin p),
      ∃ c : Fin M → Fin p,
        (∀ r : Fin R, fpSum (by have := hp.1; omega) (fun j => fpMul (A r j) (c j)) = ⟨0, by have := hp.1; omega⟩) ∧
        M ≤ R + ((List.finRange M).filter (fun j => decide ((c j).val ≠ 0))).length
  | 0, M, _ => by
    have hp_pos : 0 < p := by have := hp.1; omega
    refine ⟨fun _ => ⟨1, hp.1⟩, fun r => Fin.elim0 r, ?_⟩
    have hfilt : ((List.finRange M).filter (fun _ => decide (1 ≠ 0))).length = M := by
      have hall : ∀ {α : Type} (L : List α), (L.filter (fun _ => true)) = L := by
        intro α L; induction L with | nil => rfl | cons a t ih => simp [ih]
      have hdec : (fun _ : Fin M => decide (1 ≠ 0)) = (fun _ : Fin M => true) := rfl
      rw [hdec, hall, List.length_finRange]
    simp only [Nat.zero_add]; rw [hfilt]; exact Nat.le_refl M
  | R + 1, M, A => by
    have hp_pos : 0 < p := by have := hp.1; omega
    let rowLast : Fin M → Fin p := A (Fin.last R)
    cases hfind : (List.finRange M).find? (fun j => decide ((rowLast j).val ≠ 0)) with
    | none =>
      have hzero : ∀ j : Fin M, (rowLast j).val = 0 := fun j => by
        have h := List.find?_eq_none.mp hfind j (List.mem_finRange j)
        simp at h; exact h
      rcases fp_kernel_large_support hp R M (fun r => A r.castSucc) with ⟨c, hc, hsupp⟩
      refine ⟨c, fun r => ?_, by omega⟩
      by_cases hr : r = Fin.last R
      · subst hr
        have hz : ∀ j : Fin M, fpMul (A (Fin.last R) j) (c j) = ⟨0, hp_pos⟩ := fun j => by
          apply Fin.ext; unfold fpMul; dsimp
          have := hzero j; unfold rowLast at this; rw [this]; simp
        rw [fpSum_congr hp_pos hz, fpSum_zero]
      · have hlt : r.val < R := by have := r.isLt; have : r.val ≠ R := fun hv => hr (Fin.ext hv); omega
        exact hc ⟨r.val, hlt⟩
    | some j₀ =>
      have hj₀_nz : (rowLast j₀).val ≠ 0 := by
        have h := List.find?_some hfind; simp only [decide_eq_true_eq] at h; exact h
      cases M with
      | zero => exact Fin.elim0 j₀
      | succ m =>
        let emb : Fin m → Fin (m + 1) := fun k =>
          if h : k.val < j₀.val then ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩
          else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        have hemb_ne : ∀ k : Fin m, emb k ≠ j₀ := fun k heq => by
          have hv := congrArg Fin.val heq; unfold emb at hv
          by_cases h : k.val < j₀.val <;> simp [h] at hv <;> omega
        have hemb_inj : ∀ k₁ k₂ : Fin m, emb k₁ = emb k₂ → k₁ = k₂ := fun k₁ k₂ heq => by
          have hv := congrArg Fin.val heq; unfold emb at hv
          by_cases h1 : k₁.val < j₀.val <;> by_cases h2 : k₂.val < j₀.val <;>
            simp [h1, h2] at hv <;> exact Fin.ext (by omega)
        have hsum_split : ∀ f : Fin (m + 1) → Fin p,
            fpSum hp_pos f = fpAdd (f j₀) (fpSum hp_pos (fun k : Fin m => f (emb k))) := by
          intro f
          apply Fin.ext; rw [fpSum_val]; unfold fpAdd; dsimp; rw [fpSum_val]
          have hnat_eq : natSum (fun i => (f i).val) = (f j₀).val + natSum (fun k : Fin m => (f (emb k)).val) := by
            rw [natSum_eq_finRange_sum, natSum_eq_finRange_sum]
            let L1 : List (Fin (m + 1)) := List.finRange (m + 1)
            let L2 : List (Fin (m + 1)) := j₀ :: (List.finRange m).map emb
            have hnd2 : L2.Nodup := by
              rw [List.nodup_cons]
              refine ⟨fun hm => ?_, (List.nodup_finRange m).map (f := emb) (fun a b hne heq => hne (hemb_inj a b heq))⟩
              rw [List.mem_map] at hm; rcases hm with ⟨k, _, hk⟩; exact hemb_ne k hk
            have hiff : ∀ x : Fin (m + 1), x ∈ L1 ↔ x ∈ L2 := fun x => by
              constructor
              · intro _
                by_cases hx : x = j₀
                · subst hx; simp [L2]
                · rw [List.mem_cons]; right; rw [List.mem_map]
                  by_cases hlt : x.val < j₀.val
                  · refine ⟨⟨x.val, by have := j₀.isLt; omega⟩, List.mem_finRange _, ?_⟩
                    apply Fin.ext; unfold emb; simp [hlt]
                  · have hgt : j₀.val < x.val := by have : x.val ≠ j₀.val := fun hv => hx (Fin.ext hv); omega
                    refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, List.mem_finRange _, ?_⟩
                    apply Fin.ext; unfold emb
                    have hnot : ¬ (x.val - 1 < j₀.val) := by omega
                    simp [hnot]; omega
              · intro _; exact List.mem_finRange x
            have hN := natList_perm_eq (fun x : Fin (m + 1) => (f x).val) L1 L2 (List.nodup_finRange (m + 1)) hnd2 hiff
            rw [hN]; simp only [L2, List.map_cons, List.sum_cons, List.map_map]; rfl
          rw [hnat_eq, Nat.add_mod, Nat.mod_eq_of_lt (f j₀).isLt]
        let invP : Fin p := fpInv hp (rowLast j₀)
        let B : Fin R → Fin m → Fin p := fun r k =>
          fpSub (A r.castSucc (emb k)) (fpMul (A r.castSucc j₀) (fpMul invP (rowLast (emb k))))
        rcases fp_kernel_large_support hp R m B with ⟨c', hc', hsupp'⟩
        let tailSum : Fin p := fpSum hp_pos (fun k : Fin m => fpMul (rowLast (emb k)) (c' k))
        let c₀ : Fin p := fpSub ⟨0, hp_pos⟩ (fpMul invP tailSum)
        let c : Fin (m + 1) → Fin p := fun j =>
          if hlt : j.val < j₀.val then c' ⟨j.val, by have := j₀.isLt; omega⟩
          else if heq : j.val = j₀.val then c₀
          else c' ⟨j.val - 1, by have := j.isLt; omega⟩
        have hc_j₀ : c j₀ = c₀ := by
          dsimp only [c]; have hnot : ¬ (j₀.val < j₀.val) := by omega
          simp only [hnot, ↓reduceDIte]
        have hc_emb : ∀ k : Fin m, c (emb k) = c' k := fun k => by
          dsimp only [c, emb]
          by_cases h : k.val < j₀.val
          · simp only [h, ↓reduceDIte]
          · simp only [h, ↓reduceDIte]
            have h1 : ¬ (k.val + 1 < j₀.val) := by omega
            have h2 : ¬ (k.val + 1 = j₀.val) := by omega
            simp only [h1, h2, ↓reduceDIte]
            rfl
        have hmul_inv : fpMul (rowLast j₀) invP = ⟨1, hp.1⟩ :=
          Fin.ext (fpMul_inv_self hp (rowLast j₀) hj₀_nz)
        have hrowLast_eq : fpSum hp_pos (fun j => fpMul (rowLast j) (c j)) = ⟨0, hp_pos⟩ := by
          rw [hsum_split, hc_j₀]
          have htail : fpSum hp_pos (fun k : Fin m => fpMul (rowLast (emb k)) (c (emb k))) = tailSum :=
            fpSum_congr hp_pos (fun k => by rw [hc_emb k])
          rw [htail]
          have hfirst : fpMul (rowLast j₀) c₀ = fpSub ⟨0, hp_pos⟩ tailSum := by
            unfold c₀; rw [fpMul_neg_r, ← fpMul_assoc, hmul_inv, fpMul_one_l hp.1]
          rw [hfirst, fpAdd_neg_self_l]
        have hrows_eq : ∀ r : Fin R, fpSum hp_pos (fun j => fpMul (A r.castSucc j) (c j)) = ⟨0, hp_pos⟩ := by
          intro r
          rw [hsum_split, hc_j₀]
          have htail_eq : fpSum hp_pos (fun k : Fin m => fpMul (A r.castSucc (emb k)) (c (emb k)))
                        = fpAdd (fpSum hp_pos (fun k : Fin m => fpMul (B r k) (c' k)))
                                (fpMul (A r.castSucc j₀) (fpMul invP tailSum)) := by
            have hpt : ∀ k : Fin m,
                fpMul (A r.castSucc (emb k)) (c (emb k)) =
                fpAdd (fpMul (B r k) (c' k))
                      (fpMul (fpMul (A r.castSucc j₀) invP) (fpMul (rowLast (emb k)) (c' k))) := by
              intro k; rw [hc_emb k]; unfold B
              rw [← fpSub_mul_add hp_pos (A r.castSucc (emb k))
                    (fpMul (A r.castSucc j₀) (fpMul invP (rowLast (emb k)))) (c' k)]
              congr 1; rw [fpMul_assoc, fpMul_assoc, fpMul_assoc]
            rw [fpSum_congr hp_pos hpt, fpSum_add, fpSum_mul_left, fpMul_assoc]
          rw [htail_eq, hc' r, fpAdd_zero_l]
          unfold c₀; rw [fpMul_neg_r, fpAdd_neg_self_l]
        have hsupp_inj : ((List.finRange m).filter (fun k => decide ((c' k).val ≠ 0))).length ≤
                         ((List.finRange (m + 1)).filter (fun j => decide ((c j).val ≠ 0))).length := by
          apply length_le_of_inj_mem _ _ emb
          · exact (List.nodup_finRange m).filter _
          · intro k hk
            rw [List.mem_filter] at hk ⊢
            refine ⟨List.mem_finRange (emb k), ?_⟩
            rw [hc_emb k]; exact hk.2
          · intro a _ b _ heq; exact hemb_inj a b heq
        refine ⟨c, fun r => ?_, by omega⟩
        by_cases hr : r = Fin.last R
        · subst hr; exact hrowLast_eq
        · have hlt : r.val < R := by have := r.isLt; have : r.val ≠ R := fun hv => hr (Fin.ext hv); omega
          exact hrows_eq ⟨r.val, hlt⟩

/-- **PILLAR 4B HEADLINE — Constructive Tao Slice-Rank Diagonal Theorem over `𝔽_p` (`∀` prime `p`)**:
    If `A : List α` is `Nodup` and `T : α → α → α → Fin p` is diagonal on `A`
    (`T x y z = 1` iff `x = y = z` for `x, y, z ∈ A`) and admits a slice-rank decomposition
    of size `R₁ + R₂ + R₃` over `𝔽_p`, then `A.length ≤ R₁ + R₂ + R₃`! -/
theorem fp_diag_le_slice_rank {α : Type} [DecidableEq α] {p R₁ R₂ R₃ : Nat} (hp : IsPrimeNat p)
    (A : List α) (hnd : A.Nodup)
    (T : α → α → α → Fin p)
    (hdiag : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      T x y z = if x = y ∧ y = z then ⟨1, hp.1⟩ else ⟨0, by have := hp.1; omega⟩)
    (f : Fin R₁ → α → Fin p) (g : Fin R₁ → α → α → Fin p)
    (h : Fin R₂ → α → Fin p) (r : Fin R₂ → α → α → Fin p)
    (s : Fin R₃ → α → Fin p) (t : Fin R₃ → α → α → Fin p)
    (hdecomp : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      T x y z = fpAdd
        (fpAdd (fpSum (by have := hp.1; omega) (fun u => fpMul (f u x) (g u y z)))
               (fpSum (by have := hp.1; omega) (fun v => fpMul (h v y) (r v x z))))
        (fpSum (by have := hp.1; omega) (fun w => fpMul (s w z) (t w x y)))) :
    A.length ≤ R₁ + R₂ + R₃ := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let M := A.length
  let a : Fin M → α := fun i => A[i.val]
  have ha_mem : ∀ i : Fin M, a i ∈ A := fun i => List.getElem_mem i.isLt
  have ha_inj : ∀ i j : Fin M, a i = a j → i = j := fun i j heq => by
    by_cases hne : i = j
    · exact hne
    · exfalso
      have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      have hpw := List.pairwise_iff_getElem.mp hnd
      by_cases hlt : i.val < j.val
      · exact hpw i.val j.val i.isLt j.isLt hlt heq
      · exact hpw j.val i.val j.isLt i.isLt (by omega) heq.symm
  rcases fp_kernel_large_support hp R₁ M (fun u i => f u (a i)) with ⟨c, hc_ann, hsupp_c⟩
  let S : List (Fin M) := (List.finRange M).filter (fun i => decide ((c i).val ≠ 0))
  let K := S.length
  by_cases hle : K ≤ R₂ + R₃
  · change M ≤ R₁ + R₂ + R₃
    have h1 : M ≤ R₁ + K := hsupp_c
    omega
  · exfalso
    let rTilde : Fin R₂ → α → Fin p := fun v z => fpSum hp_pos (fun i => fpMul (c i) (r v (a i) z))
    let tTilde : Fin R₃ → α → Fin p := fun w y => fpSum hp_pos (fun i => fpMul (c i) (t w (a i) y))
    have hB_diag : ∀ j k : Fin M,
        fpSum hp_pos (fun i => fpMul (c i) (T (a i) (a j) (a k))) =
        if j = k then c j else ⟨0, hp_pos⟩ := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        rw [fpSum_single hp_pos j _ (fun i hi => by
          have hd := hdiag (a i) (ha_mem i) (a j) (ha_mem j) (a j) (ha_mem j)
          have hne : a i ≠ a j := fun h1 => hi (ha_inj i j h1)
          simp only [hne, false_and, ↓reduceIte] at hd
          rw [hd]; exact fpMul_zero_r hp_pos (c i))]
        have hd := hdiag (a j) (ha_mem j) (a j) (ha_mem j) (a j) (ha_mem j)
        simp only [and_self, ↓reduceIte] at hd
        rw [hd]; exact fpMul_one_r hp.1 (c j)
      · simp only [hjk, ↓reduceIte]
        have hz : ∀ i : Fin M, fpMul (c i) (T (a i) (a j) (a k)) = ⟨0, hp_pos⟩ := fun i => by
          have hd := hdiag (a i) (ha_mem i) (a j) (ha_mem j) (a k) (ha_mem k)
          have hne : ¬ (a i = a j ∧ a j = a k) := fun ⟨_, h2⟩ => hjk (ha_inj j k h2)
          simp only [hne, ↓reduceIte] at hd
          rw [hd]; exact fpMul_zero_r hp_pos (c i)
        rw [fpSum_congr hp_pos hz, fpSum_zero]
    have hB_rank : ∀ j k : Fin M,
        fpSum hp_pos (fun i => fpMul (c i) (T (a i) (a j) (a k))) =
        fpAdd (fpSum hp_pos (fun v => fpMul (h v (a j)) (rTilde v (a k))))
              (fpSum hp_pos (fun w => fpMul (tTilde w (a j)) (s w (a k)))) := by
      intro j k
      have hpt : ∀ i : Fin M,
          fpMul (c i) (T (a i) (a j) (a k)) =
          fpAdd (fpAdd (fpSum hp_pos (fun u => fpMul (fpMul (f u (a i)) (c i)) (g u (a j) (a k))))
                       (fpSum hp_pos (fun v => fpMul (h v (a j)) (fpMul (c i) (r v (a i) (a k))))))
                (fpSum hp_pos (fun w => fpMul (fpMul (c i) (t w (a i) (a j))) (s w (a k)))) := by
        intro i
        rw [hdecomp (a i) (ha_mem i) (a j) (ha_mem j) (a k) (ha_mem k)]
        rw [fpMul_add_l, fpMul_add_l, ← fpSum_mul_left, ← fpSum_mul_left, ← fpSum_mul_left]
        congr 1
        · congr 1
          · apply fpSum_congr hp_pos; intro u
            rw [← fpMul_assoc, fpMul_comm (c i)]
          · apply fpSum_congr hp_pos; intro v
            rw [← fpMul_assoc, fpMul_comm (c i), fpMul_assoc]
        · apply fpSum_congr hp_pos; intro w
          rw [← fpMul_assoc, fpMul_comm (c i), fpMul_assoc, fpMul_comm (s w (a k))]
      rw [fpSum_congr hp_pos hpt, fpSum_add, fpSum_add]
      have hfirst0 : fpSum hp_pos (fun i => fpSum hp_pos (fun u : Fin R₁ =>
          fpMul (fpMul (f u (a i)) (c i)) (g u (a j) (a k)))) = ⟨0, hp_pos⟩ := by
        rw [fpSum_swap]
        have hpt0 : ∀ u : Fin R₁,
            fpSum hp_pos (fun i => fpMul (fpMul (f u (a i)) (c i)) (g u (a j) (a k))) = ⟨0, hp_pos⟩ := fun u => by
          rw [fpSum_mul_right, hc_ann u, fpMul_zero_l]
        rw [fpSum_congr hp_pos hpt0, fpSum_zero]
      have hsecond : fpSum hp_pos (fun i => fpSum hp_pos (fun v => fpMul (h v (a j)) (fpMul (c i) (r v (a i) (a k)))))
                   = fpSum hp_pos (fun v => fpMul (h v (a j)) (rTilde v (a k))) := by
        rw [fpSum_swap]; apply fpSum_congr hp_pos; intro v; exact fpSum_mul_left hp_pos _ _
      have hthird : fpSum hp_pos (fun i => fpSum hp_pos (fun w => fpMul (fpMul (c i) (t w (a i) (a j))) (s w (a k))))
                  = fpSum hp_pos (fun w => fpMul (tTilde w (a j)) (s w (a k))) := by
        rw [fpSum_swap]; apply fpSum_congr hp_pos; intro w; exact fpSum_mul_right hp_pos _ _
      rw [hfirst0, fpAdd_zero_l, hsecond, hthird]
    let idxS : Fin K → Fin M := fun q => S[q.val]
    let Qmat : Fin (R₂ + R₃) → Fin K → Fin p := fun row q =>
      if hlt : row.val < R₂ then h ⟨row.val, hlt⟩ (a (idxS q))
      else tTilde ⟨row.val - R₂, by have := row.isLt; omega⟩ (a (idxS q))
    rcases fp_kernel_large_support hp (R₂ + R₃) K Qmat with ⟨d, hd_ann, hsupp_d⟩
    have hpos_d : 0 < ((List.finRange K).filter (fun q => decide ((d q).val ≠ 0))).length := by omega
    have hex_q₀ : ∃ q₀ : Fin K, (d q₀).val ≠ 0 := by
      cases hfl : (List.finRange K).filter (fun q => decide ((d q).val ≠ 0)) with
      | nil =>
        have hlen := congrArg List.length hfl
        simp only [List.length_nil] at hlen; omega
      | cons q₀ _ =>
        have hm : q₀ ∈ (List.finRange K).filter (fun q => decide ((d q).val ≠ 0)) := by rw [hfl]; simp
        rw [List.mem_filter] at hm; simp only [decide_eq_true_eq] at hm
        exact ⟨q₀, hm.2⟩
    rcases hex_q₀ with ⟨q₀, hdq₀⟩
    have hway1 : fpSum hp_pos (fun q : Fin K => fpMul (d q) (fpSum hp_pos (fun i => fpMul (c i) (T (a i) (a (idxS q)) (a (idxS q₀))))))
               = fpMul (d q₀) (c (idxS q₀)) := by
      have hidx_inj : ∀ q₁ q₂ : Fin K, idxS q₁ = idxS q₂ → q₁ = q₂ := fun q₁ q₂ heq => by
        by_cases hne : q₁ = q₂
        · exact hne
        · exfalso
          have hSnd : S.Nodup := (List.nodup_finRange M).filter _
          have hpw := List.pairwise_iff_getElem.mp hSnd
          have hne_v : q₁.val ≠ q₂.val := fun hv => hne (Fin.ext hv)
          by_cases hlt : q₁.val < q₂.val
          · exact hpw q₁.val q₂.val q₁.isLt q₂.isLt hlt heq
          · exact hpw q₂.val q₁.val q₂.isLt q₁.isLt (by omega) heq.symm
      rw [fpSum_single hp_pos q₀ _ (fun q hq => by
        rw [hB_diag]
        have hne : idxS q ≠ idxS q₀ := fun heq => hq (hidx_inj q q₀ heq)
        simp only [hne, ↓reduceIte, fpMul_zero_r])]
      rw [hB_diag]; simp only [↓reduceIte]
    have hway2 : fpSum hp_pos (fun q : Fin K => fpMul (d q) (fpSum hp_pos (fun i => fpMul (c i) (T (a i) (a (idxS q)) (a (idxS q₀))))))
               = ⟨0, hp_pos⟩ := by
      have hpt : ∀ q : Fin K,
          fpMul (d q) (fpSum hp_pos (fun i => fpMul (c i) (T (a i) (a (idxS q)) (a (idxS q₀))))) =
          fpAdd (fpSum hp_pos (fun v => fpMul (rTilde v (a (idxS q₀))) (fpMul (h v (a (idxS q))) (d q))))
                (fpSum hp_pos (fun w => fpMul (s w (a (idxS q₀))) (fpMul (tTilde w (a (idxS q))) (d q)))) := by
        intro q
        rw [hB_rank, fpMul_add_l, ← fpSum_mul_left, ← fpSum_mul_left]
        congr 1
        · apply fpSum_congr hp_pos; intro v
          rw [fpMul_comm (d q), fpMul_comm (h v (a (idxS q))), fpMul_assoc, fpMul_comm (h v (a (idxS q)))]
        · apply fpSum_congr hp_pos; intro w
          rw [fpMul_comm (d q), fpMul_comm (tTilde w (a (idxS q))), fpMul_assoc, fpMul_comm (tTilde w (a (idxS q)))]
      rw [fpSum_congr hp_pos hpt, fpSum_add]
      have h1 : fpSum hp_pos (fun q : Fin K => fpSum hp_pos (fun v : Fin R₂ =>
          fpMul (rTilde v (a (idxS q₀))) (fpMul (h v (a (idxS q))) (d q)))) = ⟨0, hp_pos⟩ := by
        rw [fpSum_swap]
        have hv0 : ∀ v : Fin R₂,
            fpSum hp_pos (fun q : Fin K => fpMul (rTilde v (a (idxS q₀))) (fpMul (h v (a (idxS q))) (d q))) = ⟨0, hp_pos⟩ := by
          intro v
          rw [fpSum_mul_left]
          have hann := hd_ann ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩
          have hqeq : ∀ q : Fin K, Qmat ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩ q = h v (a (idxS q)) := fun q => by
            unfold Qmat; simp [v.isLt]
          rw [fpSum_congr hp_pos (fun q => by rw [hqeq q])] at hann
          rw [hann, fpMul_zero_r]
        rw [fpSum_congr hp_pos hv0, fpSum_zero]
      have h2 : fpSum hp_pos (fun q : Fin K => fpSum hp_pos (fun w : Fin R₃ =>
          fpMul (s w (a (idxS q₀))) (fpMul (tTilde w (a (idxS q))) (d q)))) = ⟨0, hp_pos⟩ := by
        rw [fpSum_swap]
        have hw0 : ∀ w : Fin R₃,
            fpSum hp_pos (fun q : Fin K => fpMul (s w (a (idxS q₀))) (fpMul (tTilde w (a (idxS q))) (d q))) = ⟨0, hp_pos⟩ := by
          intro w
          rw [fpSum_mul_left]
          have hann := hd_ann ⟨R₂ + w.val, Nat.add_lt_add_left w.isLt R₂⟩
          have hqeq : ∀ q : Fin K, Qmat ⟨R₂ + w.val, Nat.add_lt_add_left w.isLt R₂⟩ q = tTilde w (a (idxS q)) := fun q => by
            unfold Qmat
            have hnot : ¬ (R₂ + w.val < R₂) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; exact Fin.ext (Nat.add_sub_cancel_left R₂ w.val)
          rw [fpSum_congr hp_pos (fun q => by rw [hqeq q])] at hann
          rw [hann, fpMul_zero_r]
        rw [fpSum_congr hp_pos hw0, fpSum_zero]
      rw [h1, h2, fpAdd_zero_l]
    have hcq₀ : (c (idxS q₀)).val ≠ 0 := by
      have hm : idxS q₀ ∈ S := List.getElem_mem q₀.isLt
      rw [List.mem_filter] at hm; simp only [decide_eq_true_eq] at hm; exact hm.2
    have hprod0 : (fpMul (d q₀) (c (idxS q₀))).val = 0 := congrArg Fin.val (hway1.symm.trans hway2)
    unfold fpMul at hprod0; dsimp at hprod0
    have hdvd : p ∣ (d q₀).val * (c (idxS q₀)).val := Nat.dvd_of_mod_eq_zero hprod0
    have hcop_d : Nat.Coprime p (d q₀).val := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p (d q₀).val) (Nat.gcd_dvd_left _ _) with h1' | h2'
      · exact h1'
      · exfalso
        have hd : p ∣ (d q₀).val := by have h := Nat.gcd_dvd_right p (d q₀).val; rwa [h2'] at h
        have := Nat.le_of_dvd (by omega) hd; have := (d q₀).isLt; omega
    have hc_dvd : p ∣ (c (idxS q₀)).val := hcop_d.dvd_of_dvd_mul_left hdvd
    have := Nat.le_of_dvd (by omega) hc_dvd; have := (c (idxS q₀)).isLt; omega

/-! ## Part C: Weighted Monomial Algebra & Unconditional All-Odd-Prime `(ℤ/p²ℤ)^n` Theorem -/

private instance instDecidableEqFinFun {n m : Nat} : DecidableEq (Fin n → Fin m) := fun f g =>
  if h : ∀ i : Fin n, f i = g i then isTrue (funext h)
  else isFalse (fun heq => h (fun i => congrFun heq i))

/-- Element of `(ℤ/mℤ)^n`, 3-AP-freeness (`x + z ≡ 2y (mod m)` implies `x = y = z`). -/
def Is3APFreeMod (m n : Nat) (A : List (Fin n → Fin m)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    (∀ i : Fin n, ((x i).val + (z i).val) % m = (2 * (y i).val) % m) → x = y ∧ y = z

/-- Base-`p` 1-coordinate monomial of weight `u.val = (u % p) + p * (u / p)`. -/
def mono1 {p : Nat} (hp : 0 < p) (u : Fin (p * p)) (x : Fin (p * p)) : Fin p :=
  fpMul (fpPow hp ⟨x.val % p, Nat.mod_lt _ hp⟩ (u.val % p))
        (fpPow hp ⟨x.val / p, Nat.div_lt_of_lt_mul x.isLt⟩ (u.val / p))

/-- `n`-coordinate base-`p` monomial indexed by weight vector `u : Fin n → Fin (p * p)`. -/
def monoN {p : Nat} (hp : 0 < p) : ∀ {n : Nat}, (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → Fin p
  | 0, _, _ => ⟨1 % p, Nat.mod_lt _ hp⟩
  | n + 1, u, x => fpMul (monoN hp (fun i : Fin n => u i.castSucc) (fun i : Fin n => x i.castSucc))
                         (mono1 hp (u (Fin.last n)) (x (Fin.last n)))

/-- Total weight `∑_{i=0}^{n-1} (u i).val` of a multi-index `u : Fin n → Fin m`. -/
def vecWeight {m n : Nat} (u : Fin n → Fin m) : Nat :=
  natSum (fun i => (u i).val)

/-- Weighted-degree `≤ D` predicate on 1-coordinate 3-argument functions `(Fin (p*p))^3 → Fin p`. -/
def HasWeightedDeg {p : Nat} (hp : 0 < p) (D : Nat)
    (F : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p) : Prop :=
  ∃ C : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p,
    (∀ u v t : Fin (p * p), D < u.val + v.val + t.val → C u v t = ⟨0, hp⟩) ∧
    (∀ x w z : Fin (p * p),
      F x w z = fpSum hp (fun u => fpSum hp (fun v => fpSum hp (fun t =>
        fpMul (C u v t) (fpMul (fpMul (mono1 hp u x) (mono1 hp v w)) (mono1 hp t z))))))

/-- Exponent reduction mod `(p - 1)` preserving `a^e ≡ a^{red e} (mod p)` and `red e ≤ e`, `red e < p`. -/
def fpExpRed (p e : Nat) : Nat :=
  if e = 0 then 0 else ((e - 1) % (p - 1)) + 1

private theorem fpExpRed_lt {p : Nat} (hp : 2 ≤ p) (e : Nat) : fpExpRed p e < p := by
  unfold fpExpRed
  by_cases h0 : e = 0
  · simp [h0]; omega
  · simp only [h0, ↓reduceIte]
    have := Nat.mod_lt (e - 1) (show 0 < p - 1 by omega); omega

private theorem fpExpRed_le {p : Nat} (_hp : 2 ≤ p) (e : Nat) : fpExpRed p e ≤ e := by
  unfold fpExpRed
  by_cases h0 : e = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have := Nat.mod_le (e - 1) (p - 1); omega

private theorem fpPow_expRed {p : Nat} (hp : IsPrimeNat p) (a : Fin p) :
    ∀ e : Nat, fpPow (by have := hp.1; omega) a e = fpPow (by have := hp.1; omega) a (fpExpRed p e) := by
  intro e
  have hp2 : 2 ≤ p := hp.1
  have hp_pos : 0 < p := by omega
  apply Fin.ext; rw [fpPow_val, fpPow_val]
  by_cases h0 : e = 0
  · subst h0; rfl
  · unfold fpExpRed; simp only [h0, ↓reduceIte]
    have hstep : ∀ k : Nat, (a.val ^ (k + p)) % p = (a.val ^ (k + 1)) % p := fun k => by
      have h1 : a.val ^ (k + p) = a.val ^ k * a.val ^ p := Nat.pow_add a.val k p
      have h2 : a.val ^ (k + 1) = a.val ^ k * a.val := Nat.pow_succ a.val k
      rw [h1, h2, Nat.mul_mod, fermat_little_nat hp a.val, ← Nat.mul_mod]
    have hq : ∀ (q r : Nat), (a.val ^ (r + 1 + q * (p - 1))) % p = (a.val ^ (r + 1)) % p := by
      intro q; induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have heq : r + 1 + (q + 1) * (p - 1) = (r + q * (p - 1)) + p := by grind
        rw [heq, hstep]
        have heq2 : r + q * (p - 1) + 1 = r + 1 + q * (p - 1) := by omega
        rw [heq2, ih r]
    have hdiv := Nat.div_add_mod (e - 1) (p - 1)
    have he : e = ((e - 1) % (p - 1)) + 1 + ((e - 1) / (p - 1)) * (p - 1) := by grind
    conv => lhs; rw [he]
    exact hq ((e - 1) / (p - 1)) ((e - 1) % (p - 1))

private theorem mono1_mul_reduce {p : Nat} (hp : IsPrimeNat p) (u₁ u₂ : Fin (p * p)) :
    ∃ u' : Fin (p * p), u'.val ≤ u₁.val + u₂.val ∧
      ∀ x : Fin (p * p), fpMul (mono1 (by have := hp.1; omega) u₁ x) (mono1 (by have := hp.1; omega) u₂ x)
                       = mono1 (by have := hp.1; omega) u' x := by
  have hp2 : 2 ≤ p := hp.1
  have hp_pos : 0 < p := by omega
  let a' := fpExpRed p (u₁.val % p + u₂.val % p)
  let b' := fpExpRed p (u₁.val / p + u₂.val / p)
  have ha'_lt : a' < p := fpExpRed_lt hp2 _
  have hb'_lt : b' < p := fpExpRed_lt hp2 _
  have hu'_lt : a' + p * b' < p * p := by
    have h1 : p * (b' + 1) ≤ p * p := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hb'_lt)
    rw [Nat.mul_succ] at h1
    omega
  let u' : Fin (p * p) := ⟨a' + p * b', hu'_lt⟩
  have hu'_mod : u'.val % p = a' := by
    dsimp [u']
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha'_lt]
  have hu'_div : u'.val / p = b' := by
    dsimp [u']
    rw [Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt ha'_lt, Nat.zero_add]
  have hu'_le : u'.val ≤ u₁.val + u₂.val := by
    have h1 : a' ≤ u₁.val % p + u₂.val % p := fpExpRed_le hp2 _
    have h2 : b' ≤ u₁.val / p + u₂.val / p := fpExpRed_le hp2 _
    have hd1 := Nat.div_add_mod u₁.val p
    have hd2 := Nat.div_add_mod u₂.val p
    have hmul : p * b' ≤ p * (u₁.val / p + u₂.val / p) := Nat.mul_le_mul_left p h2
    dsimp [u']; grind
  refine ⟨u', hu'_le, fun x => ?_⟩
  unfold mono1
  rw [hu'_mod, hu'_div]
  have hpow_add : ∀ (y : Fin p) (e₁ e₂ : Nat),
      fpMul (fpPow hp_pos y e₁) (fpPow hp_pos y e₂) = fpPow hp_pos y (e₁ + e₂) := fun y e₁ e₂ => by
    apply Fin.ext; unfold fpMul; dsimp
    rw [fpPow_val, fpPow_val, fpPow_val, Nat.pow_add, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hrearr : ∀ a₁ b₁ a₂ b₂ : Fin p,
      fpMul (fpMul a₁ b₁) (fpMul a₂ b₂) = fpMul (fpMul a₁ a₂) (fpMul b₁ b₂) := fun a₁ b₁ a₂ b₂ => by
    rw [fpMul_assoc, ← fpMul_assoc b₁, fpMul_comm b₁ a₂, fpMul_assoc a₂, ← fpMul_assoc]
  rw [hrearr, hpow_add, hpow_add]
  congr 1
  · exact fpPow_expRed hp _ _
  · exact fpPow_expRed hp _ _

private theorem hasWeightedDeg_mono {p : Nat} (hp : 0 < p) {D₁ D₂ : Nat} (hle : D₁ ≤ D₂)
    {F : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p} (hF : HasWeightedDeg hp D₁ F) :
    HasWeightedDeg hp D₂ F := by
  rcases hF with ⟨C, hdeg, heval⟩
  exact ⟨C, fun u v t hgt => hdeg u v t (by omega), heval⟩

private theorem hasWeightedDeg_const {p : Nat} (hp : IsPrimeNat p) (c : Fin p) :
    HasWeightedDeg (by have := hp.1; omega) 0 (fun _ _ _ => c) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  let z0 : Fin (p * p) := ⟨0, hp2_pos⟩
  let C : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun u v t =>
    if u = z0 ∧ v = z0 ∧ t = z0 then c else ⟨0, hp_pos⟩
  refine ⟨C, fun u v t hgt => ?_, fun x w z => ?_⟩
  · unfold C
    have hne : ¬ (u = z0 ∧ v = z0 ∧ t = z0) := fun ⟨h1, h2, h3⟩ => by
      subst h1; subst h2; subst h3; dsimp [z0] at hgt; omega
    simp [hne]
  · rw [fpSum_single hp_pos z0 _ (fun u hu => by
      have hz : ∀ v : Fin (p * p), fpSum hp_pos (fun t =>
          fpMul (C u v t) (fpMul (fpMul (mono1 hp_pos u x) (mono1 hp_pos v w)) (mono1 hp_pos t z))) = ⟨0, hp_pos⟩ := fun v => by
        rw [fpSum_congr hp_pos (g := fun _ => ⟨0, hp_pos⟩) (fun t => by
          have hc0 : C u v t = ⟨0, hp_pos⟩ := by dsimp only [C]; simp [hu]
          rw [hc0]; exact fpMul_zero_l hp_pos _), fpSum_zero]
      rw [fpSum_congr hp_pos (g := fun _ => ⟨0, hp_pos⟩) hz, fpSum_zero])]
    rw [fpSum_single hp_pos z0 _ (fun v hv => by
      rw [fpSum_congr hp_pos (g := fun _ => ⟨0, hp_pos⟩) (fun t => by
        have hc0 : C z0 v t = ⟨0, hp_pos⟩ := by dsimp only [C]; simp [hv]
        rw [hc0]; exact fpMul_zero_l hp_pos _), fpSum_zero])]
    rw [fpSum_single hp_pos z0 _ (fun t ht => by
      have hc0 : C z0 z0 t = ⟨0, hp_pos⟩ := by dsimp only [C]; simp [ht]
      rw [hc0]; exact fpMul_zero_l hp_pos _)]
    have hc1 : C z0 z0 z0 = c := by dsimp only [C]; simp
    rw [hc1]
    have hm0 : ∀ y : Fin (p * p), mono1 hp_pos z0 y = ⟨1, hp.1⟩ := fun y => by
      apply Fin.ext; unfold mono1 fpMul; dsimp [z0]
      rw [fpPow_val, fpPow_val, Nat.zero_div, Nat.pow_zero, Nat.pow_zero,
          Nat.mod_eq_of_lt hp.1, Nat.one_mul, Nat.mod_eq_of_lt hp.1]
    rw [hm0 x, hm0 w, hm0 z, fpMul_one_r hp.1, fpMul_one_r hp.1, fpMul_one_r hp.1]

private theorem hasWeightedDeg_single_mono {p : Nat} (hp : IsPrimeNat p) (u₀ v₀ t₀ : Fin (p * p)) :
    HasWeightedDeg (by have := hp.1; omega) (u₀.val + v₀.val + t₀.val)
      (fun x w z => fpMul (fpMul (mono1 (by have := hp.1; omega) u₀ x)
                                 (mono1 (by have := hp.1; omega) v₀ w))
                          (mono1 (by have := hp.1; omega) t₀ z)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let C : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun u v t =>
    if u = u₀ ∧ v = v₀ ∧ t = t₀ then ⟨1, hp.1⟩ else ⟨0, hp_pos⟩
  refine ⟨C, fun u v t hgt => ?_, fun x w z => ?_⟩
  · unfold C
    have hne : ¬ (u = u₀ ∧ v = v₀ ∧ t = t₀) := fun ⟨h1, h2, h3⟩ => by subst h1; subst h2; subst h3; omega
    simp [hne]
  · rw [fpSum_single hp_pos u₀ _ (fun u hu => by
      have hz : ∀ v, fpSum hp_pos (fun t =>
          fpMul (C u v t) (fpMul (fpMul (mono1 hp_pos u x) (mono1 hp_pos v w)) (mono1 hp_pos t z))) = ⟨0, hp_pos⟩ := fun v => by
        rw [fpSum_congr hp_pos (g := fun _ => ⟨0, hp_pos⟩) (fun t => by
          have hc0 : C u v t = ⟨0, hp_pos⟩ := by dsimp only [C]; simp [hu]
          rw [hc0]; exact fpMul_zero_l hp_pos _), fpSum_zero]
      rw [fpSum_congr hp_pos (g := fun _ => ⟨0, hp_pos⟩) hz, fpSum_zero])]
    rw [fpSum_single hp_pos v₀ _ (fun v hv => by
      rw [fpSum_congr hp_pos (g := fun _ => ⟨0, hp_pos⟩) (fun t => by
        have hc0 : C u₀ v t = ⟨0, hp_pos⟩ := by dsimp only [C]; simp [hv]
        rw [hc0]; exact fpMul_zero_l hp_pos _), fpSum_zero])]
    rw [fpSum_single hp_pos t₀ _ (fun t ht => by
      have hc0 : C u₀ v₀ t = ⟨0, hp_pos⟩ := by dsimp only [C]; simp [ht]
      rw [hc0]; exact fpMul_zero_l hp_pos _)]
    have hc1 : C u₀ v₀ t₀ = ⟨1, hp.1⟩ := by dsimp only [C]; simp
    rw [hc1, fpMul_one_l hp.1]

private theorem hasWeightedDeg_add {p D₁ D₂ : Nat} (hp : 0 < p)
    {F G : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p}
    (hF : HasWeightedDeg hp D₁ F) (hG : HasWeightedDeg hp D₂ G) :
    HasWeightedDeg hp (Nat.max D₁ D₂) (fun x w z => fpAdd (F x w z) (G x w z)) := by
  rcases hF with ⟨CF, hCF, hevF⟩
  rcases hG with ⟨CG, hCG, hevG⟩
  refine ⟨fun u v t => fpAdd (CF u v t) (CG u v t), fun u v t hgt => ?_, fun x w z => ?_⟩
  · dsimp only
    have hgt1 : D₁ < u.val + v.val + t.val := Nat.lt_of_le_of_lt (Nat.le_max_left D₁ D₂) hgt
    have hgt2 : D₂ < u.val + v.val + t.val := Nat.lt_of_le_of_lt (Nat.le_max_right D₁ D₂) hgt
    rw [hCF u v t hgt1, hCG u v t hgt2, fpAdd_zero_l]
  · dsimp only
    rw [hevF x w z, hevG x w z, ← fpSum_add]
    apply fpSum_congr hp; intro u; rw [← fpSum_add]
    apply fpSum_congr hp; intro v; rw [← fpSum_add]
    apply fpSum_congr hp; intro t; exact (fpMul_add_r _ _ _).symm

private theorem hasWeightedDeg_sub {p D₁ D₂ : Nat} (hp : 0 < p)
    {F G : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p}
    (hF : HasWeightedDeg hp D₁ F) (hG : HasWeightedDeg hp D₂ G) :
    HasWeightedDeg hp (Nat.max D₁ D₂) (fun x w z => fpSub (F x w z) (G x w z)) := by
  rcases hG with ⟨CG, hCG, hevG⟩
  have hnegG : HasWeightedDeg hp D₂ (fun x w z => fpSub ⟨0, hp⟩ (G x w z)) := by
    refine ⟨fun u v t => fpSub ⟨0, hp⟩ (CG u v t), fun u v t hgt => ?_, fun x w z => ?_⟩
    · dsimp only; rw [hCG u v t hgt]; apply Fin.ext; unfold fpSub; dsimp; simp
    · dsimp only
      rw [hevG x w z, fpSum_neg]
      apply fpSum_congr hp; intro u; rw [fpSum_neg]
      apply fpSum_congr hp; intro v; rw [fpSum_neg]
      apply fpSum_congr hp; intro t; exact (fpMul_neg_l hp _ _).symm
  have hadd := hasWeightedDeg_add hp hF hnegG
  have heq : (fun x w z => fpAdd (F x w z) (fpSub ⟨0, hp⟩ (G x w z))) = (fun x w z => fpSub (F x w z) (G x w z)) := by
    funext x w z; exact (fpSub_eq_add_neg hp _ _).symm
  rwa [heq] at hadd

private theorem hasWeightedDeg_scale {p D : Nat} (hp : 0 < p) (c : Fin p)
    {F : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p} (hF : HasWeightedDeg hp D F) :
    HasWeightedDeg hp D (fun x w z => fpMul c (F x w z)) := by
  rcases hF with ⟨CF, hCF, hevF⟩
  refine ⟨fun u v t => fpMul c (CF u v t), fun u v t hgt => ?_, fun x w z => ?_⟩
  · dsimp only; rw [hCF u v t hgt, fpMul_zero_r]
  · dsimp only
    rw [hevF x w z, ← fpSum_mul_left]
    apply fpSum_congr hp; intro u; rw [← fpSum_mul_left]
    apply fpSum_congr hp; intro v; rw [← fpSum_mul_left]
    apply fpSum_congr hp; intro t; exact (fpMul_assoc _ _ _).symm

private theorem hasWeightedDeg_fpSum {p m D : Nat} (hp : IsPrimeNat p)
    (F : Fin m → Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p)
    (hF : ∀ i : Fin m, HasWeightedDeg (by have := hp.1; omega) D (F i)) :
    HasWeightedDeg (by have := hp.1; omega) D (fun x w z => fpSum (by have := hp.1; omega) (fun i => F i x w z)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  induction m with
  | zero =>
    exact hasWeightedDeg_mono hp_pos (Nat.zero_le D) (hasWeightedDeg_const hp ⟨0, hp_pos⟩)
  | succ m ih =>
    have h1 := ih (fun i => F i.castSucc) (fun i => hF i.castSucc)
    have h2 := hF (Fin.last m)
    have hadd := hasWeightedDeg_add hp_pos h1 h2
    have hmax : Nat.max D D = D := by simp
    rwa [hmax] at hadd

private theorem hasWeightedDeg_mul {p D₁ D₂ : Nat} (hp : IsPrimeNat p)
    {F G : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p}
    (hF : HasWeightedDeg (by have := hp.1; omega) D₁ F)
    (hG : HasWeightedDeg (by have := hp.1; omega) D₂ G) :
    HasWeightedDeg (by have := hp.1; omega) (D₁ + D₂) (fun x w z => fpMul (F x w z) (G x w z)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  rcases hF with ⟨CF, hCF, hevF⟩
  rcases hG with ⟨CG, hCG, hevG⟩
  have hprod_eq : (fun x w z => fpMul (F x w z) (G x w z)) =
      fun x w z =>
        fpSum hp_pos (fun u₁ => fpSum hp_pos (fun v₁ => fpSum hp_pos (fun t₁ =>
        fpSum hp_pos (fun u₂ => fpSum hp_pos (fun v₂ => fpSum hp_pos (fun t₂ =>
          fpMul (fpMul (CF u₁ v₁ t₁) (CG u₂ v₂ t₂))
            (fpMul (fpMul (fpMul (mono1 hp_pos u₁ x) (mono1 hp_pos u₂ x))
                          (fpMul (mono1 hp_pos v₁ w) (mono1 hp_pos v₂ w)))
                   (fpMul (mono1 hp_pos t₁ z) (mono1 hp_pos t₂ z))))))))) := by
    funext x w z
    rw [hevF x w z, hevG x w z]
    rw [← fpSum_mul_right]; apply fpSum_congr hp_pos; intro u₁
    rw [← fpSum_mul_right]; apply fpSum_congr hp_pos; intro v₁
    rw [← fpSum_mul_right]; apply fpSum_congr hp_pos; intro t₁
    rw [← fpSum_mul_left]; apply fpSum_congr hp_pos; intro u₂
    rw [← fpSum_mul_left]; apply fpSum_congr hp_pos; intro v₂
    rw [← fpSum_mul_left]; apply fpSum_congr hp_pos; intro t₂
    have hrearr4 : ∀ a b c d : Fin p, fpMul (fpMul a b) (fpMul c d) = fpMul (fpMul a c) (fpMul b d) := fun a b c d => by
      rw [fpMul_assoc, ← fpMul_assoc b, fpMul_comm b c, fpMul_assoc c, ← fpMul_assoc]
    rw [hrearr4 (CF u₁ v₁ t₁), hrearr4 (fpMul (mono1 hp_pos u₁ x) (mono1 hp_pos v₁ w)), hrearr4 (mono1 hp_pos u₁ x)]
  rw [hprod_eq]
  apply hasWeightedDeg_fpSum hp; intro u₁
  apply hasWeightedDeg_fpSum hp; intro v₁
  apply hasWeightedDeg_fpSum hp; intro t₁
  apply hasWeightedDeg_fpSum hp; intro u₂
  apply hasWeightedDeg_fpSum hp; intro v₂
  apply hasWeightedDeg_fpSum hp; intro t₂
  by_cases h1 : D₁ < u₁.val + v₁.val + t₁.val
  · have hz : CF u₁ v₁ t₁ = ⟨0, hp_pos⟩ := hCF u₁ v₁ t₁ h1
    have hfun0 : (fun x w z => fpMul (fpMul (CF u₁ v₁ t₁) (CG u₂ v₂ t₂))
        (fpMul (fpMul (fpMul (mono1 hp_pos u₁ x) (mono1 hp_pos u₂ x))
                      (fpMul (mono1 hp_pos v₁ w) (mono1 hp_pos v₂ w)))
               (fpMul (mono1 hp_pos t₁ z) (mono1 hp_pos t₂ z)))) = (fun _ _ _ => ⟨0, hp_pos⟩) := by
      funext x w z; rw [hz, fpMul_zero_l, fpMul_zero_l]
    rw [hfun0]; exact hasWeightedDeg_mono hp_pos (Nat.zero_le _) (hasWeightedDeg_const hp ⟨0, hp_pos⟩)
  · by_cases h2 : D₂ < u₂.val + v₂.val + t₂.val
    · have hz : CG u₂ v₂ t₂ = ⟨0, hp_pos⟩ := hCG u₂ v₂ t₂ h2
      have hfun0 : (fun x w z => fpMul (fpMul (CF u₁ v₁ t₁) (CG u₂ v₂ t₂))
          (fpMul (fpMul (fpMul (mono1 hp_pos u₁ x) (mono1 hp_pos u₂ x))
                        (fpMul (mono1 hp_pos v₁ w) (mono1 hp_pos v₂ w)))
                 (fpMul (mono1 hp_pos t₁ z) (mono1 hp_pos t₂ z)))) = (fun _ _ _ => ⟨0, hp_pos⟩) := by
        funext x w z; rw [hz, fpMul_zero_r, fpMul_zero_l]
      rw [hfun0]; exact hasWeightedDeg_mono hp_pos (Nat.zero_le _) (hasWeightedDeg_const hp ⟨0, hp_pos⟩)
    · rcases mono1_mul_reduce hp u₁ u₂ with ⟨u', hu'_le, hu'_eq⟩
      rcases mono1_mul_reduce hp v₁ v₂ with ⟨v', hv'_le, hv'_eq⟩
      rcases mono1_mul_reduce hp t₁ t₂ with ⟨t', ht'_le, ht'_eq⟩
      have hfun_eq : (fun x w z => fpMul (fpMul (CF u₁ v₁ t₁) (CG u₂ v₂ t₂))
          (fpMul (fpMul (fpMul (mono1 hp_pos u₁ x) (mono1 hp_pos u₂ x))
                        (fpMul (mono1 hp_pos v₁ w) (mono1 hp_pos v₂ w)))
                 (fpMul (mono1 hp_pos t₁ z) (mono1 hp_pos t₂ z)))) =
          (fun x w z => fpMul (fpMul (CF u₁ v₁ t₁) (CG u₂ v₂ t₂))
            (fpMul (fpMul (mono1 hp_pos u' x) (mono1 hp_pos v' w)) (mono1 hp_pos t' z))) := by
        funext x w z; rw [hu'_eq x, hv'_eq w, ht'_eq z]
      rw [hfun_eq]
      apply hasWeightedDeg_scale hp_pos
      exact hasWeightedDeg_mono hp_pos (by omega) (hasWeightedDeg_single_mono hp u' v' t')

private theorem hasWeightedDeg_pow {p D : Nat} (hp : IsPrimeNat p)
    {F : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p}
    (hF : HasWeightedDeg (by have := hp.1; omega) D F) :
    ∀ k : Nat, HasWeightedDeg (by have := hp.1; omega) (k * D)
      (fun x w z => fpPow (by have := hp.1; omega) (F x w z) k)
  | 0 => by
    have hp_pos : 0 < p := by have := hp.1; omega
    simp only [Nat.zero_mul]; exact hasWeightedDeg_const hp ⟨1 % p, Nat.mod_lt _ hp_pos⟩
  | k + 1 => by
    have hmul := hasWeightedDeg_mul hp (hasWeightedDeg_pow hp hF k) hF
    have hdeg : k * D + D = (k + 1) * D := by rw [Nat.succ_mul]
    rwa [hdeg] at hmul

private theorem one_lt_pp {p : Nat} (hp : 2 ≤ p) : 1 < p * p :=
  Nat.lt_of_lt_of_le (by omega : 1 < 2 * 2) (Nat.mul_le_mul hp hp)

private theorem p_lt_pp {p : Nat} (hp : 2 ≤ p) : p < p * p := by
  have h := Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) (show 0 < p by omega)
  simpa using h

private theorem mono1_zero {p : Nat} (hp : IsPrimeNat p) (y : Fin (p * p)) :
    mono1 (by have := hp.1; omega) ⟨0, Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega)⟩ y = ⟨1, hp.1⟩ := by
  apply Fin.ext; unfold mono1 fpMul; dsimp
  rw [fpPow_val, fpPow_val, Nat.zero_div, Nat.pow_zero, Nat.pow_zero,
      Nat.mod_eq_of_lt hp.1, Nat.one_mul, Nat.mod_eq_of_lt hp.1]

private theorem mono1_one {p : Nat} (hp : IsPrimeNat p) (y : Fin (p * p)) :
    mono1 (by have := hp.1; omega) ⟨1, one_lt_pp hp.1⟩ y = ⟨y.val % p, Nat.mod_lt _ (by have := hp.1; omega)⟩ := by
  have hp_pos : 0 < p := by have := hp.1; omega
  apply Fin.ext; unfold mono1 fpMul; dsimp
  rw [fpPow_val, fpPow_val, Nat.mod_eq_of_lt hp.1, Nat.div_eq_of_lt hp.1, Nat.pow_one, Nat.pow_zero,
      Nat.mod_eq_of_lt hp.1, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]

private theorem mono1_p {p : Nat} (hp : IsPrimeNat p) (y : Fin (p * p)) :
    mono1 (by have := hp.1; omega) ⟨p, p_lt_pp hp.1⟩ y = ⟨y.val / p, Nat.div_lt_of_lt_mul y.isLt⟩ := by
  have hp_pos : 0 < p := by have := hp.1; omega
  apply Fin.ext; unfold mono1 fpMul; dsimp
  rw [fpPow_val, fpPow_val, Nat.mod_self, Nat.div_self hp_pos, Nat.pow_zero, Nat.pow_one,
      Nat.mod_eq_of_lt hp.1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul y.isLt)]

/-- Coordinate projections `x₀, w₀, z₀` have weighted degree `1`; `x₁, w₁, z₁` have weighted degree `p`! -/
private theorem hasWeightedDeg_x0 {p : Nat} (hp : IsPrimeNat p) :
    HasWeightedDeg (by have := hp.1; omega) 1 (fun x _ _ => ⟨x.val % p, Nat.mod_lt _ (by have := hp.1; omega)⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let u1 : Fin (p * p) := ⟨1, one_lt_pp hp.1⟩
  let z0 : Fin (p * p) := ⟨0, Nat.mul_pos hp_pos hp_pos⟩
  have hsm := hasWeightedDeg_single_mono hp u1 z0 z0
  have heq : (fun x w z : Fin (p * p) => fpMul (fpMul (mono1 hp_pos u1 x) (mono1 hp_pos z0 w)) (mono1 hp_pos z0 z))
           = (fun x _ _ => ⟨x.val % p, Nat.mod_lt _ hp_pos⟩) := by
    funext x w z; rw [mono1_one hp, mono1_zero hp, mono1_zero hp, fpMul_one_r hp.1, fpMul_one_r hp.1]
  simpa [u1, z0, heq] using hsm

private theorem hasWeightedDeg_w0 {p : Nat} (hp : IsPrimeNat p) :
    HasWeightedDeg (by have := hp.1; omega) 1 (fun _ w _ => ⟨w.val % p, Nat.mod_lt _ (by have := hp.1; omega)⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let u1 : Fin (p * p) := ⟨1, one_lt_pp hp.1⟩
  let z0 : Fin (p * p) := ⟨0, Nat.mul_pos hp_pos hp_pos⟩
  have hsm := hasWeightedDeg_single_mono hp z0 u1 z0
  have heq : (fun x w z : Fin (p * p) => fpMul (fpMul (mono1 hp_pos z0 x) (mono1 hp_pos u1 w)) (mono1 hp_pos z0 z))
           = (fun _ w _ => ⟨w.val % p, Nat.mod_lt _ hp_pos⟩) := by
    funext x w z; rw [mono1_zero hp, mono1_one hp, mono1_zero hp, fpMul_one_l hp.1, fpMul_one_r hp.1]
  simpa [u1, z0, heq] using hsm

private theorem hasWeightedDeg_z0 {p : Nat} (hp : IsPrimeNat p) :
    HasWeightedDeg (by have := hp.1; omega) 1 (fun _ _ z => ⟨z.val % p, Nat.mod_lt _ (by have := hp.1; omega)⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let u1 : Fin (p * p) := ⟨1, one_lt_pp hp.1⟩
  let z0 : Fin (p * p) := ⟨0, Nat.mul_pos hp_pos hp_pos⟩
  have hsm := hasWeightedDeg_single_mono hp z0 z0 u1
  have heq : (fun x w z : Fin (p * p) => fpMul (fpMul (mono1 hp_pos z0 x) (mono1 hp_pos z0 w)) (mono1 hp_pos u1 z))
           = (fun _ _ z => ⟨z.val % p, Nat.mod_lt _ hp_pos⟩) := by
    funext x w z; rw [mono1_zero hp, mono1_zero hp, mono1_one hp, fpMul_one_l hp.1, fpMul_one_l hp.1]
  simpa [u1, z0, heq] using hsm

private theorem hasWeightedDeg_x1 {p : Nat} (hp : IsPrimeNat p) :
    HasWeightedDeg (by have := hp.1; omega) p (fun x _ _ => ⟨x.val / p, Nat.div_lt_of_lt_mul x.isLt⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let up : Fin (p * p) := ⟨p, p_lt_pp hp.1⟩
  let z0 : Fin (p * p) := ⟨0, Nat.mul_pos hp_pos hp_pos⟩
  have hsm := hasWeightedDeg_single_mono hp up z0 z0
  have heq : (fun x w z : Fin (p * p) => fpMul (fpMul (mono1 hp_pos up x) (mono1 hp_pos z0 w)) (mono1 hp_pos z0 z))
           = (fun x _ _ => ⟨x.val / p, Nat.div_lt_of_lt_mul x.isLt⟩) := by
    funext x w z; rw [mono1_p hp, mono1_zero hp, mono1_zero hp, fpMul_one_r hp.1, fpMul_one_r hp.1]
  simpa [up, z0, heq] using hsm

private theorem hasWeightedDeg_w1 {p : Nat} (hp : IsPrimeNat p) :
    HasWeightedDeg (by have := hp.1; omega) p (fun _ w _ => ⟨w.val / p, Nat.div_lt_of_lt_mul w.isLt⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let up : Fin (p * p) := ⟨p, p_lt_pp hp.1⟩
  let z0 : Fin (p * p) := ⟨0, Nat.mul_pos hp_pos hp_pos⟩
  have hsm := hasWeightedDeg_single_mono hp z0 up z0
  have heq : (fun x w z : Fin (p * p) => fpMul (fpMul (mono1 hp_pos z0 x) (mono1 hp_pos up w)) (mono1 hp_pos z0 z))
           = (fun _ w _ => ⟨w.val / p, Nat.div_lt_of_lt_mul w.isLt⟩) := by
    funext x w z; rw [mono1_zero hp, mono1_p hp, mono1_zero hp, fpMul_one_l hp.1, fpMul_one_r hp.1]
  simpa [up, z0, heq] using hsm

private theorem hasWeightedDeg_z1 {p : Nat} (hp : IsPrimeNat p) :
    HasWeightedDeg (by have := hp.1; omega) p (fun _ _ z => ⟨z.val / p, Nat.div_lt_of_lt_mul z.isLt⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  let up : Fin (p * p) := ⟨p, p_lt_pp hp.1⟩
  let z0 : Fin (p * p) := ⟨0, Nat.mul_pos hp_pos hp_pos⟩
  have hsm := hasWeightedDeg_single_mono hp z0 z0 up
  have heq : (fun x w z : Fin (p * p) => fpMul (fpMul (mono1 hp_pos z0 x) (mono1 hp_pos z0 w)) (mono1 hp_pos up z))
           = (fun _ _ z => ⟨z.val / p, Nat.div_lt_of_lt_mul z.isLt⟩) := by
    funext x w z; rw [mono1_zero hp, mono1_zero hp, mono1_p hp, fpMul_one_l hp.1, fpMul_one_l hp.1]
  simpa [up, z0, heq] using hsm

/-- Fermat indicator over `𝔽_p`: `1 - a^{p-1} = 1` if `a = 0` else `0`. -/
theorem fp_indicator_zero {p : Nat} (hp : IsPrimeNat p) (a : Fin p) :
    fpSub ⟨1, hp.1⟩ (fpPow (by have := hp.1; omega) a (p - 1)) =
    if a.val = 0 then ⟨1, hp.1⟩ else ⟨0, by have := hp.1; omega⟩ := by
  have hp_pos : 0 < p := by have := hp.1; omega
  by_cases ha : a.val = 0
  · simp only [ha, ↓reduceIte]
    apply Fin.ext; unfold fpSub; dsimp; rw [fpPow_val, ha, Nat.zero_pow (by have := hp.1; omega), Nat.zero_mod]
    rw [Nat.sub_zero, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp.1]
  · simp only [ha, ↓reduceIte]
    have hpow1 : (fpPow hp_pos a (p - 1)).val = 1 := by
      have hinv := fpMul_inv_self hp a ha
      unfold fpMul fpInv at hinv; dsimp at hinv
      rw [fpPow_val] at hinv ⊢
      let av := a.val
      change (av ^ (p - 1)) % p = 1
      change (av * (av ^ (p - 2) % p)) % p = 1 at hinv
      have h1 : (av * (av ^ (p - 2) % p)) % p = (av ^ (p - 1)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hp1 : p - 1 = (p - 2) + 1 := by have := hp.1; omega
        rw [hp1, Nat.pow_succ, Nat.mul_comm]
      rwa [← h1]
    apply Fin.ext; unfold fpSub; dsimp; rw [hpow1]
    have : 1 + (p - 1) = p := by have := hp.1; omega
    rw [this, Nat.mod_self]

/-- Lagrange interpolation over `𝔽_p`: EVERY univariate function of `F(x, w, z)` with `HasWeightedDeg 1 F`
    has `HasWeightedDeg (p - 1) (fun x w z => g (F x w z))`! -/
private theorem hasWeightedDeg_univar {p : Nat} (hp : IsPrimeNat p)
    (g : Fin p → Fin p)
    {F : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p}
    (hF : HasWeightedDeg (by have := hp.1; omega) 1 F) :
    HasWeightedDeg (by have := hp.1; omega) (p - 1) (fun x w z => g (F x w z)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hlag : (fun x w z => g (F x w z)) =
      fun x w z => fpSum hp_pos (fun u : Fin p =>
        fpMul (g u) (fpSub ⟨1, hp.1⟩ (fpPow hp_pos (fpSub (F x w z) u) (p - 1)))) := by
    funext x w z
    rw [fpSum_single hp_pos (F x w z) _ (fun u hu => by
      have hne : (fpSub (F x w z) u).val ≠ 0 := fun h0 => by
        have hsub0 : fpSub (F x w z) u = ⟨0, hp_pos⟩ := Fin.ext h0
        have heq := fpSub_add_cancel_r (F x w z) u
        rw [hsub0, fpAdd_zero_l] at heq; exact hu heq
      rw [fp_indicator_zero hp]
      simp only [hne, ↓reduceIte, fpMul_zero_r])]
    have h0 : (fpSub (F x w z) (F x w z)).val = 0 := by
      unfold fpSub; dsimp
      have : (F x w z).val + (p - (F x w z).val) = p := by have := (F x w z).isLt; omega
      rw [this, Nat.mod_self]
    rw [fp_indicator_zero hp]
    simp only [h0, ↓reduceIte, fpMul_one_r hp.1]
  rw [hlag]
  apply hasWeightedDeg_fpSum hp; intro u
  apply hasWeightedDeg_scale hp_pos
  have hsub := hasWeightedDeg_sub hp_pos hF (hasWeightedDeg_const hp u)
  have hmax1 : Nat.max 1 0 = 1 := rfl
  rw [hmax1] at hsub
  have hpow := hasWeightedDeg_pow hp hsub (p - 1)
  rw [Nat.mul_one] at hpow
  have h1 := hasWeightedDeg_sub hp_pos (hasWeightedDeg_const hp ⟨1, hp.1⟩) hpow
  have hmax2 : Nat.max 0 (p - 1) = p - 1 := Nat.zero_max (p - 1)
  rwa [hmax2] at h1

/-- **Key 1-Coordinate Indicator Theorem**: for EVERY prime `p`, the indicator
    `ind1 x w z := if (x + w + z) % p² = 0 then 1 else 0` has weighted degree `≤ p² - 1`! -/
theorem ind1_hasWeightedDeg {p : Nat} (hp : IsPrimeNat p) :
    HasWeightedDeg (by have := hp.1; omega) (p * p - 1)
      (fun x w z : Fin (p * p) =>
        if (x.val + w.val + z.val) % (p * p) = 0 then ⟨1, hp.1⟩ else ⟨0, by have := hp.1; omega⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2 : 2 ≤ p := hp.1
  let x0 : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun x _ _ => ⟨x.val % p, Nat.mod_lt _ hp_pos⟩
  let w0 : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun _ w _ => ⟨w.val % p, Nat.mod_lt _ hp_pos⟩
  let z0 : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun _ _ z => ⟨z.val % p, Nat.mod_lt _ hp_pos⟩
  let x1 : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun x _ _ => ⟨x.val / p, Nat.div_lt_of_lt_mul x.isLt⟩
  let w1 : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun _ w _ => ⟨w.val / p, Nat.div_lt_of_lt_mul w.isLt⟩
  let z1 : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p := fun _ _ z => ⟨z.val / p, Nat.div_lt_of_lt_mul z.isLt⟩
  let s0 := fun x w z => fpAdd (fpAdd (x0 x w z) (w0 x w z)) (z0 x w z)
  let Qp : Fin p → Fin p := fun a => ⟨fermatQuot p a.val % p, Nat.mod_lt _ hp_pos⟩
  let bCross : (Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p) →
               (Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p) →
               (Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p) :=
    fun A B x w z => fpSum hp_pos (fun i : Fin (p - 1) =>
      fpMul ⟨(natChoose p (i.val + 1) / p) % p, Nat.mod_lt _ hp_pos⟩
        (fpMul (fpPow hp_pos (A x w z) (i.val + 1)) (fpPow hp_pos (B x w z) (p - (i.val + 1)))))
  let Sp := fun x w z => fpAdd (bCross (fun x w z => fpAdd (x0 x w z) (w0 x w z)) z0 x w z)
                               (bCross x0 w0 x w z)
  let s1 := fun x w z =>
    fpSub (fpAdd (fpAdd (x1 x w z) (w1 x w z)) (z1 x w z))
          (fpAdd (fpAdd (fpAdd (Qp (x0 x w z)) (Qp (w0 x w z))) (Qp (z0 x w z))) (Sp x w z))
  let P1 := fun x w z =>
    fpMul (fpSub ⟨1, hp.1⟩ (fpPow hp_pos (s0 x w z) (p - 1)))
          (fpSub ⟨1, hp.1⟩ (fpPow hp_pos (s1 x w z) (p - 1)))
  have hP1_eq : P1 = fun x w z : Fin (p * p) =>
      if (x.val + w.val + z.val) % (p * p) = 0 then ⟨1, hp.1⟩ else ⟨0, hp_pos⟩ := by
    funext x w z
    unfold P1
    rw [fp_indicator_zero hp (s0 x w z), fp_indicator_zero hp (s1 x w z)]
    have hs0_val : (s0 x w z).val = (x.val % p + w.val % p + z.val % p) % p := by
      unfold s0 fpAdd x0 w0 z0; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum_decomp : x.val + w.val + z.val =
        (x.val % p + w.val % p + z.val % p) + p * (x.val / p + w.val / p + z.val / p) := by
      have hx := Nat.div_add_mod x.val p
      have hw := Nat.div_add_mod w.val p
      have hz := Nat.div_add_mod z.val p
      grind
    by_cases h0 : (x.val % p + w.val % p + z.val % p) % p = 0
    · have hs0_0 : (s0 x w z).val = 0 := by rw [hs0_val]; exact h0
      simp only [hs0_0, ↓reduceIte]
      let c := (x.val % p + w.val % p + z.val % p) / p
      have hc_eq : x.val % p + w.val % p + z.val % p = p * c :=
        (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
      have hcarry := all_prime_carry_poly_identity hp (x.val % p) (w.val % p) (z.val % p) c hc_eq
      have hbCross_val : ∀ (A B : Fin (p * p) → Fin (p * p) → Fin (p * p) → Fin p) (a b : Nat),
          (A x w z).val = a % p → (B x w z).val = b % p →
          (bCross A B x w z).val = binomCross p a b % p := by
        intro A B a b hA hB
        unfold bCross binomCross
        rw [fpSum_val]
        have hcongr : ∀ {k : Nat} (u v : Fin k → Nat), (∀ i, u i % p = v i % p) → natSum u % p = natSum v % p := by
          intro k; induction k with
          | zero => intros; rfl
          | succ k ih =>
            intro u v huv; simp only [natSum]
            rw [Nat.add_mod, ih _ _ (fun i => huv i.castSucc), huv (Fin.last k), ← Nat.add_mod]
        apply hcongr; intro i
        unfold fpMul; dsimp
        rw [fpPow_val, fpPow_val, hA, hB]
        have hpow_mod : ∀ (u k : Nat), ((u % p) ^ k) % p = (u ^ k) % p := by
          intro u k; induction k with
          | zero => rfl
          | succ n ihn => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihn, Nat.mod_mod, ← Nat.mul_mod]
        rw [hpow_mod a (i.val + 1), hpow_mod b (p - (i.val + 1)), Nat.mod_mod]
        have htri : ∀ u v t : Nat, ((u % p) * ((v % p * (t % p)) % p)) % p = (u * v * t) % p := fun u v t => by
          have hvt : (v % p * (t % p)) % p = (v * t) % p := (Nat.mul_mod v t p).symm
          rw [hvt, ← Nat.mul_mod u (v * t) p, Nat.mul_assoc]
        exact htri (natChoose p (i.val + 1) / p) (a ^ (i.val + 1)) (b ^ (p - (i.val + 1)))
      have hSp_val : (Sp x w z).val = carryCrossNat p (x.val % p) (w.val % p) (z.val % p) % p := by
        have hS1 := hbCross_val (fun x w z => fpAdd (x0 x w z) (w0 x w z)) z0 (x.val % p + w.val % p) (z.val % p)
            (by unfold fpAdd x0 w0; dsimp) (by unfold z0; dsimp; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)).symm)
        have hS2 := hbCross_val x0 w0 (x.val % p) (w.val % p)
            (by unfold x0; dsimp; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)).symm)
            (by unfold w0; dsimp; exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)).symm)
        change ((bCross (fun x w z => fpAdd (x0 x w z) (w0 x w z)) z0 x w z).val + (bCross x0 w0 x w z).val) % p
             = (binomCross p (x.val % p + w.val % p) (z.val % p) + binomCross p (x.val % p) (w.val % p)) % p
        rw [hS1, hS2, ← Nat.add_mod]
      have hs1_val : (s1 x w z).val = (x.val / p + w.val / p + z.val / p + c) % p := by
        unfold s1 fpSub fpAdd Qp x0 w0 z0 x1 w1 z1; dsimp
        rw [hSp_val]
        let A1 := x.val / p + w.val / p + z.val / p
        let K := fermatQuot p (x.val % p) + fermatQuot p (w.val % p) + fermatQuot p (z.val % p) +
                 carryCrossNat p (x.val % p) (w.val % p) (z.val % p)
        have hL1 : ((x.val / p + w.val / p) % p + z.val / p) % p = A1 % p := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hR1 : (((fermatQuot p (x.val % p) % p + fermatQuot p (w.val % p) % p) % p +
                     fermatQuot p (z.val % p) % p) % p +
                    carryCrossNat p (x.val % p) (w.val % p) (z.val % p) % p) % p = K % p := by
          have ha : (fermatQuot p (x.val % p) % p + fermatQuot p (w.val % p) % p) % p
                  = (fermatQuot p (x.val % p) + fermatQuot p (w.val % p)) % p := by
            rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [ha]
          have hb : ((fermatQuot p (x.val % p) + fermatQuot p (w.val % p)) % p + fermatQuot p (z.val % p) % p) % p
                  = (fermatQuot p (x.val % p) + fermatQuot p (w.val % p) + fermatQuot p (z.val % p)) % p := by
            rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hb, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hL1, hR1]
        have hcK : (c + K) % p = 0 := by
          have : c + K = c + fermatQuot p (x.val % p) + fermatQuot p (w.val % p) + fermatQuot p (z.val % p) +
                         carryCrossNat p (x.val % p) (w.val % p) (z.val % p) := by omega
          rw [this]; exact hcarry
        have hnegK : (p - K % p) % p = c % p := by
          have h1 : (c + K) % p = (c % p + K % p) % p := Nat.add_mod c K p
          rw [hcK] at h1
          have hc_lt := Nat.mod_lt c hp_pos
          have hK_lt := Nat.mod_lt K hp_pos
          by_cases hK0 : K % p = 0
          · rw [hK0, Nat.add_zero, Nat.mod_mod] at h1
            rw [hK0, Nat.sub_zero, Nat.mod_self, ← h1]
          · have hsum_p : c % p + K % p = p := by
              by_cases hlt : c % p + K % p < p
              · rw [Nat.mod_eq_of_lt hlt] at h1; omega
              · have hlt2 : c % p + K % p - p < p := by omega
                have hst : (c % p + K % p) % p = c % p + K % p - p := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
                rw [hst] at h1; omega
            have : p - K % p = c % p := by omega
            rw [this, Nat.mod_mod]
        rw [Nat.add_mod, Nat.mod_mod, hnegK, ← Nat.add_mod]
      have htot_eq : x.val + w.val + z.val = p * (x.val / p + w.val / p + z.val / p + c) := by
        rw [hsum_decomp, hc_eq]; grind
      have hiff : (x.val + w.val + z.val) % (p * p) = 0 ↔ (s1 x w z).val = 0 := by
        rw [htot_eq, hs1_val]
        constructor
        · intro h
          rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
          have hmul : p * (x.val / p + w.val / p + z.val / p + c) = p * (p * q) := by grind
          have heq := Nat.eq_of_mul_eq_mul_left hp_pos hmul
          rw [heq, Nat.mul_mod_right]
        · intro h
          rcases Nat.dvd_of_mod_eq_zero h with ⟨q, hq⟩
          rw [hq]; have : p * (p * q) = (p * p) * q := by grind
          rw [this, Nat.mul_mod_right]
      by_cases h1 : (s1 x w z).val = 0
      · simp only [h1, hiff.mpr h1, ↓reduceIte, fpMul_one_l hp.1]
      · have h1' : ¬ ((x.val + w.val + z.val) % (p * p) = 0) := fun hc => h1 (hiff.mp hc)
        simp only [h1, h1', ↓reduceIte, fpMul_zero_r]
    · have hs0_nz : (s0 x w z).val ≠ 0 := by rw [hs0_val]; exact h0
      have hpp_nz : (x.val + w.val + z.val) % (p * p) ≠ 0 := fun hpp => by
        rcases Nat.dvd_of_mod_eq_zero hpp with ⟨q, hq⟩
        have hmodp : (x.val + w.val + z.val) % p = 0 := by
          rw [hq]; have : p * p * q = p * (p * q) := by grind
          rw [this, Nat.mul_mod_right]
        rw [hsum_decomp, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at hmodp
        exact h0 hmodp
      simp only [hs0_nz, hpp_nz, ↓reduceIte, fpMul_zero_l]
  rw [← hP1_eq]
  have hx0 := hasWeightedDeg_x0 hp
  have hw0 := hasWeightedDeg_w0 hp
  have hz0 := hasWeightedDeg_z0 hp
  have hx1 := hasWeightedDeg_x1 hp
  have hw1 := hasWeightedDeg_w1 hp
  have hz1 := hasWeightedDeg_z1 hp
  have hmax_self : ∀ d : Nat, Nat.max d d = d := fun d => by simp
  have hs0_deg : HasWeightedDeg hp_pos 1 s0 := by
    have h1 := hasWeightedDeg_add hp_pos hx0 hw0; rw [hmax_self] at h1
    have h2 := hasWeightedDeg_add hp_pos h1 hz0; rwa [hmax_self] at h2
  have hbCross_deg : ∀ {A B}, HasWeightedDeg hp_pos 1 A → HasWeightedDeg hp_pos 1 B →
      HasWeightedDeg hp_pos p (bCross A B) := by
    intro A B hA hB
    apply hasWeightedDeg_fpSum hp; intro i
    apply hasWeightedDeg_scale hp_pos
    have h1 := hasWeightedDeg_pow hp hA (i.val + 1)
    have h2 := hasWeightedDeg_pow hp hB (p - (i.val + 1))
    rw [Nat.mul_one] at h1 h2
    have h3 := hasWeightedDeg_mul hp h1 h2
    have hsum : (i.val + 1) + (p - (i.val + 1)) = p := by have := i.isLt; omega
    rwa [hsum] at h3
  have hSp_deg : HasWeightedDeg hp_pos p Sp := by
    have hx0w0 : HasWeightedDeg hp_pos 1 (fun x w z => fpAdd (x0 x w z) (w0 x w z)) := by
      have h := hasWeightedDeg_add hp_pos hx0 hw0; rwa [hmax_self] at h
    have h1 := hbCross_deg hx0w0 hz0
    have h2 := hbCross_deg hx0 hw0
    have h3 := hasWeightedDeg_add hp_pos h1 h2; rwa [hmax_self] at h3
  have hQp_x0 := hasWeightedDeg_mono hp_pos (by omega : p - 1 ≤ p) (hasWeightedDeg_univar hp Qp hx0)
  have hQp_w0 := hasWeightedDeg_mono hp_pos (by omega : p - 1 ≤ p) (hasWeightedDeg_univar hp Qp hw0)
  have hQp_z0 := hasWeightedDeg_mono hp_pos (by omega : p - 1 ≤ p) (hasWeightedDeg_univar hp Qp hz0)
  have hs1_deg : HasWeightedDeg hp_pos p s1 := by
    have hl : HasWeightedDeg hp_pos p (fun x w z => fpAdd (fpAdd (x1 x w z) (w1 x w z)) (z1 x w z)) := by
      have h1 := hasWeightedDeg_add hp_pos hx1 hw1; rw [hmax_self] at h1
      have h2 := hasWeightedDeg_add hp_pos h1 hz1; rwa [hmax_self] at h2
    have hr : HasWeightedDeg hp_pos p (fun x w z => fpAdd (fpAdd (fpAdd (Qp (x0 x w z)) (Qp (w0 x w z))) (Qp (z0 x w z))) (Sp x w z)) := by
      have h1 := hasWeightedDeg_add hp_pos hQp_x0 hQp_w0; rw [hmax_self] at h1
      have h2 := hasWeightedDeg_add hp_pos h1 hQp_z0; rw [hmax_self] at h2
      have h3 := hasWeightedDeg_add hp_pos h2 hSp_deg; rwa [hmax_self] at h3
    have hs := hasWeightedDeg_sub hp_pos hl hr; rwa [hmax_self] at hs
  have hF1 : HasWeightedDeg hp_pos (p - 1) (fun x w z => fpSub ⟨1, hp.1⟩ (fpPow hp_pos (s0 x w z) (p - 1))) := by
    have hpow := hasWeightedDeg_pow hp hs0_deg (p - 1); rw [Nat.mul_one] at hpow
    have hsub := hasWeightedDeg_sub hp_pos (hasWeightedDeg_const hp ⟨1, hp.1⟩) hpow
    have hm : Nat.max 0 (p - 1) = p - 1 := Nat.zero_max (p - 1)
    rwa [hm] at hsub
  have hF2 : HasWeightedDeg hp_pos ((p - 1) * p) (fun x w z => fpSub ⟨1, hp.1⟩ (fpPow hp_pos (s1 x w z) (p - 1))) := by
    have hpow := hasWeightedDeg_pow hp hs1_deg (p - 1)
    have hsub := hasWeightedDeg_sub hp_pos (hasWeightedDeg_const hp ⟨1, hp.1⟩) hpow
    have hm : Nat.max 0 ((p - 1) * p) = (p - 1) * p := Nat.zero_max _
    rwa [hm] at hsub
  have hprod := hasWeightedDeg_mul hp hF1 hF2
  have hdeg_eq : (p - 1) + (p - 1) * p = p * p - 1 := by
    have : (p - 1) + (p - 1) * p = (p - 1) * (p + 1) := by grind
    have h2 : (p - 1) * (p + 1) + 1 = p * p := by
      cases p with | zero => omega | succ r => simp only [Nat.succ_sub_one]; grind
    omega
  rwa [hdeg_eq] at hprod

/-- Exact counting function `N_m(n) = #{v ∈ {0, ..., m - 1}^n : 3 · ∑ v_i ≤ (m - 1) · n}`. -/
def lowWeightList (m n : Nat) : List (Fin n → Fin m) :=
  (vecSpaceList m n).filter (fun u => decide (3 * vecWeight u ≤ (m - 1) * n))

def weightCount (m n : Nat) : Nat := (lowWeightList m n).length

private theorem fpFold_add {α : Type} {p : Nat} (hp_pos : 0 < p) (L : List α) (f : α → Fin p) (acc : Fin p) :
    (L.map f).foldl fpAdd acc = fpAdd acc ((L.map f).foldl fpAdd ⟨0, hp_pos⟩) := by
  induction L generalizing acc with
  | nil => exact (fpAdd_zero_r hp_pos acc).symm
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih (fpAdd acc (f a)), ih (fpAdd ⟨0, hp_pos⟩ (f a)), fpAdd_zero_l, fpAdd_assoc]

private theorem fpFold_add2 {α : Type} {p : Nat} (hp_pos : 0 < p) (L : List α) (f g : α → Fin p) :
    (L.map (fun a => fpAdd (f a) (g a))).foldl fpAdd ⟨0, hp_pos⟩ =
    fpAdd ((L.map f).foldl fpAdd ⟨0, hp_pos⟩) ((L.map g).foldl fpAdd ⟨0, hp_pos⟩) := by
  induction L with
  | nil => exact (fpAdd_zero_l hp_pos _).symm
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, fpAdd_zero_l]
    rw [fpFold_add hp_pos t (fun a => fpAdd (f a) (g a)),
        fpFold_add hp_pos t f, fpFold_add hp_pos t g, ih]
    rw [fpAdd_assoc, ← fpAdd_assoc (g a), fpAdd_comm (g a),
        fpAdd_assoc ((t.map f).foldl fpAdd ⟨0, hp_pos⟩), ← fpAdd_assoc]

private theorem fpFold_mul_r {α : Type} {p : Nat} (hp_pos : 0 < p) (L : List α) (f : α → Fin p) (c : Fin p) :
    fpMul ((L.map f).foldl fpAdd ⟨0, hp_pos⟩) c = (L.map (fun x => fpMul (f x) c)).foldl fpAdd ⟨0, hp_pos⟩ := by
  induction L with
  | nil => exact fpMul_zero_l hp_pos c
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, fpAdd_zero_l]
    rw [fpFold_add hp_pos t f, fpFold_add hp_pos t (fun x => fpMul (f x) c), fpMul_add_r, ih]

private theorem fpFold_mul_l {α : Type} {p : Nat} (hp_pos : 0 < p) (L : List α) (c : Fin p) (f : α → Fin p) :
    fpMul c ((L.map f).foldl fpAdd ⟨0, hp_pos⟩) = (L.map (fun x => fpMul c (f x))).foldl fpAdd ⟨0, hp_pos⟩ := by
  rw [fpMul_comm, fpFold_mul_r]; congr 1; apply List.map_congr_left; intro x _; exact fpMul_comm _ _

private theorem fpFold_flatMap {α β : Type} {p : Nat} (hp_pos : 0 < p) (L : List α) (g : α → List β) (F : β → Fin p) :
    ((L.flatMap g).map F).foldl fpAdd ⟨0, hp_pos⟩ =
    (L.map (fun a => ((g a).map F).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
  have hfold_append : ∀ (A B : List β),
      ((A ++ B).map F).foldl fpAdd ⟨0, hp_pos⟩ =
      fpAdd ((A.map F).foldl fpAdd ⟨0, hp_pos⟩) ((B.map F).foldl fpAdd ⟨0, hp_pos⟩) := fun A B => by
    rw [List.map_append, List.foldl_append, fpFold_add]
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_cons, List.foldl_cons, fpAdd_zero_l]
    rw [hfold_append, ih]
    exact (fpFold_add hp_pos t (fun a => ((g a).map F).foldl fpAdd ⟨0, hp_pos⟩)
      (((g a).map F).foldl fpAdd ⟨0, hp_pos⟩)).symm

private theorem fpFold_finRange {p : Nat} (hp_pos : 0 < p) :
    ∀ {m : Nat} (f : Fin m → Fin p),
      ((List.finRange m).map f).foldl fpAdd ⟨0, hp_pos⟩ = fpSum hp_pos f
  | 0, _ => rfl
  | m + 1, f => by
    have hstep : ((List.finRange (m + 1)).map f).foldl fpAdd ⟨0, hp_pos⟩
               = fpAdd (((List.finRange m).map (fun i : Fin m => f i.castSucc)).foldl fpAdd ⟨0, hp_pos⟩) (f (Fin.last m)) := by
      rw [List.finRange_succ_last, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
          List.foldl_cons, List.foldl_nil]
      have hmm : List.map f (List.map Fin.castSucc (List.finRange m)) =
                 List.map (fun i : Fin m => f i.castSucc) (List.finRange m) := List.map_map
      rw [hmm]
    rw [hstep]; simp only [fpSum, fpFold_finRange hp_pos (fun i : Fin m => f i.castSucc)]

private theorem fpFold_swap {α β : Type} {p : Nat} (hp_pos : 0 < p) (A : List α) (B : List β) (F : α → β → Fin p) :
    (A.map (fun a => (B.map (fun b => F a b)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ =
    (B.map (fun b => (A.map (fun a => F a b)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.foldl_nil]
    have hz : ∀ (L : List β), (L.map (fun _ => (⟨0, hp_pos⟩ : Fin p))).foldl fpAdd ⟨0, hp_pos⟩ = ⟨0, hp_pos⟩ := by
      intro L; induction L with | nil => rfl | cons _ t iht => simp only [List.map_cons, List.foldl_cons]; rw [fpAdd_zero_l, iht]
    exact (hz B).symm
  | cons a t ih =>
    simp only [List.map_cons, List.foldl_cons, fpAdd_zero_l]
    rw [fpFold_add hp_pos t (fun a => (B.map (fun b => F a b)).foldl fpAdd ⟨0, hp_pos⟩), ih, ← fpFold_add2]
    congr 1; apply List.map_congr_left; intro b _
    exact (fpFold_add hp_pos t (fun a => F a b) (F a b)).symm

/-- Exact `n`-coordinate weighted monomial expansion:
    `∏_{i=0}^{n-1} ind1 (x i) (w i) (z i)` is a linear combination over `(u, v, t)` with
    `vecWeight u + vecWeight v + vecWeight t ≤ (p² - 1) * n`. -/
private theorem prod_ind1_weighted_expansion {p : Nat} (hp : IsPrimeNat p) :
    ∀ n : Nat, ∃ C : (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → Fin p,
      (∀ u v t : Fin n → Fin (p * p),
        (p * p - 1) * n < vecWeight u + vecWeight v + vecWeight t → C u v t = ⟨0, by have := hp.1; omega⟩) ∧
      (∀ x w z : Fin n → Fin (p * p),
        (if ∀ i : Fin n, ((x i).val + (w i).val + (z i).val) % (p * p) = 0
         then ⟨1, hp.1⟩ else ⟨0, by have := hp.1; omega⟩) =
        ((vecSpaceList (p * p) n).map (fun u =>
          ((vecSpaceList (p * p) n).map (fun v =>
            ((vecSpaceList (p * p) n).map (fun t =>
              fpMul (C u v t) (fpMul (fpMul (monoN (by have := hp.1; omega) u x)
                                             (monoN (by have := hp.1; omega) v w))
                                     (monoN (by have := hp.1; omega) t z)))).foldl fpAdd ⟨0, by have := hp.1; omega⟩)).foldl fpAdd ⟨0, by have := hp.1; omega⟩)).foldl fpAdd ⟨0, by have := hp.1; omega⟩) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  rcases ind1_hasWeightedDeg hp with ⟨C1, hC1_deg, hC1_eval⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => ⟨1, hp.1⟩, fun u v t hgt => by exfalso; unfold vecWeight natSum at hgt; omega, fun x w z => ?_⟩
    simp only [vecSpaceList, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, monoN]
    have hall : ∀ i : Fin 0, ((x i).val + (w i).val + (z i).val) % (p * p) = 0 := fun i => Fin.elim0 i
    simp only [hall, implies_true, ↓reduceIte]
    have h1eq : (⟨1 % p, Nat.mod_lt _ hp_pos⟩ : Fin p) = ⟨1, hp.1⟩ := Fin.ext (Nat.mod_eq_of_lt hp.1)
    rw [h1eq, fpMul_one_r hp.1, fpMul_one_r hp.1, fpMul_one_r hp.1, fpAdd_zero_l, fpAdd_zero_l, fpAdd_zero_l]
  | succ n ih =>
    rcases ih with ⟨Cn, hCn_deg, hCn_eval⟩
    let C : (Fin (n + 1) → Fin (p * p)) → (Fin (n + 1) → Fin (p * p)) → (Fin (n + 1) → Fin (p * p)) → Fin p :=
      fun u v t => fpMul (Cn (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => t i.castSucc))
                         (C1 (u (Fin.last n)) (v (Fin.last n)) (t (Fin.last n)))
    refine ⟨C, fun u v t hgt => ?_, fun x w z => ?_⟩
    · have hsplit : (p * p - 1) * (n + 1) = (p * p - 1) * n + (p * p - 1) := by rw [Nat.mul_succ]
      have hw_split : ∀ a : Fin (n + 1) → Fin (p * p),
          vecWeight a = vecWeight (fun i : Fin n => a i.castSucc) + (a (Fin.last n)).val := fun _ => rfl
      rw [hsplit, hw_split u, hw_split v, hw_split t] at hgt
      by_cases h1 : (p * p - 1) * n <
          vecWeight (fun i : Fin n => u i.castSucc) + vecWeight (fun i : Fin n => v i.castSucc) + vecWeight (fun i : Fin n => t i.castSucc)
      · unfold C; rw [hCn_deg _ _ _ h1, fpMul_zero_l]
      · have h2 : p * p - 1 < (u (Fin.last n)).val + (v (Fin.last n)).val + (t (Fin.last n)).val := by omega
        unfold C; rw [hC1_deg _ _ _ h2, fpMul_zero_r]
    · let x' : Fin n → Fin (p * p) := fun i => x i.castSucc
      let w' : Fin n → Fin (p * p) := fun i => w i.castSucc
      let z' : Fin n → Fin (p * p) := fun i => z i.castSucc
      have hlhs : (if ∀ i : Fin (n + 1), ((x i).val + (w i).val + (z i).val) % (p * p) = 0
                   then ⟨1, hp.1⟩ else ⟨0, hp_pos⟩)
                = fpMul (if ∀ i : Fin n, ((x' i).val + (w' i).val + (z' i).val) % (p * p) = 0
                         then ⟨1, hp.1⟩ else ⟨0, hp_pos⟩)
                        (if ((x (Fin.last n)).val + (w (Fin.last n)).val + (z (Fin.last n)).val) % (p * p) = 0
                         then ⟨1, hp.1⟩ else ⟨0, hp_pos⟩) := by
        by_cases ha : ∀ i : Fin n, ((x' i).val + (w' i).val + (z' i).val) % (p * p) = 0
        · by_cases hb : ((x (Fin.last n)).val + (w (Fin.last n)).val + (z (Fin.last n)).val) % (p * p) = 0
          · have hall : ∀ i : Fin (n + 1), ((x i).val + (w i).val + (z i).val) % (p * p) = 0 := fun i => by
              by_cases hlt : i.val < n
              · exact ha ⟨i.val, hlt⟩
              · have heq : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
                rw [heq]; exact hb
            simp only [ha, hb, hall, implies_true, ↓reduceIte]; exact (fpMul_one_l hp.1 _).symm
          · have hnot : ¬ ∀ i : Fin (n + 1), ((x i).val + (w i).val + (z i).val) % (p * p) = 0 := fun hall => hb (hall (Fin.last n))
            simp only [ha, hb, hnot, implies_true, ↓reduceIte]; exact (fpMul_zero_r hp_pos _).symm
        · have hnot : ¬ ∀ i : Fin (n + 1), ((x i).val + (w i).val + (z i).val) % (p * p) = 0 := fun hall =>
            ha (fun i => hall i.castSucc)
          simp only [ha, hnot, ↓reduceIte]; exact (fpMul_zero_l hp_pos _).symm
      have hC1_last := hC1_eval (x (Fin.last n)) (w (Fin.last n)) (z (Fin.last n))
      dsimp only at hC1_last
      rw [hlhs, hCn_eval x' w' z', hC1_last]
      let Q1 := fpSum hp_pos (fun uL => fpSum hp_pos (fun vL => fpSum hp_pos (fun tL =>
        fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                   (mono1 hp_pos tL (z (Fin.last n)))))))
      change fpMul (((vecSpaceList (p * p) n).map (fun u' =>
          ((vecSpaceList (p * p) n).map (fun v' =>
            ((vecSpaceList (p * p) n).map (fun t' =>
              fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩) Q1 = _
      simp only [vecSpaceList]
      rw [fpFold_flatMap, fpFold_mul_r]
      congr 1; apply List.map_congr_left; intro u' _
      rw [fpFold_mul_r]
      have hrearr8 : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Fin p,
          fpMul (fpMul a1 a2) (fpMul (fpMul (fpMul b1 b2) (fpMul c1 c2)) (fpMul d1 d2)) =
          fpMul (fpMul a1 (fpMul (fpMul b1 c1) d1)) (fpMul a2 (fpMul (fpMul b2 c2) d2)) := by
        intro a1 b1 c1 d1 a2 b2 c2 d2
        have h4 : ∀ p1 q1 p2 q2 : Fin p, fpMul (fpMul p1 q1) (fpMul p2 q2) = fpMul (fpMul p1 p2) (fpMul q1 q2) := fun p1 q1 p2 q2 => by
          rw [fpMul_assoc, ← fpMul_assoc q1, fpMul_comm q1 p2, fpMul_assoc p2, ← fpMul_assoc]
        rw [h4 b1 b2 c1 c2, h4 (fpMul b1 c1) (fpMul b2 c2) d1 d2, h4 a1 a2]
      have hcs : ∀ (a' : Fin n → Fin (p * p)) (aL : Fin (p * p)),
          (fun i : Fin n => if h : (i.castSucc : Fin (n + 1)).val < n then a' ⟨(i.castSucc : Fin (n + 1)).val, h⟩ else aL) = a' := by
        intro a' aL; funext i; simp [i.isLt]
      have hls : ∀ (a' : Fin n → Fin (p * p)) (aL : Fin (p * p)),
          (if h : (Fin.last n).val < n then a' ⟨(Fin.last n).val, h⟩ else aL) = aL := by
        intro a' aL; simp
      have hinner : ∀ uL : Fin (p * p),
          (((vecSpaceList (p * p) n).flatMap (fun v' =>
            (List.finRange (p * p)).map (fun vL =>
              fun i : Fin (n + 1) => if h : i.val < n then v' ⟨i.val, h⟩ else vL))).map (fun v =>
            (((vecSpaceList (p * p) n).flatMap (fun t' =>
              (List.finRange (p * p)).map (fun tL =>
                fun i : Fin (n + 1) => if h : i.val < n then t' ⟨i.val, h⟩ else tL))).map (fun t =>
              fpMul (C (fun i => if h : i.val < n then u' ⟨i.val, h⟩ else uL) v t)
                (fpMul (fpMul (monoN hp_pos (fun i => if h : i.val < n then u' ⟨i.val, h⟩ else uL) x)
                              (monoN hp_pos v w)) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
          = ((vecSpaceList (p * p) n).map (fun v' =>
              ((List.finRange (p * p)).map (fun vL =>
                ((vecSpaceList (p * p) n).map (fun t' =>
                  ((List.finRange (p * p)).map (fun tL =>
                    fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                          (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                      (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
        intro uL
        rw [fpFold_flatMap]; congr 1; apply List.map_congr_left; intro v' _
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro vL _
        dsimp only [Function.comp_def]
        rw [fpFold_flatMap]; congr 1; apply List.map_congr_left; intro t' _
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro tL _
        dsimp only [Function.comp_def, C, monoN]
        rw [hcs u' uL, hcs v' vL, hcs t' tL, hls u' uL, hls v' vL, hls t' tL]
        exact hrearr8 _ _ _ _ _ _ _ _
      symm
      rw [List.map_map]
      have hstep1 : ((List.finRange (p * p)).map ((fun u =>
          (((vecSpaceList (p * p) n).flatMap (fun v' =>
            (List.finRange (p * p)).map (fun vL =>
              fun i : Fin (n + 1) => if h : i.val < n then v' ⟨i.val, h⟩ else vL))).map (fun v =>
            (((vecSpaceList (p * p) n).flatMap (fun t' =>
              (List.finRange (p * p)).map (fun tL =>
                fun i : Fin (n + 1) => if h : i.val < n then t' ⟨i.val, h⟩ else tL))).map (fun t =>
              fpMul (C u v t) (fpMul (fpMul (monoN hp_pos u x) (monoN hp_pos v w)) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩) ∘
          (fun uL i => if h : i.val < n then u' ⟨i.val, h⟩ else uL))).foldl fpAdd ⟨0, hp_pos⟩
          = ((List.finRange (p * p)).map (fun uL =>
              ((vecSpaceList (p * p) n).map (fun v' =>
                ((List.finRange (p * p)).map (fun vL =>
                  ((vecSpaceList (p * p) n).map (fun t' =>
                    ((List.finRange (p * p)).map (fun tL =>
                      fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                            (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                        (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
        congr 1; apply List.map_congr_left; intro uL _; exact hinner uL
      rw [hstep1, fpFold_swap]
      congr 1; apply List.map_congr_left; intro v' _
      have hswap_t : ∀ uL : Fin (p * p),
          ((List.finRange (p * p)).map (fun vL =>
            ((vecSpaceList (p * p) n).map (fun t' =>
              ((List.finRange (p * p)).map (fun tL =>
                fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                      (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                  (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
          = ((vecSpaceList (p * p) n).map (fun t' =>
              ((List.finRange (p * p)).map (fun vL =>
                ((List.finRange (p * p)).map (fun tL =>
                  fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                        (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                    (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ :=
        fun uL => fpFold_swap hp_pos _ _ _
      have hstep2 : ((List.finRange (p * p)).map (fun uL =>
            ((List.finRange (p * p)).map (fun vL =>
              ((vecSpaceList (p * p) n).map (fun t' =>
                ((List.finRange (p * p)).map (fun tL =>
                  fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                        (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                    (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
          = ((vecSpaceList (p * p) n).map (fun t' =>
              ((List.finRange (p * p)).map (fun uL =>
                ((List.finRange (p * p)).map (fun vL =>
                  ((List.finRange (p * p)).map (fun tL =>
                    fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                          (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                      (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
        have h1 : ((List.finRange (p * p)).map (fun uL =>
              ((List.finRange (p * p)).map (fun vL =>
                ((vecSpaceList (p * p) n).map (fun t' =>
                  ((List.finRange (p * p)).map (fun tL =>
                    fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                          (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                      (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
            = ((List.finRange (p * p)).map (fun uL =>
                ((vecSpaceList (p * p) n).map (fun t' =>
                  ((List.finRange (p * p)).map (fun vL =>
                    ((List.finRange (p * p)).map (fun tL =>
                      fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                            (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                        (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
          congr 1; apply List.map_congr_left; intro uL _; exact hswap_t uL
        rw [h1, fpFold_swap]
      rw [hstep2]
      conv => rhs; rw [fpFold_mul_r]
      congr 1; apply List.map_congr_left; intro t' _
      have hpull : ((List.finRange (p * p)).map (fun uL =>
            ((List.finRange (p * p)).map (fun vL =>
              ((List.finRange (p * p)).map (fun tL =>
                fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z')))
                      (fpMul (C1 uL vL tL) (fpMul (fpMul (mono1 hp_pos uL (x (Fin.last n))) (mono1 hp_pos vL (w (Fin.last n))))
                                                  (mono1 hp_pos tL (z (Fin.last n))))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
          = fpMul (fpMul (Cn u' v' t') (fpMul (fpMul (monoN hp_pos u' x') (monoN hp_pos v' w')) (monoN hp_pos t' z'))) Q1 := by
        unfold Q1
        rw [← fpFold_finRange, fpFold_mul_l]
        congr 1; apply List.map_congr_left; intro uL _
        rw [← fpFold_finRange, fpFold_mul_l]
        congr 1; apply List.map_congr_left; intro vL _
        rw [← fpFold_finRange, fpFold_mul_l]
      exact hpull

/-- **PILLAR 4C HEADLINE — Unconditional All-Odd-Prime Petrov–Pohoata / Speyer Slice-Rank Theorem
    on `(ℤ/p²ℤ)^n` (`∀` odd prime `p ≥ 3, ∀ n : Nat`)**:
    Every 3-AP-free subset `A ⊆ (ℤ/p²ℤ)^n` satisfies `A.length ≤ 3 * weightCount (p * p) n`. -/
theorem petrov_pohoata_all_prime_p2_slice_rank {p n : Nat} (hp : IsPrimeNat p) (_hodd : p % 2 = 1)
    (A : List (Fin n → Fin (p * p))) (hnd : A.Nodup) (hfree : Is3APFreeMod (p * p) n A) :
    A.length ≤ 3 * weightCount (p * p) n := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  let neg2 : (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) := fun y i =>
    ⟨(p * p - (2 * (y i).val) % (p * p)) % (p * p), Nat.mod_lt _ hp2_pos⟩
  let T : (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → Fin p :=
    fun x y z =>
      if ∀ i : Fin n, ((x i).val + (neg2 y i).val + (z i).val) % (p * p) = 0
      then ⟨1, hp.1⟩ else ⟨0, hp_pos⟩
  have hdiag : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      T x y z = if x = y ∧ y = z then ⟨1, hp.1⟩ else ⟨0, hp_pos⟩ := by
    intro x hx y hy z hz
    have hiff : (∀ i : Fin n, ((x i).val + (neg2 y i).val + (z i).val) % (p * p) = 0) ↔
                (∀ i : Fin n, ((x i).val + (z i).val) % (p * p) = (2 * (y i).val) % (p * p)) := by
      constructor <;> intro hall i
      · have hi := hall i; unfold neg2 at hi; dsimp at hi
        let s := (x i).val + (z i).val
        let b := (2 * (y i).val) % (p * p)
        have h1 : (s + (p * p - b)) % (p * p) = 0 := by
          have : ((x i).val + (p * p - b) % (p * p) + (z i).val) % (p * p) = (s + (p * p - b)) % (p * p) := by
            rw [Nat.add_mod, Nat.add_mod (x i).val, Nat.mod_mod, ← Nat.add_mod (x i).val, ← Nat.add_mod]
            congr 1; omega
          rwa [← this]
        have hb : b < p * p := Nat.mod_lt _ hp2_pos
        have hs : s % (p * p) < p * p := Nat.mod_lt _ hp2_pos
        rw [Nat.add_mod] at h1
        by_cases hb0 : b = 0
        · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod] at h1
          change s % (p * p) = b
          rw [hb0]; exact h1
        · have hsub_lt : p * p - b < p * p := by omega
          rw [Nat.mod_eq_of_lt hsub_lt] at h1
          by_cases hlt : s % (p * p) + (p * p - b) < p * p
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · have hlt2 : s % (p * p) + (p * p - b) - p * p < p * p := by omega
            have hst : (s % (p * p) + (p * p - b)) % (p * p) = s % (p * p) + (p * p - b) - p * p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            rw [hst] at h1
            change s % (p * p) = b; omega
      · have hi := hall i; unfold neg2; dsimp
        let b := (2 * (y i).val) % (p * p)
        have hb : b < p * p := Nat.mod_lt _ hp2_pos
        have h1 : ((x i).val + (p * p - b) % (p * p) + (z i).val) % (p * p) = ((x i).val + (z i).val + (p * p - b)) % (p * p) := by
          rw [Nat.add_mod, Nat.add_mod (x i).val, Nat.mod_mod, ← Nat.add_mod (x i).val, ← Nat.add_mod]
          congr 1; omega
        rw [h1, Nat.add_mod, hi]
        have h2 : ∀ u v : Nat, (u + v % (p * p)) % (p * p) = (u + v) % (p * p) := fun u v => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h3 : (b + (p * p - b) % (p * p)) % (p * p) = 0 := by
          rw [h2 b (p * p - b), Nat.add_sub_of_le (Nat.le_of_lt hb), Nat.mod_self]
        exact h3
    unfold T
    by_cases heq : x = y ∧ y = z
    · rcases heq with ⟨rfl, rfl⟩
      have htriv : ∀ i : Fin n, ((x i).val + (x i).val) % (p * p) = (2 * (x i).val) % (p * p) := fun i => by
        congr 1; omega
      have h1 := hiff.mpr htriv
      simp only [h1, implies_true, and_self, ↓reduceIte]
    · have hnot : ¬ (∀ i : Fin n, ((x i).val + (neg2 y i).val + (z i).val) % (p * p) = 0) := fun hall =>
        heq (hfree x hx y hy z hz (hiff.mp hall))
      simp only [heq, hnot, ↓reduceIte]
  rcases prod_ind1_weighted_expansion hp n with ⟨C, hC_deg, hC_eval⟩
  let L := lowWeightList (p * p) n
  let K := L.length
  let idxL : Fin K → Fin n → Fin (p * p) := fun q => L[q.val]
  let f : Fin K → (Fin n → Fin (p * p)) → Fin p := fun q x => monoN hp_pos (idxL q) x
  let h : Fin K → (Fin n → Fin (p * p)) → Fin p := fun q y => monoN hp_pos (idxL q) (neg2 y)
  let s : Fin K → (Fin n → Fin (p * p)) → Fin p := fun q z => monoN hp_pos (idxL q) z
  let g : Fin K → (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → Fin p := fun q y z =>
    ((vecSpaceList (p * p) n).map (fun v =>
      ((vecSpaceList (p * p) n).map (fun t =>
        fpMul (C (idxL q) v t) (fpMul (monoN hp_pos v (neg2 y)) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
  let r : Fin K → (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → Fin p := fun q x z =>
    ((vecSpaceList (p * p) n).map (fun u =>
      if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
      else ((vecSpaceList (p * p) n).map (fun t =>
        fpMul (C u (idxL q) t) (fpMul (monoN hp_pos u x) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
  let tF : Fin K → (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → Fin p := fun q x y =>
    ((vecSpaceList (p * p) n).map (fun u =>
      if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
      else ((vecSpaceList (p * p) n).map (fun v =>
        if 3 * vecWeight v ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
        else fpMul (C u v (idxL q)) (fpMul (monoN hp_pos u x) (monoN hp_pos v (neg2 y))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩
  have hdecomp : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      T x y z = fpAdd (fpAdd (fpSum hp_pos (fun q => fpMul (f q x) (g q y z)))
                             (fpSum hp_pos (fun q => fpMul (h q y) (r q x z))))
                      (fpSum hp_pos (fun q => fpMul (s q z) (tF q x y))) := by
    intro x _ y _ z _
    have hsum_L : ∀ (F : (Fin n → Fin (p * p)) → Fin p),
        fpSum hp_pos (fun q : Fin K => F (idxL q)) =
        ((vecSpaceList (p * p) n).map (fun u => if 3 * vecWeight u ≤ (p * p - 1) * n then F u else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
      intro F
      have hgen : ∀ (Ls : List (Fin n → Fin (p * p))),
          fpSum hp_pos (fun q : Fin Ls.length => F Ls[q.val]) = (Ls.map F).foldl fpAdd ⟨0, hp_pos⟩ := by
        intro Ls; induction Ls with
        | nil => rfl
        | cons a tl ih =>
          have hhead : ∀ {m : Nat} (u : Fin (m + 1) → Fin p),
              fpSum hp_pos u = fpAdd (u ⟨0, Nat.zero_lt_succ m⟩) (fpSum hp_pos (fun i : Fin m => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
            intro m u; apply Fin.ext; rw [fpSum_val]; unfold fpAdd; dsimp; rw [fpSum_val]
            rw [natSum_split_head, Nat.add_mod, Nat.mod_eq_of_lt (u ⟨0, Nat.zero_lt_succ m⟩).isLt]; rfl
          simp only [List.length_cons, List.map_cons, List.foldl_cons, fpAdd_zero_l]
          rw [hhead, fpFold_add hp_pos tl]
          exact congrArg (fpAdd (F a)) ih
      rw [hgen L]
      have hfilt : ∀ {α : Type} (Xs : List α) (P : α → Bool) (G : α → Fin p),
          ((Xs.filter P).map G).foldl fpAdd ⟨0, hp_pos⟩ =
          (Xs.map (fun x => if P x then G x else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
        intro α Xs P G; induction Xs with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.filter_cons, List.map_cons, List.foldl_cons]
          cases P a
          · simp only [Bool.false_eq_true, ↓reduceIte, fpAdd_zero_l]; exact ih
          · simp only [↓reduceIte, List.map_cons, List.foldl_cons, fpAdd_zero_l]
            rw [fpFold_add hp_pos (tl.filter P), fpFold_add hp_pos tl, ih]
      unfold L lowWeightList
      rw [hfilt]
      congr 1; apply List.map_congr_left; intro u _
      by_cases hle : 3 * vecWeight u ≤ (p * p - 1) * n <;> simp [hle]
    let Term : (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → (Fin n → Fin (p * p)) → Fin p :=
      fun u v t => fpMul (C u v t) (fpMul (fpMul (monoN hp_pos u x) (monoN hp_pos v (neg2 y))) (monoN hp_pos t z))
    have hrearr1 : ∀ u v t,
        fpMul (monoN hp_pos u x) (fpMul (C u v t) (fpMul (monoN hp_pos v (neg2 y)) (monoN hp_pos t z))) = Term u v t := by
      intro u v t; unfold Term
      rw [← fpMul_assoc, fpMul_comm (monoN hp_pos u x), fpMul_assoc, ← fpMul_assoc (monoN hp_pos u x)]
    have hrearr2 : ∀ u v t,
        fpMul (monoN hp_pos v (neg2 y)) (fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos t z))) = Term u v t := by
      intro u v t; unfold Term
      rw [← fpMul_assoc, fpMul_comm (monoN hp_pos v (neg2 y)), fpMul_assoc,
          ← fpMul_assoc (monoN hp_pos v (neg2 y)), fpMul_comm (monoN hp_pos v (neg2 y))]
    have hrearr3 : ∀ u v t,
        fpMul (monoN hp_pos t z) (fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos v (neg2 y)))) = Term u v t := by
      intro u v t; unfold Term
      rw [← fpMul_assoc, fpMul_comm (monoN hp_pos t z), fpMul_assoc, fpMul_comm (monoN hp_pos t z)]
    have hz : ∀ {α : Type} (Ls : List α), (Ls.map (fun _ => (⟨0, hp_pos⟩ : Fin p))).foldl fpAdd ⟨0, hp_pos⟩ = ⟨0, hp_pos⟩ := by
      intro α Ls; induction Ls with | nil => rfl | cons _ tl iht => simp only [List.map_cons, List.foldl_cons]; rw [fpAdd_zero_l, iht]
    have h1_sum : fpSum hp_pos (fun q => fpMul (f q x) (g q y z)) =
        ((vecSpaceList (p * p) n).map (fun u =>
          ((vecSpaceList (p * p) n).map (fun v =>
            ((vecSpaceList (p * p) n).map (fun t =>
              if 3 * vecWeight u ≤ (p * p - 1) * n then Term u v t else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
      dsimp only [f, g]
      rw [hsum_L (fun u => fpMul (monoN hp_pos u x) (((vecSpaceList (p * p) n).map (fun v =>
            ((vecSpaceList (p * p) n).map (fun t =>
              fpMul (C u v t) (fpMul (monoN hp_pos v (neg2 y)) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩))]
      congr 1; apply List.map_congr_left; intro u _
      by_cases hu : 3 * vecWeight u ≤ (p * p - 1) * n
      · simp only [hu, ↓reduceIte]
        rw [fpFold_mul_l]; congr 1; apply List.map_congr_left; intro v _
        rw [fpFold_mul_l]; congr 1; apply List.map_congr_left; intro t _; exact hrearr1 u v t
      · simp only [hu, ↓reduceIte]
        symm
        rw [show (vecSpaceList (p * p) n).map (fun v => ((vecSpaceList (p * p) n).map (fun _ => (⟨0, hp_pos⟩ : Fin p))).foldl fpAdd ⟨0, hp_pos⟩)
               = (vecSpaceList (p * p) n).map (fun _ => (⟨0, hp_pos⟩ : Fin p)) from List.map_congr_left (fun _ _ => hz _), hz]
    have h2_sum : fpSum hp_pos (fun q => fpMul (h q y) (r q x z)) =
        ((vecSpaceList (p * p) n).map (fun u =>
          ((vecSpaceList (p * p) n).map (fun v =>
            ((vecSpaceList (p * p) n).map (fun t =>
              if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ 3 * vecWeight v ≤ (p * p - 1) * n
              then Term u v t else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
      dsimp only [h, r]
      rw [hsum_L (fun v => fpMul (monoN hp_pos v (neg2 y)) (((vecSpaceList (p * p) n).map (fun u =>
            if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
            else ((vecSpaceList (p * p) n).map (fun t =>
              fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩))]
      have hpush : ∀ v, (if 3 * vecWeight v ≤ (p * p - 1) * n then
            fpMul (monoN hp_pos v (neg2 y)) (((vecSpaceList (p * p) n).map (fun u =>
              if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
              else ((vecSpaceList (p * p) n).map (fun t =>
                fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)
          else ⟨0, hp_pos⟩) =
          ((vecSpaceList (p * p) n).map (fun u =>
            ((vecSpaceList (p * p) n).map (fun t =>
              if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ 3 * vecWeight v ≤ (p * p - 1) * n
              then Term u v t else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
        intro v
        by_cases hv : 3 * vecWeight v ≤ (p * p - 1) * n
        · simp only [hv, and_true, ↓reduceIte]
          rw [fpFold_mul_l]; congr 1; apply List.map_congr_left; intro u _
          by_cases hu : 3 * vecWeight u ≤ (p * p - 1) * n
          · simp only [hu, not_true_eq_false, ↓reduceIte, fpMul_zero_r]; exact (hz _).symm
          · simp only [hu, not_false_eq_true, ↓reduceIte]
            rw [fpFold_mul_l]; congr 1; apply List.map_congr_left; intro t _; exact hrearr2 u v t
        · simp only [hv, and_false, ↓reduceIte]
          symm
          rw [show (vecSpaceList (p * p) n).map (fun u => ((vecSpaceList (p * p) n).map (fun _ => (⟨0, hp_pos⟩ : Fin p))).foldl fpAdd ⟨0, hp_pos⟩)
                 = (vecSpaceList (p * p) n).map (fun _ => (⟨0, hp_pos⟩ : Fin p)) from List.map_congr_left (fun _ _ => hz _), hz]
      have hm2 : (vecSpaceList (p * p) n).map (fun v => if 3 * vecWeight v ≤ (p * p - 1) * n then
            fpMul (monoN hp_pos v (neg2 y)) (((vecSpaceList (p * p) n).map (fun u =>
              if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
              else ((vecSpaceList (p * p) n).map (fun t =>
                fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos t z)))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)
          else ⟨0, hp_pos⟩)
          = (vecSpaceList (p * p) n).map (fun v => ((vecSpaceList (p * p) n).map (fun u =>
            ((vecSpaceList (p * p) n).map (fun t =>
              if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ 3 * vecWeight v ≤ (p * p - 1) * n
              then Term u v t else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩) :=
        List.map_congr_left (fun v _ => hpush v)
      rw [hm2]; exact fpFold_swap hp_pos _ _ _
    have h3_sum : fpSum hp_pos (fun q => fpMul (s q z) (tF q x y)) =
        ((vecSpaceList (p * p) n).map (fun u =>
          ((vecSpaceList (p * p) n).map (fun v =>
            ((vecSpaceList (p * p) n).map (fun t =>
              if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ ¬ (3 * vecWeight v ≤ (p * p - 1) * n) ∧ 3 * vecWeight t ≤ (p * p - 1) * n
              then Term u v t else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
      dsimp only [s, tF]
      rw [hsum_L (fun t => fpMul (monoN hp_pos t z) (((vecSpaceList (p * p) n).map (fun u =>
            if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
            else ((vecSpaceList (p * p) n).map (fun v =>
              if 3 * vecWeight v ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
              else fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos v (neg2 y))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩))]
      have hpush : ∀ t, (if 3 * vecWeight t ≤ (p * p - 1) * n then
            fpMul (monoN hp_pos t z) (((vecSpaceList (p * p) n).map (fun u =>
              if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
              else ((vecSpaceList (p * p) n).map (fun v =>
                if 3 * vecWeight v ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
                else fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos v (neg2 y))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)
          else ⟨0, hp_pos⟩) =
          ((vecSpaceList (p * p) n).map (fun u =>
            ((vecSpaceList (p * p) n).map (fun v =>
              if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ ¬ (3 * vecWeight v ≤ (p * p - 1) * n) ∧ 3 * vecWeight t ≤ (p * p - 1) * n
              then Term u v t else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩ := by
        intro t
        by_cases ht : 3 * vecWeight t ≤ (p * p - 1) * n
        · simp only [ht, and_true, ↓reduceIte]
          rw [fpFold_mul_l]; congr 1; apply List.map_congr_left; intro u _
          by_cases hu : 3 * vecWeight u ≤ (p * p - 1) * n
          · simp only [hu, not_true_eq_false, false_and, ↓reduceIte, fpMul_zero_r]; exact (hz _).symm
          · simp only [hu, not_false_eq_true, true_and, ↓reduceIte]
            rw [fpFold_mul_l]; congr 1; apply List.map_congr_left; intro v _
            by_cases hv : 3 * vecWeight v ≤ (p * p - 1) * n
            · simp only [hv, not_true_eq_false, ↓reduceIte, fpMul_zero_r]
            · simp only [hv, not_false_eq_true, ↓reduceIte]; exact hrearr3 u v t
        · simp only [ht, and_false, ↓reduceIte]
          symm
          rw [show (vecSpaceList (p * p) n).map (fun u => ((vecSpaceList (p * p) n).map (fun _ => (⟨0, hp_pos⟩ : Fin p))).foldl fpAdd ⟨0, hp_pos⟩)
                 = (vecSpaceList (p * p) n).map (fun _ => (⟨0, hp_pos⟩ : Fin p)) from List.map_congr_left (fun _ _ => hz _), hz]
      have hm3 : (vecSpaceList (p * p) n).map (fun t => if 3 * vecWeight t ≤ (p * p - 1) * n then
            fpMul (monoN hp_pos t z) (((vecSpaceList (p * p) n).map (fun u =>
              if 3 * vecWeight u ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
              else ((vecSpaceList (p * p) n).map (fun v =>
                if 3 * vecWeight v ≤ (p * p - 1) * n then ⟨0, hp_pos⟩
                else fpMul (C u v t) (fpMul (monoN hp_pos u x) (monoN hp_pos v (neg2 y))))).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)
          else ⟨0, hp_pos⟩)
          = (vecSpaceList (p * p) n).map (fun t => ((vecSpaceList (p * p) n).map (fun u =>
            ((vecSpaceList (p * p) n).map (fun v =>
              if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ ¬ (3 * vecWeight v ≤ (p * p - 1) * n) ∧ 3 * vecWeight t ≤ (p * p - 1) * n
              then Term u v t else ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩)).foldl fpAdd ⟨0, hp_pos⟩) :=
        List.map_congr_left (fun t _ => hpush t)
      rw [hm3, fpFold_swap]; congr 1; apply List.map_congr_left; intro u _; exact fpFold_swap hp_pos _ _ _
    rw [h1_sum, h2_sum, h3_sum, ← fpFold_add2, ← fpFold_add2]
    rw [show T x y z = _ from hC_eval x (neg2 y) z]
    congr 1; apply List.map_congr_left; intro u _
    rw [← fpFold_add2, ← fpFold_add2]
    congr 1; apply List.map_congr_left; intro v _
    rw [← fpFold_add2, ← fpFold_add2]
    congr 1; apply List.map_congr_left; intro t _
    symm
    change fpAdd (fpAdd (if 3 * vecWeight u ≤ (p * p - 1) * n then Term u v t else ⟨0, hp_pos⟩)
                        (if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ 3 * vecWeight v ≤ (p * p - 1) * n then Term u v t else ⟨0, hp_pos⟩))
                 (if ¬ (3 * vecWeight u ≤ (p * p - 1) * n) ∧ ¬ (3 * vecWeight v ≤ (p * p - 1) * n) ∧ 3 * vecWeight t ≤ (p * p - 1) * n then Term u v t else ⟨0, hp_pos⟩)
         = Term u v t
    by_cases hu : 3 * vecWeight u ≤ (p * p - 1) * n
    · simp only [hu, not_true_eq_false, false_and, ↓reduceIte, fpAdd_zero_r]
    · by_cases hv : 3 * vecWeight v ≤ (p * p - 1) * n
      · simp only [hu, hv, not_false_eq_true, not_true_eq_false, true_and, false_and, ↓reduceIte, fpAdd_zero_l, fpAdd_zero_r]
      · by_cases ht : 3 * vecWeight t ≤ (p * p - 1) * n
        · simp only [hu, hv, ht, not_false_eq_true, true_and, ↓reduceIte, fpAdd_zero_l]
        · simp only [hu, hv, ht, not_false_eq_true, and_false, ↓reduceIte, fpAdd_zero_l]
          have hgt : (p * p - 1) * n < vecWeight u + vecWeight v + vecWeight t := by omega
          dsimp only [Term]; rw [hC_deg u v t hgt, fpMul_zero_l]
  have hle := fp_diag_le_slice_rank hp A hnd T hdiag f g h r s tF hdecomp
  have h3 : K + K + K = 3 * weightCount (p * p) n := by dsimp only [K, L, weightCount]; omega
  omega

/-! ## Part D: Exact 3-Fold Rational Chernoff Bound & All-`n` Explicit Exponential Bases -/

/-- Exact rational geometric sum `G_m(t) = ∑_{j=0}^{m-1} t^j`. -/
def geomSumQ (m : Nat) (t : QRat) : QRat :=
  finSumQ (fun j : Fin m => t ^ j.val)

/-- Exact `QRat` sum over a `List`. -/
def listSumQ {α : Type} (L : List α) (f : α → QRat) : QRat :=
  (L.map f).foldl (· + ·) 0

private theorem listSumQ_cons {α : Type} (a : α) (L : List α) (f : α → QRat) :
    listSumQ (a :: L) f = f a + listSumQ L f := by
  unfold listSumQ
  have hacc : ∀ (xs : List QRat) (acc : QRat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro xs; induction xs with
    | nil => intro acc; simp [QRat.add_zero]
    | cons x t ih => intro acc; simp only [List.foldl_cons]; rw [ih, ih (0 + x), QRat.zero_add]; grind
  simp only [List.map_cons, List.foldl_cons, QRat.zero_add]; exact hacc _ _

private theorem listSumQ_append {α : Type} (A B : List α) (f : α → QRat) :
    listSumQ (A ++ B) f = listSumQ A f + listSumQ B f := by
  induction A with
  | nil => simp [listSumQ, QRat.zero_add]
  | cons a t ih => simp only [List.cons_append, listSumQ_cons, ih]; grind

private theorem listSumQ_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → QRat) :
    listSumQ (L.flatMap g) f = listSumQ L (fun a => listSumQ (g a) f) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, listSumQ_append, listSumQ_cons, ih]

private theorem listSumQ_map {α β : Type} (L : List α) (g : α → β) (f : β → QRat) :
    listSumQ (L.map g) f = listSumQ L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, listSumQ_cons, ih]

private theorem listSumQ_mul_left {α : Type} (L : List α) (c : QRat) (f : α → QRat) :
    listSumQ L (fun a => c * f a) = c * listSumQ L f := by
  induction L with
  | nil => simp [listSumQ, QRat.mul_zero]
  | cons a t ih => simp only [listSumQ_cons, ih]; grind

private theorem listSumQ_const {α : Type} (L : List α) (c : QRat) :
    listSumQ L (fun _ => c) = QRat.ofNat L.length * c := by
  induction L with
  | nil =>
    have h0 : QRat.ofNat 0 = (0 : QRat) := rfl
    simp [listSumQ, h0, QRat.zero_mul]
  | cons a t ih =>
    simp only [listSumQ_cons, List.length_cons, ih]
    rw [show QRat.ofNat (t.length + 1) = QRat.ofNat t.length + 1 from QRat.ofNat_add t.length 1]
    grind

private theorem listSumQ_le {α : Type} (L : List α) (f g : α → QRat) (h : ∀ a ∈ L, f a ≤ g a) :
    listSumQ L f ≤ listSumQ L g := by
  induction L with
  | nil => exact QRat.le_refl _
  | cons a t ih =>
    simp only [listSumQ_cons]
    exact QRat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem listSumQ_filter_le {α : Type} (L : List α) (P : α → Bool) (f : α → QRat)
    (hnn : ∀ a ∈ L, 0 ≤ f a) :
    listSumQ (L.filter P) f ≤ listSumQ L f := by
  induction L with
  | nil => exact QRat.le_refl _
  | cons a t ih =>
    simp only [List.filter_cons, listSumQ_cons]
    have hih := ih (fun x hx => hnn x (by simp [hx]))
    cases P a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfa : 0 ≤ f a := hnn a (by simp)
      have h1 := QRat.add_le_add hfa hih
      rwa [QRat.zero_add] at h1
    · simp only [↓reduceIte, listSumQ_cons]
      exact QRat.add_le_add (QRat.le_refl _) hih

private theorem qrat_pow_antitone {t : QRat} (hpos : 0 < t) (hle1 : t ≤ 1) :
    ∀ {a b : Nat}, a ≤ b → t ^ b ≤ t ^ a := by
  intro a b hab
  have hstep : ∀ k : Nat, t ^ (a + k) ≤ t ^ a := by
    intro k; induction k with
    | zero => exact QRat.le_refl _
    | succ k ih =>
      have heq : a + (k + 1) = (a + k) + 1 := by omega
      rw [heq, QRat.pow_succ]
      have hnn : 0 ≤ t ^ (a + k) := (QRat.pow_pos hpos _).1
      have hm := QRat.mul_le_mul_of_nonneg_left hle1 hnn
      rw [QRat.mul_one] at hm
      exact QRat.le_trans hm ih
  have hb : b = a + (b - a) := by omega
  rw [hb]; exact hstep (b - a)

private theorem listSumQ_congr {α : Type} (L : List α) {f g : α → QRat} (h : ∀ a ∈ L, f a = g a) :
    listSumQ L f = listSumQ L g := by
  unfold listSumQ; congr 1; exact List.map_congr_left h

/-- Exact generating-function factorization:
    `∑_{u ∈ {0, ..., m-1}^n} t^{vecWeight u} = (∑_{j=0}^{m-1} t^j)^n`! -/
theorem vecSpace_weight_genfunc (m : Nat) (t : QRat) :
    ∀ n : Nat, listSumQ (vecSpaceList m n) (fun u => t ^ vecWeight u) = (geomSumQ m t) ^ n
  | 0 => by
    simp only [vecSpaceList, listSumQ, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
               QRat.zero_add, vecWeight, natSum, QRat.pow_zero]
  | n + 1 => by
    simp only [vecSpaceList]
    rw [listSumQ_flatMap]
    have hinner : ∀ u' : Fin n → Fin m,
        listSumQ ((List.finRange m).map (fun a => fun i : Fin (n + 1) => if h : i.val < n then u' ⟨i.val, h⟩ else a))
          (fun u => t ^ vecWeight u)
        = t ^ vecWeight u' * geomSumQ m t := by
      intro u'
      rw [listSumQ_map]
      have hpt : ∀ a : Fin m,
          t ^ vecWeight (fun i : Fin (n + 1) => if h : i.val < n then u' ⟨i.val, h⟩ else a) =
          t ^ vecWeight u' * t ^ a.val := by
        intro a
        have hw : vecWeight (fun i : Fin (n + 1) => if h : i.val < n then u' ⟨i.val, h⟩ else a) =
                  vecWeight u' + a.val := by
          unfold vecWeight; simp only [natSum]
          have hnot : ¬ ((Fin.last n).val < n) := by simp
          simp only [hnot, ↓reduceDIte]
          congr 1; apply natSum_congr; intro i; simp [i.isLt]
        rw [hw, QRat.pow_add]
      rw [listSumQ_congr (List.finRange m) (fun a _ => hpt a), listSumQ_mul_left]
      congr 1
      have hfin : ∀ {k : Nat} (g : Fin k → QRat), listSumQ (List.finRange k) g = finSumQ g := by
        intro k; induction k with
        | zero => intros; rfl
        | succ k ihk =>
          intro g
          rw [List.finRange_succ_last, listSumQ_append, listSumQ_map, listSumQ_cons]
          have h0 : listSumQ ([] : List (Fin (k + 1))) g = 0 := rfl
          rw [h0, QRat.add_zero]
          simp only [finSumQ, ← ihk (fun i => g i.castSucc)]
      exact hfin (fun j : Fin m => t ^ j.val)
    rw [listSumQ_congr (vecSpaceList m n) (g := fun u' => geomSumQ m t * t ^ vecWeight u')
          (fun u' _ => by rw [hinner u']; exact QRat.mul_comm _ _),
        listSumQ_mul_left, vecSpace_weight_genfunc m t n, QRat.pow_succ]; grind

/-- **PILLAR 4D HEADLINE — Exact 3-Fold Rational Chernoff Bound (`∀ m, n, ∀ t ∈ ℚ ∩ (0, 1]`)**:
    `N_m(n)^3 · t^{(m - 1) · n} ≤ (∑_{j=0}^{m-1} t^j)^{3n}` (zero floats, zero logs!). -/
theorem weighted_count_chernoff_qrat {m n : Nat} {t : QRat} (hpos : 0 < t) (hle1 : t ≤ 1) :
    (QRat.ofNat (weightCount m n)) ^ 3 * t ^ ((m - 1) * n) ≤
    (geomSumQ m t) ^ (3 * n) := by
  let L := lowWeightList m n
  have hL_sum_le : listSumQ L (fun u => t ^ vecWeight u) ≤ (geomSumQ m t) ^ n := by
    rw [← vecSpace_weight_genfunc m t n]
    exact listSumQ_filter_le (vecSpaceList m n) _ _ (fun _ _ => (QRat.pow_pos hpos _).1)
  have h3_lower : (QRat.ofNat L.length) ^ 3 * t ^ ((m - 1) * n) ≤
                  (listSumQ L (fun u => t ^ vecWeight u)) ^ 3 := by
    have htriple_eq : listSumQ L (fun u => listSumQ L (fun v => listSumQ L (fun w =>
          t ^ vecWeight u * t ^ vecWeight v * t ^ vecWeight w)))
        = (listSumQ L (fun u => t ^ vecWeight u)) ^ 3 := by
      let S := listSumQ L (fun u => t ^ vecWeight u)
      have h1 : ∀ u v : Fin n → Fin m,
          listSumQ L (fun w => t ^ vecWeight u * t ^ vecWeight v * t ^ vecWeight w)
          = (t ^ vecWeight u * t ^ vecWeight v) * S := fun u v => listSumQ_mul_left L _ _
      have h2 : ∀ u : Fin n → Fin m,
          listSumQ L (fun v => listSumQ L (fun w => t ^ vecWeight u * t ^ vecWeight v * t ^ vecWeight w))
          = (t ^ vecWeight u * S) * S := fun u => by
        rw [listSumQ_congr L (g := fun v => (t ^ vecWeight u * S) * t ^ vecWeight v)
              (fun v _ => by rw [h1 u v]; grind), listSumQ_mul_left]
      rw [listSumQ_congr L (g := fun u => (S * S) * t ^ vecWeight u)
            (fun u _ => by rw [h2 u]; grind), listSumQ_mul_left]
      change (S * S) * S = S ^ 3
      rw [QRat.pow_succ, QRat.pow_succ, QRat.pow_one]
    have htriple_lb : (QRat.ofNat L.length) ^ 3 * t ^ ((m - 1) * n) ≤
        listSumQ L (fun u => listSumQ L (fun v => listSumQ L (fun w =>
          t ^ vecWeight u * t ^ vecWeight v * t ^ vecWeight w))) := by
      have hconst : (QRat.ofNat L.length) ^ 3 * t ^ ((m - 1) * n) =
          listSumQ L (fun _ => listSumQ L (fun _ => listSumQ L (fun _ => t ^ ((m - 1) * n)))) := by
        rw [listSumQ_const, listSumQ_const, listSumQ_const, QRat.pow_succ, QRat.pow_succ, QRat.pow_one]; grind
      rw [hconst]
      apply listSumQ_le; intro u hu
      apply listSumQ_le; intro v hv
      apply listSumQ_le; intro w hw
      dsimp only [L, lowWeightList] at hu hv hw
      rw [List.mem_filter] at hu hv hw
      simp only [decide_eq_true_eq] at hu hv hw
      have hsum_le : vecWeight u + vecWeight v + vecWeight w ≤ (m - 1) * n := by omega
      have hpow_mul : t ^ vecWeight u * t ^ vecWeight v * t ^ vecWeight w =
                      t ^ (vecWeight u + vecWeight v + vecWeight w) := by
        rw [QRat.pow_add, QRat.pow_add]
      rw [hpow_mul]
      exact qrat_pow_antitone hpos hle1 hsum_le
    rwa [htriple_eq] at htriple_lb
  have hS_nn : 0 ≤ listSumQ L (fun u => t ^ vecWeight u) := by
    have h0 : listSumQ L (fun _ => (0 : QRat)) ≤ listSumQ L (fun u => t ^ vecWeight u) :=
      listSumQ_le L _ _ (fun _ _ => (QRat.pow_pos hpos _).1)
    rwa [listSumQ_const, QRat.mul_zero] at h0
  have hpow3n : ((geomSumQ m t) ^ n) ^ 3 = (geomSumQ m t) ^ (3 * n) := by
    rw [← QRat.pow_mul, Nat.mul_comm]
  exact QRat.le_trans h3_lower (hpow3n ▸ QRat.pow_le_pow_left hS_nn hL_sum_le 3)

/-- Generic exact rational Chernoff certificate bridge:
    if `t ∈ (0, 1]`, `C ≥ 0`, and `(geomSumQ m t)^3 ≤ C^3 · t^{m - 1}`,
    then `weightCount m n ≤ C^n` for EVERY `n : Nat`! -/
theorem weightCount_le_base_pow {m : Nat} {t C : QRat} (hpos : 0 < t) (hle1 : t ≤ 1) (hC : 0 ≤ C)
    (hcert : (geomSumQ m t) ^ 3 ≤ C ^ 3 * t ^ (m - 1)) :
    ∀ n : Nat, QRat.ofNat (weightCount m n) ≤ C ^ n := by
  intro n
  have hch := weighted_count_chernoff_qrat (m := m) (n := n) hpos hle1
  have hpow_prod : ∀ (x y : QRat) (k : Nat), (x * y) ^ k = x ^ k * y ^ k := by
    intro x y k; induction k with
    | zero => simp [QRat.pow_zero, QRat.mul_one]
    | succ k ih => rw [QRat.pow_succ, QRat.pow_succ, QRat.pow_succ, ih]; grind
  have hG_nn : 0 ≤ (geomSumQ m t) ^ 3 :=
    QRat.pow_nonneg (finSumQ_nonneg (fun j => (QRat.pow_pos hpos j.val).1)) 3
  have hcert_n := QRat.pow_le_pow_left hG_nn hcert n
  rw [← QRat.pow_mul, hpow_prod, ← QRat.pow_mul, ← QRat.pow_mul] at hcert_n
  have hcomb : (QRat.ofNat (weightCount m n)) ^ 3 * t ^ ((m - 1) * n) ≤
               (C ^ n) ^ 3 * t ^ ((m - 1) * n) := by
    have h1 := QRat.le_trans hch hcert_n
    rw [← QRat.pow_mul, Nat.mul_comm n 3]
    exact h1
  have ht_pos : 0 < t ^ ((m - 1) * n) := QRat.pow_pos hpos _
  have hcube : (QRat.ofNat (weightCount m n)) ^ 3 ≤ (C ^ n) ^ 3 := by
    have hl : t ^ ((m - 1) * n) * (QRat.ofNat (weightCount m n)) ^ 3 ≤
              t ^ ((m - 1) * n) * (C ^ n) ^ 3 := by
      have h1 : t ^ ((m - 1) * n) * (QRat.ofNat (weightCount m n)) ^ 3 =
                (QRat.ofNat (weightCount m n)) ^ 3 * t ^ ((m - 1) * n) := by grind
      have h2 : t ^ ((m - 1) * n) * (C ^ n) ^ 3 =
                (C ^ n) ^ 3 * t ^ ((m - 1) * n) := by grind
      rw [h1, h2]; exact hcomb
    exact QRat.le_of_mul_le_mul_left ht_pos hl
  by_cases hle : QRat.ofNat (weightCount m n) ≤ C ^ n
  · exact hle
  · exfalso
    have hgt : C ^ n < QRat.ofNat (weightCount m n) := QRat.not_le.mp hle
    have hbn : 0 ≤ C ^ n := QRat.pow_nonneg hC n
    have han : 0 < QRat.ofNat (weightCount m n) := QRat.lt_of_le_of_lt hbn hgt
    have hmul_lt : ∀ {x y z : QRat}, x < y → 0 < z → x * z < y * z := fun {x y z} hxy hz => by
      refine ⟨QRat.mul_le_mul_of_nonneg_right hxy.1 hz.1, fun heq => hxy.2 ?_⟩
      have h1 := congrArg (fun u => u * QRat.inv z) heq
      have hl : x * z * QRat.inv z = x := by rw [QRat.mul_assoc, QRat.mul_inv_cancel hz.2.symm, QRat.mul_one]
      have hr : y * z * QRat.inv z = y := by rw [QRat.mul_assoc, QRat.mul_inv_cancel hz.2.symm, QRat.mul_one]
      rwa [hl, hr] at h1
    have hsq : C ^ n * C ^ n < QRat.ofNat (weightCount m n) * QRat.ofNat (weightCount m n) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left hgt.1 hbn
      have h2 := hmul_lt hgt han
      exact QRat.lt_of_le_of_lt h1 h2
    have hcb : (C ^ n) ^ 3 < (QRat.ofNat (weightCount m n)) ^ 3 := by
      rw [QRat.pow_succ, QRat.pow_succ, QRat.pow_one, QRat.pow_succ, QRat.pow_succ, QRat.pow_one]
      have h1 := QRat.mul_le_mul_of_nonneg_left hgt.1 (QRat.mul_nonneg hbn hbn)
      have h2 := hmul_lt hsq han
      exact QRat.lt_of_le_of_lt h1 h2
    exact (QRat.not_le.mpr hcb) hcube

/-- Telescoping closed form for geometric sum: `geomSumQ m t * (1 - t) = 1 - t^m`. -/
private theorem geomSumQ_mul_one_sub (t : QRat) : ∀ m : Nat,
    geomSumQ m t * (1 - t) = 1 - t ^ m
  | 0 => by unfold geomSumQ finSumQ; rw [QRat.zero_mul, QRat.pow_zero]; grind
  | m + 1 => by
    unfold geomSumQ finSumQ
    have hprev : finSumQ (fun j : Fin m => t ^ j.val) * (1 - t) = 1 - t ^ m := geomSumQ_mul_one_sub t m
    have hstep : (finSumQ (fun j : Fin m => t ^ j.val) + t ^ m) * (1 - t) =
                 finSumQ (fun j : Fin m => t ^ j.val) * (1 - t) + t ^ m * (1 - t) := by grind
    change (finSumQ (fun j : Fin m => t ^ j.val) + t ^ m) * (1 - t) = 1 - t ^ (m + 1)
    rw [hstep, hprev, QRat.pow_succ]; grind

/-- Pure-integer certificate bridge for Chernoff base inequalities:
    reduces `(geomSumQ m (a/b))^3 ≤ (cn/cd)^3 * (a/b)^(m - 1)` to ONE fast `Nat` inequality! -/
private theorem geomSumQ_chernoff_of_nat_cert {m a b cn cd : Nat}
    (hm : 1 ≤ m) (ha : 0 < a) (hab : a < b) (hcd : 0 < cd)
    (hnat : ((b ^ m - a ^ m) * cd) ^ 3 ≤ (cn * (b - a)) ^ 3 * (a ^ (m - 1) * b ^ (2 * (m - 1)))) :
    let t := QRat.mk (a : Int) b (by omega)
    let C := QRat.mk (cn : Int) cd hcd
    (0 < t ∧ t ≤ 1 ∧ 0 ≤ C) ∧ (geomSumQ m t) ^ 3 ≤ C ^ 3 * t ^ (m - 1) := by
  intro t C
  have hb : 0 < b := by omega
  have hmk_div : ∀ (x y : Nat) (hy : 0 < y), QRat.mk (x : Int) y hy = QRat.ofNat x / QRat.ofNat y := fun x y hy => by
    have hyp : (0 : QRat) < QRat.ofNat y := QRat.ofNat_pos hy
    apply QRat.eq_of_mul_eq_mul_right hyp.2.symm
    rw [QRat.div_mul_cancel hyp.2.symm, QRat.mk_eq]
    change QRat.mul (Quotient.mk rawQSetoid ⟨(x : Int), y, hy⟩) (Quotient.mk rawQSetoid ⟨(y : Int), 1, Nat.zero_lt_one⟩)
         = Quotient.mk rawQSetoid ⟨(x : Int), 1, Nat.zero_lt_one⟩
    apply Quotient.sound
    apply RawQ.equiv_trans (RawQ.reduce_equiv _)
    unfold RawQ.equiv; dsimp only; push_cast; grind
  have ht_eq : t = QRat.ofNat a / QRat.ofNat b := hmk_div a b hb
  have hC_eq : C = QRat.ofNat cn / QRat.ofNat cd := hmk_div cn cd hcd
  have hbp : (0 : QRat) < QRat.ofNat b := QRat.ofNat_pos hb
  have hcdp : (0 : QRat) < QRat.ofNat cd := QRat.ofNat_pos hcd
  have hap : (0 : QRat) < QRat.ofNat a := QRat.ofNat_pos ha
  have ht_pos : 0 < t := by
    rw [ht_eq]; exact QRat.mul_pos hap (QRat.inv_pos hbp)
  have ht_lt1 : t < 1 := by
    have h1 : QRat.ofNat a < QRat.ofNat b := by
      refine ⟨QRat.ofNat_le_iff.mpr (Nat.le_of_lt hab), fun heq => by have := QRat.ofNat_inj heq; omega⟩
    have h2 : QRat.ofNat a / QRat.ofNat b ≤ QRat.ofNat b * (QRat.ofNat b).inv :=
      QRat.mul_le_mul_of_nonneg_right h1.1 (QRat.inv_pos hbp).1
    rw [← ht_eq, QRat.mul_inv_cancel hbp.2.symm] at h2
    refine ⟨h2, fun heq => h1.2 ?_⟩
    rw [ht_eq] at heq
    have := congrArg (· * QRat.ofNat b) heq
    rwa [QRat.div_mul_cancel hbp.2.symm, QRat.one_mul] at this
  have hC_nn : 0 ≤ C := by
    rw [hC_eq]; exact QRat.mul_nonneg (QRat.ofNat_nonneg cn) (QRat.inv_pos hcdp).1
  refine ⟨⟨ht_pos, ht_lt1.1, hC_nn⟩, ?_⟩
  have h1mt_pos : 0 < 1 - t :=
    ⟨QRat.le_iff_sub_nonneg.mp ht_lt1.1, fun hz => ht_lt1.2 (by grind)⟩
  have hfac_pos : 0 < (1 - t) ^ 3 * (QRat.ofNat b) ^ (3 * m) * (QRat.ofNat cd) ^ 3 :=
    QRat.mul_pos (QRat.mul_pos (QRat.pow_pos h1mt_pos 3) (QRat.pow_pos hbp (3 * m))) (QRat.pow_pos hcdp 3)
  have hmul_ne : ∀ {u v : QRat}, u ≠ 0 → v ≠ 0 → u * v ≠ 0 := fun hu hv h => by
    rcases QRat.mul_eq_zero.mp h with h1 | h2
    · exact hu h1
    · exact hv h2
  have hpow_div : ∀ (x y : QRat) (k : Nat), y ≠ 0 → (x / y) ^ k = x ^ k / y ^ k := by
    intro x y k hy; induction k with
    | zero => simp only [QRat.pow_zero]; decide
    | succ k ih =>
      rw [QRat.pow_succ, QRat.pow_succ, QRat.pow_succ, ih]
      have hinv : QRat.inv (y ^ k * y) = QRat.inv (y ^ k) * QRat.inv y := by
        have hyk : y ^ k ≠ 0 := by
          clear ih; induction k with
          | zero => rw [QRat.pow_zero]; decide
          | succ j ihj => rw [QRat.pow_succ]; exact hmul_ne ihj hy
        have h1 : (y ^ k * y) * (QRat.inv (y ^ k) * QRat.inv y) = 1 := by
          have : (y ^ k * y) * (QRat.inv (y ^ k) * QRat.inv y) = (y ^ k * QRat.inv (y ^ k)) * (y * QRat.inv y) := by grind
          rw [this, QRat.mul_inv_cancel hyk, QRat.mul_inv_cancel hy, QRat.mul_one]
        have h2 := congrArg (QRat.inv (y ^ k * y) * ·) h1
        rw [← QRat.mul_assoc, QRat.inv_mul_cancel (hmul_ne hyk hy), QRat.one_mul, QRat.mul_one] at h2
        exact h2.symm
      change x ^ k * QRat.inv (y ^ k) * (x * QRat.inv y) = x ^ k * x * QRat.inv (y ^ k * y)
      rw [hinv]; grind
  have h1mt_eq : (1 - t) * QRat.ofNat b = QRat.ofNat (b - a) := by
    rw [ht_eq]
    have hsub : (1 - QRat.ofNat a / QRat.ofNat b) * QRat.ofNat b = QRat.ofNat b - QRat.ofNat a := by
      have : (1 - QRat.ofNat a / QRat.ofNat b) * QRat.ofNat b = QRat.ofNat b - (QRat.ofNat a / QRat.ofNat b) * QRat.ofNat b := by grind
      rw [this, QRat.div_mul_cancel hbp.2.symm]
    rw [hsub]
    have hba_add : QRat.ofNat (b - a) + QRat.ofNat a = QRat.ofNat b := by
      rw [← QRat.ofNat_add, Nat.sub_add_cancel (Nat.le_of_lt hab)]
    grind
  have h1mtm_eq : (1 - t ^ m) * (QRat.ofNat b) ^ m = QRat.ofNat (b ^ m - a ^ m) := by
    rw [ht_eq, hpow_div _ _ m hbp.2.symm]
    have hbm_ne : (QRat.ofNat b) ^ m ≠ 0 := (QRat.pow_pos hbp m).2.symm
    have hsub : (1 - (QRat.ofNat a) ^ m / (QRat.ofNat b) ^ m) * (QRat.ofNat b) ^ m = (QRat.ofNat b) ^ m - (QRat.ofNat a) ^ m := by
      have : (1 - (QRat.ofNat a) ^ m / (QRat.ofNat b) ^ m) * (QRat.ofNat b) ^ m =
             (QRat.ofNat b) ^ m - ((QRat.ofNat a) ^ m / (QRat.ofNat b) ^ m) * (QRat.ofNat b) ^ m := by grind
      rw [this, QRat.div_mul_cancel hbm_ne]
    rw [hsub, ← QRat.ofNat_pow, ← QRat.ofNat_pow]
    have hle_pow : a ^ m ≤ b ^ m := Nat.pow_le_pow_left (Nat.le_of_lt hab) m
    have hadd : QRat.ofNat (b ^ m - a ^ m) + QRat.ofNat (a ^ m) = QRat.ofNat (b ^ m) := by
      rw [← QRat.ofNat_add, Nat.sub_add_cancel hle_pow]
    grind
  have hpow_prod : ∀ (x y : QRat) (k : Nat), (x * y) ^ k = x ^ k * y ^ k := by
    intro x y k; induction k with
    | zero => simp [QRat.pow_zero, QRat.mul_one]
    | succ k ih => rw [QRat.pow_succ, QRat.pow_succ, QRat.pow_succ, ih]; grind
  have hLHS : ((1 - t) ^ 3 * (QRat.ofNat b) ^ (3 * m) * (QRat.ofNat cd) ^ 3) * (geomSumQ m t) ^ 3
            = QRat.ofNat (((b ^ m - a ^ m) * cd) ^ 3) := by
    have hbm3 : (QRat.ofNat b) ^ (3 * m) = ((QRat.ofNat b) ^ m) ^ 3 := by rw [← QRat.pow_mul, Nat.mul_comm]
    rw [hbm3, QRat.ofNat_pow, QRat.ofNat_mul, ← h1mtm_eq, ← geomSumQ_mul_one_sub t m]
    rw [hpow_prod, hpow_prod, hpow_prod]; grind
  have hRHS : ((1 - t) ^ 3 * (QRat.ofNat b) ^ (3 * m) * (QRat.ofNat cd) ^ 3) * (C ^ 3 * t ^ (m - 1))
            = QRat.ofNat ((cn * (b - a)) ^ 3 * (a ^ (m - 1) * b ^ (2 * (m - 1)))) := by
    have hCcd : C * QRat.ofNat cd = QRat.ofNat cn := by rw [hC_eq, QRat.div_mul_cancel hcdp.2.symm]
    have htb : t ^ (m - 1) * (QRat.ofNat b) ^ (m - 1) = (QRat.ofNat a) ^ (m - 1) := by
      rw [ht_eq, hpow_div _ _ (m - 1) hbp.2.symm, QRat.div_mul_cancel (QRat.pow_pos hbp (m - 1)).2.symm]
    have hexp : 3 * m = 3 + (m - 1) + (2 * (m - 1)) := by omega
    rw [hexp, QRat.pow_add, QRat.pow_add]
    have h1 : ((1 - t) ^ 3 * ((QRat.ofNat b) ^ 3 * (QRat.ofNat b) ^ (m - 1) * (QRat.ofNat b) ^ (2 * (m - 1))) * (QRat.ofNat cd) ^ 3) * (C ^ 3 * t ^ (m - 1))
            = ((C * QRat.ofNat cd) * ((1 - t) * QRat.ofNat b)) ^ 3 * ((t ^ (m - 1) * (QRat.ofNat b) ^ (m - 1)) * (QRat.ofNat b) ^ (2 * (m - 1))) := by
      rw [hpow_prod, hpow_prod, hpow_prod]; grind
    rw [h1, hCcd, h1mt_eq, htb, QRat.ofNat_mul, QRat.ofNat_pow, QRat.ofNat_mul, QRat.ofNat_mul, QRat.ofNat_pow, QRat.ofNat_pow]
  have hnatQ : QRat.ofNat (((b ^ m - a ^ m) * cd) ^ 3) ≤ QRat.ofNat ((cn * (b - a)) ^ 3 * (a ^ (m - 1) * b ^ (2 * (m - 1)))) :=
    QRat.ofNat_le_iff.mpr hnat
  rw [← hLHS, ← hRHS] at hnatQ
  exact QRat.le_of_mul_le_mul_left hfac_pos hnatQ

private theorem isPrime_3 : IsPrimeNat 3 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨q, hq⟩
  match d with | 0 => omega | 1 => left; rfl | 2 => omega | 3 => right; rfl | _ + 4 => omega

private theorem isPrime_5 : IsPrimeNat 5 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨q, hq⟩
  match d with | 0 => omega | 1 => left; rfl | 2 => omega | 3 => omega | 4 => omega | 5 => right; rfl | _ + 6 => omega

private theorem isPrime_7 : IsPrimeNat 7 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 7 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨q, hq⟩
  match d with | 0 => omega | 1 => left; rfl | 2 => omega | 3 => omega | 4 => omega | 5 => omega | 6 => omega | 7 => right; rfl | _ + 8 => omega

def baseZ9 : QRat := QRat.mk 7847 1000 (Nat.zero_lt_succ 999)
private def tZ9 : QRat := QRat.mk 13 16 (Nat.zero_lt_succ 15)
def baseZ25 : QRat := QRat.mk 2133 100 (Nat.zero_lt_succ 99)
private def tZ25 : QRat := QRat.mk 12 13 (Nat.zero_lt_succ 12)
def baseZ49 : QRat := QRat.mk 4153 100 (Nat.zero_lt_succ 99)
private def tZ49 : QRat := QRat.mk 23 24 (Nat.zero_lt_succ 23)

private theorem z9_chernoff_cert :
    (0 < tZ9 ∧ tZ9 ≤ 1 ∧ 0 ≤ baseZ9) ∧ (geomSumQ 9 tZ9) ^ 3 ≤ baseZ9 ^ 3 * tZ9 ^ 8 :=
  geomSumQ_chernoff_of_nat_cert (m := 9) (a := 13) (b := 16) (cn := 7847) (cd := 1000)
    (by omega) (by omega) (by omega) (by omega) (by decide)

private theorem z25_chernoff_cert :
    (0 < tZ25 ∧ tZ25 ≤ 1 ∧ 0 ≤ baseZ25) ∧ (geomSumQ 25 tZ25) ^ 3 ≤ baseZ25 ^ 3 * tZ25 ^ 24 :=
  geomSumQ_chernoff_of_nat_cert (m := 25) (a := 12) (b := 13) (cn := 2133) (cd := 100)
    (by omega) (by omega) (by omega) (by omega) (by decide)

private theorem z49_chernoff_cert :
    (0 < tZ49 ∧ tZ49 ≤ 1 ∧ 0 ≤ baseZ49) ∧ (geomSumQ 49 tZ49) ^ 3 ≤ baseZ49 ^ 3 * tZ49 ^ 48 :=
  geomSumQ_chernoff_of_nat_cert (m := 49) (a := 23) (b := 24) (cn := 4153) (cd := 100)
    (by omega) (by omega) (by omega) (by omega) (by decide)

/-- **PILLAR 4E HEADLINE — Explicit All-`n` Bound on `(ℤ/9ℤ)^n`: `|A| ≤ 3 · (7847/1000)^n`**
    (`7.847^n`, strictly beating Ellenberg–Gijswijt coset union `3 · 2.7551^n = 8.265^n`,
    certified with exact rational `t = 13/16`!). -/
theorem r3_z9_all_n_explicit {n : Nat} (A : List (Fin n → Fin 9))
    (hnd : A.Nodup) (hfree : Is3APFreeMod 9 n A) :
    QRat.ofNat A.length ≤ QRat.ofNat 3 * baseZ9 ^ n := by
  have hsr : A.length ≤ 3 * weightCount 9 n := petrov_pohoata_all_prime_p2_slice_rank isPrime_3 rfl A hnd hfree
  have hwc := weightCount_le_base_pow (m := 9) z9_chernoff_cert.1.1 z9_chernoff_cert.1.2.1 z9_chernoff_cert.1.2.2 z9_chernoff_cert.2 n
  have hsrQ : QRat.ofNat A.length ≤ QRat.ofNat 3 * QRat.ofNat (weightCount 9 n) := by
    rw [← QRat.ofNat_mul]; exact QRat.ofNat_le_iff.mpr hsr
  exact QRat.le_trans hsrQ (QRat.mul_le_mul_of_nonneg_left hwc (QRat.ofNat_nonneg 3))

/-- **PILLAR 4F HEADLINE — Explicit All-`n` Bound on `(ℤ/25ℤ)^n`: `|A| ≤ 3 · (2133/100)^n`**
    (`21.33^n`, strictly beating Ellenberg–Gijswijt coset union `5 · 4.462^n = 22.31^n`,
    certified with exact rational `t = 12/13`!). -/
theorem r3_z25_all_n_explicit {n : Nat} (A : List (Fin n → Fin 25))
    (hnd : A.Nodup) (hfree : Is3APFreeMod 25 n A) :
    QRat.ofNat A.length ≤ QRat.ofNat 3 * baseZ25 ^ n := by
  have hsr : A.length ≤ 3 * weightCount 25 n := petrov_pohoata_all_prime_p2_slice_rank isPrime_5 rfl A hnd hfree
  have hwc := weightCount_le_base_pow (m := 25) z25_chernoff_cert.1.1 z25_chernoff_cert.1.2.1 z25_chernoff_cert.1.2.2 z25_chernoff_cert.2 n
  have hsrQ : QRat.ofNat A.length ≤ QRat.ofNat 3 * QRat.ofNat (weightCount 25 n) := by
    rw [← QRat.ofNat_mul]; exact QRat.ofNat_le_iff.mpr hsr
  exact QRat.le_trans hsrQ (QRat.mul_le_mul_of_nonneg_left hwc (QRat.ofNat_nonneg 3))

/-- **PILLAR 4G HEADLINE — Explicit All-`n` Bound on `(ℤ/49ℤ)^n`: `|A| ≤ 3 · (4153/100)^n`**
    (`41.53^n`, strictly beating Ellenberg–Gijswijt coset union `7 · 6.156^n = 43.09^n`,
    certified with exact rational `t = 23/24`!). -/
theorem r3_z49_all_n_explicit {n : Nat} (A : List (Fin n → Fin 49))
    (hnd : A.Nodup) (hfree : Is3APFreeMod 49 n A) :
    QRat.ofNat A.length ≤ QRat.ofNat 3 * baseZ49 ^ n := by
  have hsr : A.length ≤ 3 * weightCount 49 n := petrov_pohoata_all_prime_p2_slice_rank isPrime_7 rfl A hnd hfree
  have hwc := weightCount_le_base_pow (m := 49) z49_chernoff_cert.1.1 z49_chernoff_cert.1.2.1 z49_chernoff_cert.1.2.2 z49_chernoff_cert.2 n
  have hsrQ : QRat.ofNat A.length ≤ QRat.ofNat 3 * QRat.ofNat (weightCount 49 n) := by
    rw [← QRat.ofNat_mul]; exact QRat.ofNat_le_iff.mpr hsr
  exact QRat.le_trans hsrQ (QRat.mul_le_mul_of_nonneg_left hwc (QRat.ofNat_nonneg 3))

/-! ## Part E: Universal Subgroup-Coset Lifting `(ℤ/(9t)ℤ)^n` & Pure-Kernel 1D Extremals -/

/-- Universal subgroup-coset lifting: partitioning `(ℤ/(mt)ℤ)^n` into the `t^n` cosets of
    `t · (ℤ/(mt)ℤ)^n ≅ (ℤ/mℤ)^n`, if every 3-AP-free subset of `(ℤ/mℤ)^n` has size `≤ B`,
    then every 3-AP-free subset of `(ℤ/(mt)ℤ)^n` has size `≤ t^n · B`! -/
theorem r3_coset_lifting_all_mt {m t n : Nat} (_hm : 0 < m) (ht : 0 < t)
    {B : QRat}
    (hbound : ∀ A0 : List (Fin n → Fin m), A0.Nodup → Is3APFreeMod m n A0 → QRat.ofNat A0.length ≤ B)
    (A : List (Fin n → Fin (m * t))) (hnd : A.Nodup) (hfree : Is3APFreeMod (m * t) n A) :
    QRat.ofNat A.length ≤ QRat.ofNat (t ^ n) * B := by
  let tag : (Fin n → Fin (m * t)) → (Fin n → Fin t) := fun x i => ⟨(x i).val % t, Nat.mod_lt _ ht⟩
  let quot : (Fin n → Fin (m * t)) → (Fin n → Fin m) := fun x i =>
    ⟨(x i).val / t, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (x i).isLt (Nat.mul_comm m t))⟩
  have hfiber : ∀ c : Fin n → Fin t, QRat.ofNat (A.filter (fun x => decide (tag x = c))).length ≤ B := by
    intro c
    let F := A.filter (fun x => decide (tag x = c))
    let A0 := F.map quot
    have hq_inj : ∀ x ∈ F, ∀ y ∈ F, quot x = quot y → x = y := by
      intro x hx y hy hq
      rw [List.mem_filter] at hx hy; simp only [decide_eq_true_eq] at hx hy
      funext i; apply Fin.ext
      have hm1 : (x i).val % t = (c i).val := congrArg (fun g => (g i).val) hx.2
      have hm2 : (y i).val % t = (c i).val := congrArg (fun g => (g i).val) hy.2
      have hd1 : (x i).val / t = (y i).val / t := congrArg (fun g => (g i).val) hq
      have htd : t * ((x i).val / t) = t * ((y i).val / t) := congrArg (t * ·) hd1
      have hx_div := Nat.div_add_mod (x i).val t
      have hy_div := Nat.div_add_mod (y i).val t
      omega
    have hA0_nd : A0.Nodup := by
      have hFnd : F.Nodup := hnd.filter _
      clear hbound hfree
      have hgen : ∀ (L : List (Fin n → Fin (m * t))), L.Nodup →
          (∀ x ∈ L, ∀ y ∈ L, quot x = quot y → x = y) → (L.map quot).Nodup := by
        intro L hL hinj; induction L with
        | nil => simp
        | cons a tl ih =>
          rw [List.nodup_cons] at hL
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ih hL.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
          rw [List.mem_map] at hmem
          rcases hmem with ⟨b, hb, hba⟩
          have heq := hinj b (by simp [hb]) a (by simp) hba
          exact hL.1 (heq ▸ hb)
      exact hgen F hFnd hq_inj
    have hA0_free : Is3APFreeMod m n A0 := by
      intro u hu v hv w hw hap
      rw [List.mem_map] at hu hv hw
      rcases hu with ⟨x, hx, rfl⟩
      rcases hv with ⟨y, hy, rfl⟩
      rcases hw with ⟨z, hz, rfl⟩
      rw [List.mem_filter] at hx hy hz; simp only [decide_eq_true_eq] at hx hy hz
      have hap_mt : ∀ i : Fin n, ((x i).val + (z i).val) % (m * t) = (2 * (y i).val) % (m * t) := by
        intro i
        have hi := hap i; unfold quot at hi; dsimp at hi
        have hmx : (x i).val % t = (c i).val := congrArg (fun g => (g i).val) hx.2
        have hmy : (y i).val % t = (c i).val := congrArg (fun g => (g i).val) hy.2
        have hmz : (z i).val % t = (c i).val := congrArg (fun g => (g i).val) hz.2
        have hdx := Nat.div_add_mod (x i).val t
        have hdy := Nat.div_add_mod (y i).val t
        have hdz := Nat.div_add_mod (z i).val t
        let qx := (x i).val / t; let qy := (y i).val / t; let qz := (z i).val / t
        have h1 : (x i).val + (z i).val = t * (qx + qz) + 2 * (c i).val := by grind
        have h2 : 2 * (y i).val = t * (2 * qy) + 2 * (c i).val := by grind
        rw [h1, h2]
        have htm : (t * (qx + qz)) % (m * t) = (t * (2 * qy)) % (m * t) := by
          rw [Nat.mul_comm m t, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hi]
        rw [Nat.add_mod, htm, ← Nat.add_mod]
      rcases hfree x hx.1 y hy.1 z hz.1 hap_mt with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    have hlen : A0.length = F.length := List.length_map _
    rw [← hlen]; exact hbound A0 hA0_nd hA0_free
  have hpart : A.length = ((vecSpaceList t n).map (fun c => (A.filter (fun x => decide (tag x = c))).length)).sum := by
    have hgen : ∀ (L : List (Fin n → Fin (m * t))),
        L.length = ((vecSpaceList t n).map (fun c => (L.filter (fun x => decide (tag x = c))).length)).sum := by
      intro L; induction L with
      | nil =>
        simp only [List.length_nil, List.filter_nil]
        have h0 : ∀ {α : Type} (Xs : List α), (Xs.map (fun _ => (0 : Nat))).sum = 0 := by
          intro α Xs; induction Xs with | nil => rfl | cons _ tl ih => simp [ih]
        exact (h0 _).symm
      | cons a tl ih =>
        simp only [List.length_cons, List.filter_cons, ih]
        have hinc : ∀ (Cs : List (Fin n → Fin t)), Cs.Nodup → tag a ∈ Cs →
            (Cs.map (fun c => (if decide (tag a = c) then a :: tl.filter (fun x => decide (tag x = c)) else tl.filter (fun x => decide (tag x = c))).length)).sum
            = (Cs.map (fun c => (tl.filter (fun x => decide (tag x = c))).length)).sum + 1 := by
          intro Cs hCnd hmem; induction Cs with
          | nil => simp at hmem
          | cons c rest ihr =>
            rw [List.nodup_cons] at hCnd
            simp only [List.map_cons, List.sum_cons]
            by_cases hac : tag a = c
            · subst hac
              simp only [decide_true, ↓reduceIte, List.length_cons]
              have hrest : rest.map (fun c' => (if decide (tag a = c') then a :: tl.filter (fun x => decide (tag x = c')) else tl.filter (fun x => decide (tag x = c'))).length)
                         = rest.map (fun c' => (tl.filter (fun x => decide (tag x = c'))).length) :=
                List.map_congr_left (fun c' hc' => by
                  have hne : tag a ≠ c' := fun h => hCnd.1 (h ▸ hc')
                  simp [hne])
              rw [hrest]; omega
            · simp only [hac, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hmem' : tag a ∈ rest := by
                rw [List.mem_cons] at hmem; exact hmem.resolve_left hac
              rw [ihr hCnd.2 hmem']; omega
        rw [hinc (vecSpaceList t n) (nodup_vecSpaceList t n) (mem_vecSpaceList t (tag a))]
    exact hgen A
  rw [hpart]
  have hsum_le : ∀ {α : Type} (Cs : List α) (f : α → Nat),
      (∀ c ∈ Cs, QRat.ofNat (f c) ≤ B) → QRat.ofNat (Cs.map f).sum ≤ QRat.ofNat Cs.length * B := by
    intro α Cs f hf; induction Cs with
    | nil =>
      have h0 : QRat.ofNat 0 = (0 : QRat) := rfl
      simp [h0, QRat.zero_mul]; exact QRat.le_refl 0
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [QRat.ofNat_add, QRat.ofNat_add]
      have h1_eq : QRat.ofNat 1 = (1 : QRat) := rfl
      rw [h1_eq]
      have h1 := hf c (by simp)
      have h2 := ih (fun x hx => hf x (by simp [hx]))
      have hadd := QRat.add_le_add h1 h2
      have hdist : (QRat.ofNat rest.length + 1) * B = B + QRat.ofNat rest.length * B := by grind
      rwa [hdist]
  have hres := hsum_le (vecSpaceList t n) (fun c => (A.filter (fun x => decide (tag x = c))).length) (fun c _ => hfiber c)
  rwa [length_vecSpaceList] at hres

/-- **PILLAR 4H HEADLINE — Explicit All-`t`, All-`n` Bound on `(ℤ/(9t)ℤ)^n`**:
    For EVERY `t ≥ 1` and EVERY `n : Nat`, every 3-AP-free `A ⊆ (ℤ/(9t)ℤ)^n` satisfies
    `|A| ≤ 3 · ((7847/1000) · t)^n`! -/
theorem r3_z9t_all_n_explicit {t n : Nat} (ht : 0 < t)
    (A : List (Fin n → Fin (9 * t))) (hnd : A.Nodup) (hfree : Is3APFreeMod (9 * t) n A) :
    QRat.ofNat A.length ≤ QRat.ofNat 3 * (baseZ9 * QRat.ofNat t) ^ n := by
  have hlift := r3_coset_lifting_all_mt (m := 9) (t := t) (n := n) (by omega) ht
    (fun A0 hnd0 hfr0 => r3_z9_all_n_explicit A0 hnd0 hfr0) A hnd hfree
  have hpow_prod : ∀ (x y : QRat) (k : Nat), (x * y) ^ k = x ^ k * y ^ k := by
    intro x y k; induction k with
    | zero => simp [QRat.pow_zero, QRat.mul_one]
    | succ k ih => rw [QRat.pow_succ, QRat.pow_succ, QRat.pow_succ, ih]; grind
  rw [hpow_prod, ← QRat.ofNat_pow]
  have hcomm : QRat.ofNat (t ^ n) * (QRat.ofNat 3 * baseZ9 ^ n) =
               QRat.ofNat 3 * (baseZ9 ^ n * QRat.ofNat (t ^ n)) := by grind
  rwa [hcomm] at hlift

/-! ### Pure-Kernel Exact 1D Extremals (`0 native_decide`, Binary-Tree Exhaustion Depth 9):
    `r_3(ℤ/9ℤ) = 4`, `r_3(ℤ/8ℤ) = 4`, `r_4(ℤ/8ℤ) = 5` (distinct 4-APs), `r_4(ℤ/9ℤ) = 6` -/

def maskPop (m mask : Nat) : Nat :=
  (List.range m).foldl (fun acc i => if (mask / (2 ^ i)) % 2 == 1 then acc + 1 else acc) 0

def is3APFreeMask (m mask : Nat) : Bool :=
  (List.range m).all fun x =>
    if (mask / (2 ^ x)) % 2 == 1 then
      (List.range m).all fun d =>
        let p1 := (x + d) % m
        let p2 := (x + 2 * d) % m
        if x == p1 || x == p2 || p1 == p2 then true
        else !(((mask / (2 ^ p1)) % 2 == 1) && ((mask / (2 ^ p2)) % 2 == 1))
    else true

def is4APFreeDistinctMask (m mask : Nat) : Bool :=
  (List.range m).all fun x =>
    if (mask / (2 ^ x)) % 2 == 1 then
      (List.range m).all fun d =>
        let p1 := (x + d) % m
        let p2 := (x + 2 * d) % m
        let p3 := (x + 3 * d) % m
        if x == p1 || x == p2 || x == p3 || p1 == p2 || p1 == p3 || p2 == p3 then true
        else !(((mask / (2 ^ p1)) % 2 == 1) && ((mask / (2 ^ p2)) % 2 == 1) && ((mask / (2 ^ p3)) % 2 == 1))
    else true

/-- Binary-tree range universal check of recursion depth `k` covering `[base, base + 2^k)`. -/
def allPow2 (P : Nat → Bool) : Nat → Nat → Bool
  | 0, base => P base
  | k + 1, base => allPow2 P k base && allPow2 P k (base + 2 ^ k)

/-- **Pure-Kernel Exact 1D Extremal (`0 native_decide`)**: `r_3(ℤ/9ℤ) = 4` (witness `{0,1,3,4}`, all `2^9 = 512` subsets). -/
theorem r3_z9_1d_exact :
    (is3APFreeMask 9 27 = true ∧ maskPop 9 27 = 4) ∧
    allPow2 (fun mask => !is3APFreeMask 9 mask || decide (maskPop 9 mask ≤ 4)) 9 0 = true := by
  decide

/-- **Pure-Kernel Exact 1D Extremal (`0 native_decide`)**: `r_3(ℤ/8ℤ) = 4` (witness `{0,1,3,4}`, all `2^8 = 256` subsets). -/
theorem r3_z8_1d_exact :
    (is3APFreeMask 8 27 = true ∧ maskPop 8 27 = 4) ∧
    allPow2 (fun mask => !is3APFreeMask 8 mask || decide (maskPop 8 mask ≤ 4)) 8 0 = true := by
  decide

/-- **Pure-Kernel Exact 1D Extremal (`0 native_decide`)**: `r_4(ℤ/8ℤ) = 5` (distinct 4-APs, witness `{0,1,2,4,5}`, mask `55`, all `2^8 = 256` subsets). -/
theorem r4_z8_1d_exact :
    (is4APFreeDistinctMask 8 55 = true ∧ maskPop 8 55 = 5) ∧
    allPow2 (fun mask => !is4APFreeDistinctMask 8 mask || decide (maskPop 8 mask ≤ 5)) 8 0 = true := by
  decide

/-- **Pure-Kernel Exact 1D Extremal (`0 native_decide`)**: `r_4(ℤ/9ℤ) = 6` (distinct 4-APs, witness `{0,1,3,4,6,7}`, mask `219`, all `2^9 = 512` subsets). -/
theorem r4_z9_1d_exact :
    (is4APFreeDistinctMask 9 219 = true ∧ maskPop 9 219 = 6) ∧
    allPow2 (fun mask => !is4APFreeDistinctMask 9 mask || decide (maskPop 9 mask ≤ 6)) 9 0 = true := by
  decide

end Wave7Crowns.AllPrimeP2SliceRank
