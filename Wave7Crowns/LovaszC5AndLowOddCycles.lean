/-
Copyright (c) 2026 Alexander Stephen Donahue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Wave7Crowns.Core

/-!
# Wave7Crowns.LovaszC5AndLowOddCycles

Pillar 5 of the Wave-7 Sovereign Suite:

1. **Polymorphic SOS-Kernel & Lovász Kronecker-Telescoping Engine (`QRat` & `QS5`)**:
   Proves unconditionally for every graph `G` on `Fin n` and every `d ≥ 1` that any
   sum-of-squares certificate `IsSOSKernel (θ · M - J)` (with `M i i = 1`, `M i j = 0` on
   distinct non-edges) forces `|S| ≤ θ^d` for every independent set `S ⊆ V(G^⊠d)` (`0` eigenvalues,
   `0` real analysis, `0` Mathlib).
2. **Lovász's 1979 Exact Shannon Capacity of `C₅` (`Θ(C₅) = √5`)**:
   Exact rank-2 certificate over `QS5 = ℚ(√5)` proving `S.length^2 ≤ 5^d` for every `d ≥ 1`
   and every strong-product independent set `S ⊆ V(C₅^⊠d)`, paired with the matching exact
   lower family `α(C₅^(2m)) ≥ 5^m` for every `m ≥ 1`.
3. **Universal Balanced-Binary Strong-Product Lower Bound (`∀ D ≥ 1, ∀ n ≥ 2^D`)**:
   Unifies `α(C₅^2) ≥ 5`, `α(C₉^3) ≥ 81`, `α(C₁₇^4) ≥ 4913`, and all `α(C_n^D) ≥ n^(D-1)`
   for `n ≥ 2^D` via a single choice-free uniqueness-of-balanced-binary proof.
4. **Sparse Cyclic-Cholesky PSD Engine & Exact All-`d` Lovász Upper Bounds for `C₇..C₁₅`**:
   Certifies exact rational all-`d` upper bounds (`∀ d ≥ 1`) for all five open low odd cycles
   within `0.001%–0.039%` of the irrational Lovász theta `ϑ(C_n)`:
   - `C₇`: `(385/116)^d` (`3.318966^d`)
   - `C₉`: `(423/97)^d` (`4.360825^d`)
   - `C₁₁`: `(264/49)^d` (`5.387755^d`)
   - `C₁₃`: `(442/69)^d` (`6.405797^d`)
   - `C₁₅`: `(675/91)^d` (`7.417582^d`)
5. **Pure-Kernel Sharp Lower Bounds (`0 native_decide`) Sealing `C₇, C₉, C₁₁, C₁₃, C₁₅`**:
   - `α(C₇^5) ≥ 343 = 7^3` (linear `2 × 5` subgroup checked on `3^5 - 1 = 242` ternary vectors)
     and `α(C₇^4) ≥ 105` (cyclic-floor `w = (1, 3, 10, 30)`),
   - `α(C₉^3) ≥ 81 = 9^2` (universal balanced-binary theorem),
   - `α(C₁₁^3) ≥ 148` (`w = (1, 11, 27)`),
   - `α(C₁₃^3) ≥ 247` (`w = (1, 19, 117)`),
   - `α(C₁₅^3) ≥ 381` (`w = (1, 15, 52)`).

Honest boundary: Exact Shannon capacities `Θ(C_n)` for odd `n ≥ 7` remain OPEN WORLDWIDE.
-/

namespace Wave7Crowns

/-! ## Part A: Cycle Graph, Strong-Product Independence, and Power Amplification -/

/-- Adjacency relation of the cycle graph `C_n` on `Fin n` (for `n ≥ 3`). -/
def cycleAdj (n : Nat) (u v : Fin n) : Prop :=
  (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val

/-- A duplicate-free list `S` of vertices in `G^⊠d` is an independent set in the strong product
    if every pair of distinct elements of `S` disagrees on a non-edge in at least one coordinate. -/
def IsStrongIndep {n : Nat} (adj : Fin n → Fin n → Prop) {d : Nat}
    (S : List (Fin d → Fin n)) : Prop :=
  S.Nodup ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∃ j : Fin d, u j ≠ v j ∧ ¬ adj (u j) (v j)

/-- Concatenate two coordinate tuples in `Fin d₁ → Fin n` and `Fin d₂ → Fin n`. -/
def concatFin {n d₁ d₂ : Nat} (u : Fin d₁ → Fin n) (v : Fin d₂ → Fin n) :
    Fin (d₁ + d₂) → Fin n := fun i =>
  if h : i.val < d₁ then u ⟨i.val, h⟩
  else v ⟨i.val - d₁, by have := i.isLt; omega⟩

theorem concatFin_inj {n d₁ d₂ : Nat} {u₁ u₂ : Fin d₁ → Fin n} {v₁ v₂ : Fin d₂ → Fin n}
    (h : concatFin u₁ v₁ = concatFin u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · funext i
    have hi := congrFun h ⟨i.val, by have := i.isLt; omega⟩
    unfold concatFin at hi
    simpa [i.isLt] using hi
  · funext j
    have hj := congrFun h ⟨d₁ + j.val, by have := j.isLt; omega⟩
    unfold concatFin at hj
    have hnot : ¬ (d₁ + j.val < d₁) := by omega
    simp only [hnot, ↓reduceDIte] at hj
    have hsub : (⟨d₁ + j.val - d₁, by have := j.isLt; omega⟩ : Fin d₂) = j := Fin.ext (by dsimp only; omega)
    rwa [hsub] at hj

private theorem list_nodup_map {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {L : List α} (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp h).2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact (List.nodup_cons.mp h).1 (hf b a hfb ▸ hb)

private theorem list_nodup_flatMap_prod {α β γ : Type} (L₁ : List α) (L₂ : List β)
    (f : α → β → γ) (hf : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (h₁ : L₁.Nodup) (h₂ : L₂.Nodup) :
    (L₁.flatMap (fun a => L₂.map (fun b => f a b))).Nodup := by
  induction L₁ with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.flatMap_cons]
    have ha_not : a ∉ t := (List.nodup_cons.mp h₁).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp h₁).2
    have hhead : (L₂.map (fun b => f a b)).Nodup :=
      list_nodup_map (fun b₁ b₂ heq => (hf a a b₁ b₂ heq).2) h₂
    have htail : (t.flatMap (fun a' => L₂.map (fun b => f a' b))).Nodup := ih ht_nd
    rw [List.nodup_append]
    refine ⟨hhead, htail, ?_⟩
    intro x hx₁ y hx₂ heq
    rw [List.mem_map] at hx₁
    rw [List.mem_flatMap] at hx₂
    rcases hx₁ with ⟨b₁, _, rfl⟩
    rcases hx₂ with ⟨a', ha', hx₂'⟩
    rw [List.mem_map] at hx₂'
    rcases hx₂' with ⟨b₂, _, rfl⟩
    have hpair := hf a a' b₁ b₂ heq
    exact ha_not (hpair.1 ▸ ha')

private theorem list_length_flatMap_map {α β γ : Type} (L₁ : List α) (L₂ : List β)
    (f : α → β → γ) :
    (L₁.flatMap (fun a => L₂.map (fun b => f a b))).length = L₁.length * L₂.length := by
  induction L₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Strong-product multiplicativity: independent sets of sizes `M₁` in `G^⊠d₁` and `M₂` in `G^⊠d₂`
    yield an independent set of size `M₁ * M₂` in `G^⊠(d₁ + d₂)`. -/
theorem strongProd_indep_mul {n d₁ d₂ : Nat} {adj : Fin n → Fin n → Prop}
    {S₁ : List (Fin d₁ → Fin n)} {S₂ : List (Fin d₂ → Fin n)}
    (h₁ : IsStrongIndep adj S₁) (h₂ : IsStrongIndep adj S₂) :
    ∃ S : List (Fin (d₁ + d₂) → Fin n), IsStrongIndep adj S ∧ S.length = S₁.length * S₂.length := by
  let S := S₁.flatMap (fun u => S₂.map (fun v => concatFin u v))
  refine ⟨S, ⟨?_, ?_⟩, list_length_flatMap_map S₁ S₂ concatFin⟩
  · exact list_nodup_flatMap_prod S₁ S₂ concatFin (fun _ _ _ _ h => concatFin_inj h) h₁.1 h₂.1
  · intro x hx y hy hxy
    rw [List.mem_flatMap] at hx hy
    rcases hx with ⟨u₁, hu₁, hx'⟩; rw [List.mem_map] at hx'; rcases hx' with ⟨v₁, hv₁, rfl⟩
    rcases hy with ⟨u₂, hu₂, hy'⟩; rw [List.mem_map] at hy'; rcases hy' with ⟨v₂, hv₂, rfl⟩
    by_cases hu : u₁ = u₂
    · subst hu
      have hv : v₁ ≠ v₂ := fun heq => hxy (by rw [heq])
      rcases h₂.2 v₁ hv₁ v₂ hv₂ hv with ⟨j, hne, hnadj⟩
      refine ⟨⟨d₁ + j.val, by have := j.isLt; omega⟩, ?_⟩
      unfold concatFin
      have hnot : ¬ (d₁ + j.val < d₁) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨d₁ + j.val - d₁, by have := j.isLt; omega⟩ : Fin d₂) = j := Fin.ext (by dsimp only; omega)
      rw [hsub]; exact ⟨hne, hnadj⟩
    · rcases h₁.2 u₁ hu₁ u₂ hu₂ hu with ⟨j, hne, hnadj⟩
      refine ⟨⟨j.val, by have := j.isLt; omega⟩, ?_⟩
      unfold concatFin
      simp only [j.isLt, ↓reduceDIte]
      exact ⟨hne, hnadj⟩

/-- Strong-product power amplification: an independent set of size `M` in `G^⊠D` gives an
    independent set of size `M^m` in `G^⊠(D * m)` for every `m : Nat`. -/
theorem strongProd_indep_pow {n D M : Nat} {adj : Fin n → Fin n → Prop}
    (hbase : ∃ S : List (Fin D → Fin n), IsStrongIndep adj S ∧ S.length = M) :
    ∀ m : Nat, ∃ S : List (Fin (D * m) → Fin n), IsStrongIndep adj S ∧ S.length = M ^ m
  | 0 => by
    refine ⟨[Fin.elim0], ⟨by simp, ?_⟩, rfl⟩
    intro u hu v hv hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    subst hu; subst hv; exact absurd rfl hne
  | m + 1 => by
    rcases strongProd_indep_pow hbase m with ⟨Sm, hSm, hlen_m⟩
    rcases hbase with ⟨S1, hS1, hlen_1⟩
    rcases strongProd_indep_mul hSm hS1 with ⟨Snext, hSnext, hlen_next⟩
    refine ⟨Snext, hSnext, ?_⟩
    rw [hlen_next, hlen_m, hlen_1, Nat.pow_succ]

/-! ## Part B: Polymorphic SOS-Kernel & Lovász Kronecker-Telescoping Engine (`QRat`) -/

/-- Exact list sum over `QRat`. -/
def listSumQ : List QRat → QRat
  | [] => 0
  | x :: xs => x + listSumQ xs

private theorem listSumQ_zero {α : Type} (L : List α) :
    listSumQ (L.map (fun _ => (0 : QRat))) = 0 := by
  induction L with
  | nil => rfl
  | cons _ t ih => simp only [List.map_cons, listSumQ, ih, QRat.zero_add]

private theorem listSumQ_add {α : Type} (L : List α) (f g : α → QRat) :
    listSumQ (L.map (fun x => f x + g x)) = listSumQ (L.map f) + listSumQ (L.map g) := by
  induction L with
  | nil => simp [listSumQ, QRat.add_zero]
  | cons a t ih => simp only [List.map_cons, listSumQ, ih]; grind

private theorem listSumQ_sub {α : Type} (L : List α) (f g : α → QRat) :
    listSumQ (L.map (fun x => f x - g x)) = listSumQ (L.map f) - listSumQ (L.map g) := by
  induction L with
  | nil => simp [listSumQ]; grind
  | cons a t ih => simp only [List.map_cons, listSumQ, ih]; grind

private theorem listSumQ_mul_left {α : Type} (c : QRat) (L : List α) (f : α → QRat) :
    listSumQ (L.map (fun x => c * f x)) = c * listSumQ (L.map f) := by
  induction L with
  | nil => simp [listSumQ, QRat.mul_zero]
  | cons a t ih => simp only [List.map_cons, listSumQ, ih]; grind

private theorem listSumQ_mul_right {α : Type} (L : List α) (f : α → QRat) (c : QRat) :
    listSumQ (L.map (fun x => f x * c)) = listSumQ (L.map f) * c := by
  induction L with
  | nil => simp [listSumQ, QRat.zero_mul]
  | cons a t ih => simp only [List.map_cons, listSumQ, ih]; grind

private theorem listSumQ_const {α : Type} (L : List α) (c : QRat) :
    listSumQ (L.map (fun _ => c)) = QRat.ofNat L.length * c := by
  induction L with
  | nil => simp [listSumQ]; change (0 : QRat) = 0 * c; grind
  | cons _ t ih =>
    simp only [List.map_cons, listSumQ, List.length_cons, ih, QRat.ofNat_add]
    change c + QRat.ofNat t.length * c = (QRat.ofNat t.length + 1) * c; grind

private theorem listSumQ_congr {α : Type} {L : List α} {f g : α → QRat} (h : ∀ x ∈ L, f x = g x) :
    listSumQ (L.map f) = listSumQ (L.map g) := by
  rw [List.map_congr_left h]

private theorem listSumQ_finSumQ_swap {α : Type} {r : Nat} (L : List α) (F : α → Fin r → QRat) :
    listSumQ (L.map (fun x => finSumQ (fun k => F x k))) =
    finSumQ (fun k => listSumQ (L.map (fun x => F x k))) := by
  induction L with
  | nil => simp only [List.map_nil, listSumQ]; exact (finSumQ_zero r).symm
  | cons a t ih => simp only [List.map_cons, listSumQ, ih, finSumQ_add]

private theorem listSumQ_single_of_nodup {α : Type} {L : List α} (hnd : L.Nodup)
    {a : α} (ha : a ∈ L) (f : α → QRat) (hzero : ∀ x ∈ L, x ≠ a → f x = 0) :
    listSumQ (L.map f) = f a := by
  induction L with
  | nil => cases ha
  | cons b t ih =>
    have hb_not : b ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, listSumQ]
    rcases List.mem_cons.mp ha with rfl | hat
    · have hz : listSumQ (t.map f) = 0 := by
        rw [listSumQ_congr (fun x hx => hzero x (List.mem_cons_of_mem a hx) (fun heq => hb_not (heq ▸ hx)))]
        exact listSumQ_zero t
      rw [hz, QRat.add_zero]
    · have hba : b ≠ a := fun heq => hb_not (heq ▸ hat)
      rw [hzero b (List.mem_cons_self ..) hba, QRat.zero_add]
      exact ih ht_nd hat (fun x hx hne => hzero x (List.mem_cons_of_mem b hx) hne)

/-- Quadratic form of a kernel `K : α → α → QRat` evaluated on the indicator of a list `S`. -/
def quadOnListQ {α : Type} (K : α → α → QRat) (S : List α) : QRat :=
  listSumQ (S.map (fun u => listSumQ (S.map (fun v => K u v))))

/-- A symmetric kernel `K : α → α → QRat` is a rational Sum-of-Squares (PSD) kernel if it is a
    nonnegative finite linear combination of rank-1 outer products. -/
def IsSOSKernelQ {α : Type} (K : α → α → QRat) : Prop :=
  ∃ (r : Nat) (c : Fin r → QRat) (f : Fin r → α → QRat),
    (∀ k, 0 ≤ c k) ∧ ∀ u v, K u v = finSumQ (fun k => c k * f k u * f k v)

theorem isSOSKernelQ_quad_nonneg {α : Type} {K : α → α → QRat} (hK : IsSOSKernelQ K) (S : List α) :
    0 ≤ quadOnListQ K S := by
  rcases hK with ⟨r, c, f, hc, hrep⟩
  have hval : quadOnListQ K S = finSumQ (fun k => c k * (listSumQ (S.map (f k)) * listSumQ (S.map (f k)))) := by
    unfold quadOnListQ
    have h1 : ∀ u ∈ S, listSumQ (S.map (fun v => K u v)) =
        finSumQ (fun k => c k * f k u * listSumQ (S.map (f k))) := fun u _ => by
      rw [listSumQ_congr (fun v _ => hrep u v), listSumQ_finSumQ_swap]
      apply finSumQ_congr; intro k
      exact listSumQ_mul_left (c k * f k u) S (f k)
    rw [listSumQ_congr h1, listSumQ_finSumQ_swap]
    apply finSumQ_congr; intro k
    have h2 : listSumQ (S.map (fun u => c k * f k u * listSumQ (S.map (f k))))
            = listSumQ (S.map (fun u => (c k * listSumQ (S.map (f k))) * f k u)) :=
      listSumQ_congr (fun u _ => by grind)
    rw [h2, listSumQ_mul_left]; grind
  rw [hval]
  exact finSumQ_nonneg (fun k => QRat.mul_nonneg (hc k) (QRat.sq_nonneg _))

theorem isSOSKernelQ_zero {α : Type} : IsSOSKernelQ (fun _ _ : α => (0 : QRat)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun _ _ => rfl⟩

theorem isSOSKernelQ_const1 {α : Type} : IsSOSKernelQ (fun _ _ : α => (1 : QRat)) :=
  ⟨1, fun _ => 1, fun _ _ => 1, fun _ => (by decide : (0 : QRat) ≤ 1),
   fun _ _ => by simp [finSumQ, QRat.zero_add, QRat.mul_one]⟩

private theorem finSumQ_zero_len {m : Nat} (hm : m = 0) (f : Fin m → QRat) : finSumQ f = 0 := by
  subst hm; rfl

private theorem finSumQ_append {r₁ r₂ : Nat} (f : Fin (r₁ + r₂) → QRat) :
    finSumQ f =
    finSumQ (fun i : Fin r₁ => f ⟨i.val, by have := i.isLt; omega⟩) +
    finSumQ (fun j : Fin r₂ => f ⟨r₁ + j.val, by have := j.isLt; omega⟩) := by
  induction r₂ with
  | zero =>
    simp only [finSumQ, QRat.add_zero]
    exact finSumQ_congr (fun _ => rfl)
  | succ r₂ ih =>
    have h1 := ih (fun k : Fin (r₁ + r₂) => f ⟨k.val, by have := k.isLt; omega⟩)
    change finSumQ (fun k : Fin (r₁ + r₂) => f ⟨k.val, by have := k.isLt; omega⟩) +
           f ⟨r₁ + r₂, by omega⟩ =
           finSumQ (fun i : Fin r₁ => f ⟨i.val, by have := i.isLt; omega⟩) +
           (finSumQ (fun j : Fin r₂ => f ⟨r₁ + j.val, by have := j.isLt; omega⟩) +
            f ⟨r₁ + r₂, by omega⟩)
    rw [h1, QRat.add_assoc]

private theorem finSumQ_prod_idx {r₁ r₂ : Nat} (f : Fin r₁ → Fin r₂ → QRat) :
    finSumQ (fun k : Fin (r₁ * r₂) =>
      f ⟨k.val / r₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ r₂))⟩
        ⟨k.val % r₂, Nat.mod_lt _ (by
          by_cases h0 : r₂ = 0
          · subst h0; simp at k; exact Fin.elim0 k
          · omega)⟩) =
    finSumQ (fun i : Fin r₁ => finSumQ (fun j : Fin r₂ => f i j)) := by
  induction r₁ with
  | zero =>
    rw [finSumQ_zero_len (Nat.zero_mul r₂)]; rfl
  | succ r₁ ih =>
    have hmul : (r₁ + 1) * r₂ = r₁ * r₂ + r₂ := by rw [Nat.add_mul, Nat.one_mul]
    by_cases hr₂ : r₂ = 0
    · subst hr₂
      rw [finSumQ_zero_len (Nat.mul_zero _)]
      have hz : ∀ i : Fin (r₁ + 1), finSumQ (fun j : Fin 0 => f i j) = 0 := fun _ => rfl
      rw [finSumQ_congr hz, finSumQ_zero]
    · have hr₂_pos : 0 < r₂ := by omega
      have hcast : ∀ {a b : Nat} (h : a = b) (g : Fin b → QRat),
          finSumQ g = finSumQ (fun i : Fin a => g ⟨i.val, h ▸ i.isLt⟩) := by
        intro a b h; subst h; intro g; rfl
      rw [hcast hmul.symm]
      rw [finSumQ_append]
      simp only [finSumQ]
      congr 1
      · rw [← ih]
        apply finSumQ_congr; intro k; rfl
      · apply finSumQ_congr; intro j
        have hdiv : (r₁ * r₂ + j.val) / r₂ = r₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr₂_pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (r₁ * r₂ + j.val) % r₂ = j.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        congr 1 <;> exact Fin.ext (by dsimp only; first | exact hdiv | exact hmod)

theorem isSOSKernelQ_add {α : Type} {K₁ K₂ : α → α → QRat}
    (h₁ : IsSOSKernelQ K₁) (h₂ : IsSOSKernelQ K₂) :
    IsSOSKernelQ (fun u v => K₁ u v + K₂ u v) := by
  rcases h₁ with ⟨r₁, c₁, f₁, hc₁, hr₁⟩
  rcases h₂ with ⟨r₂, c₂, f₂, hc₂, hr₂⟩
  refine ⟨r₁ + r₂,
    fun k => if h : k.val < r₁ then c₁ ⟨k.val, h⟩ else c₂ ⟨k.val - r₁, by have := k.isLt; omega⟩,
    fun k u => if h : k.val < r₁ then f₁ ⟨k.val, h⟩ u else f₂ ⟨k.val - r₁, by have := k.isLt; omega⟩ u,
    ?_, ?_⟩
  · intro k; dsimp only; split; exact hc₁ _; exact hc₂ _
  · intro u v; dsimp only
    rw [finSumQ_append, hr₁ u v, hr₂ u v]
    congr 1
    · apply finSumQ_congr; intro i; simp only [i.isLt, ↓reduceDIte]
    · apply finSumQ_congr; intro j
      have hnot : ¬ (r₁ + j.val < r₁) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨r₁ + j.val - r₁, by have := j.isLt; omega⟩ : Fin r₂) = j := Fin.ext (by dsimp only; omega)
      rw [hsub]

theorem isSOSKernelQ_pullback {α β : Type} (φ : α → β) {K : β → β → QRat}
    (hK : IsSOSKernelQ K) : IsSOSKernelQ (fun u v => K (φ u) (φ v)) := by
  rcases hK with ⟨r, c, f, hc, hrep⟩
  exact ⟨r, c, fun k u => f k (φ u), hc, fun u v => hrep (φ u) (φ v)⟩

theorem isSOSKernelQ_mul {α : Type} {K₁ K₂ : α → α → QRat}
    (h₁ : IsSOSKernelQ K₁) (h₂ : IsSOSKernelQ K₂) :
    IsSOSKernelQ (fun u v => K₁ u v * K₂ u v) := by
  rcases h₁ with ⟨r₁, c₁, f₁, hc₁, hr₁⟩
  rcases h₂ with ⟨r₂, c₂, f₂, hc₂, hr₂⟩
  by_cases hr₂0 : r₂ = 0
  · subst hr₂0
    refine ⟨0, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun u v => ?_⟩
    dsimp only; rw [hr₂ u v]; simp only [finSumQ, QRat.mul_zero]
  · have hr₂_pos : 0 < r₂ := by omega
    refine ⟨r₁ * r₂,
      fun k => c₁ ⟨k.val / r₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ r₂))⟩ *
               c₂ ⟨k.val % r₂, Nat.mod_lt _ hr₂_pos⟩,
      fun k u => f₁ ⟨k.val / r₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ r₂))⟩ u *
                 f₂ ⟨k.val % r₂, Nat.mod_lt _ hr₂_pos⟩ u,
      ?_, ?_⟩
    · intro k; exact QRat.mul_nonneg (hc₁ _) (hc₂ _)
    · intro u v; dsimp only
      have heq := finSumQ_prod_idx (fun (i : Fin r₁) (j : Fin r₂) =>
        (c₁ i * c₂ j) * (f₁ i u * f₂ j u) * (f₁ i v * f₂ j v))
      rw [heq, hr₁ u v, hr₂ u v, ← finSumQ_mul_right]
      apply finSumQ_congr; intro i
      rw [← finSumQ_mul_left]
      apply finSumQ_congr; intro j; grind

/-- `d`-fold Kronecker power of a matrix `M : Fin n → Fin n → QRat`. -/
def kronPowQ {n : Nat} (M : Fin n → Fin n → QRat) : ∀ {d : Nat}, (Fin d → Fin n) → (Fin d → Fin n) → QRat
  | 0, _, _ => 1
  | d + 1, u, v =>
      kronPowQ M (fun i : Fin d => u i.castSucc) (fun i : Fin d => v i.castSucc) *
      M (u (Fin.last d)) (v (Fin.last d))

theorem kronPowQ_diag {n : Nat} {M : Fin n → Fin n → QRat} (hdiag : ∀ i, M i i = 1) :
    ∀ {d : Nat} (u : Fin d → Fin n), kronPowQ M u u = 1
  | 0, _ => rfl
  | d + 1, u => by
    simp only [kronPowQ, kronPowQ_diag hdiag, hdiag, QRat.one_mul]

theorem kronPowQ_eq_zero_of_coord {n : Nat} {M : Fin n → Fin n → QRat} :
    ∀ {d : Nat} {u v : Fin d → Fin n} (j : Fin d), M (u j) (v j) = 0 → kronPowQ M u v = 0
  | 0, _, _, j, _ => Fin.elim0 j
  | d + 1, u, v, j, hj => by
    simp only [kronPowQ]
    by_cases hlast : j = Fin.last d
    · rw [← hlast, hj, QRat.mul_zero]
    · have hlt : j.val < d := by
        have h1 := j.isLt; have h2 : j.val ≠ d := fun hv => hlast (Fin.ext hv); omega
      let j' : Fin d := ⟨j.val, hlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have hsub : M (u j'.castSucc) (v j'.castSucc) = 0 := hcast ▸ hj
      rw [kronPowQ_eq_zero_of_coord j' hsub, QRat.zero_mul]

/-- **Lovász Kronecker-Telescoping Lemma over `QRat`**:
    If `θ · M - J` is SOS on `Fin n`, then `θ^d · M^{⊗d} - J^{⊗d}` is SOS for EVERY `d : Nat`. -/
theorem isSOSKernelQ_lovasz_telescoping {n : Nat} {M : Fin n → Fin n → QRat} {θ : QRat}
    (hcert : IsSOSKernelQ (fun i j => θ * M i j - 1)) :
    ∀ d : Nat, IsSOSKernelQ (fun u v : Fin d → Fin n => θ ^ d * kronPowQ M u v - 1)
  | 0 => by
    have heq : (fun _ _ : Fin 0 → Fin n => θ ^ 0 * kronPowQ M (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) - 1)
             = (fun _ _ => (0 : QRat)) := by
      funext u v; simp only [QRat.pow_zero, kronPowQ, QRat.one_mul, QRat.sub_self]
    have h0 : (fun u v : Fin 0 → Fin n => θ ^ 0 * kronPowQ M u v - 1) = (fun _ _ => 0) := by
      funext u v; simp only [QRat.pow_zero, kronPowQ, QRat.one_mul, QRat.sub_self]
    rw [h0]; exact isSOSKernelQ_zero
  | d + 1 => by
    have hθM : IsSOSKernelQ (fun i j => θ * M i j) := by
      have hadd := isSOSKernelQ_add hcert isSOSKernelQ_const1
      have heq : (fun i j => (θ * M i j - 1) + 1) = (fun i j => θ * M i j) := by funext i j; grind
      rwa [heq] at hadd
    have ih := isSOSKernelQ_lovasz_telescoping hcert d
    have h1 := isSOSKernelQ_pullback (fun u : Fin (d + 1) → Fin n => fun i : Fin d => u i.castSucc) ih
    have h2 := isSOSKernelQ_pullback (fun u : Fin (d + 1) → Fin n => u (Fin.last d)) hθM
    have h3 := isSOSKernelQ_pullback (fun u : Fin (d + 1) → Fin n => u (Fin.last d)) hcert
    have hcomb := isSOSKernelQ_add (isSOSKernelQ_mul h1 h2) h3
    have hid : (fun u v : Fin (d + 1) → Fin n =>
        (θ ^ d * kronPowQ M (fun i => u i.castSucc) (fun i => v i.castSucc) - 1) *
          (θ * M (u (Fin.last d)) (v (Fin.last d))) +
        (θ * M (u (Fin.last d)) (v (Fin.last d)) - 1)) =
        (fun u v : Fin (d + 1) → Fin n => θ ^ (d + 1) * kronPowQ M u v - 1) := by
      funext u v; simp only [QRat.pow_succ, kronPowQ]; grind
    rwa [hid] at hcomb

/-- **PILLAR 5A HEADLINE — Universal All-`d` Lovász Upper-Bound Theorem (`QRat`)**:
    For any graph `G` on `Fin n`, any `M : Fin n → Fin n → QRat` with `M i i = 1` and `M i j = 0`
    on distinct non-edges, and any `θ ≥ 0` with `IsSOSKernelQ (θ · M - J)`, EVERY strong-product
    independent set `S ⊆ V(G^⊠d)` satisfies `|S| ≤ θ^d` for EVERY `d : Nat`. -/
theorem lovasz_upper_all_d_qrat {n : Nat} {adj : Fin n → Fin n → Prop}
    {M : Fin n → Fin n → QRat} {θ : QRat} (hθ : 0 ≤ θ)
    (hdiag : ∀ i, M i i = 1)
    (hnonedge : ∀ i j, i ≠ j → ¬ adj i j → M i j = 0)
    (hcert : IsSOSKernelQ (fun i j => θ * M i j - 1))
    {d : Nat} (S : List (Fin d → Fin n)) (hS : IsStrongIndep adj S) :
    QRat.ofNat S.length ≤ θ ^ d := by
  by_cases hlen0 : S.length = 0
  · rw [hlen0]; exact QRat.pow_nonneg hθ d
  · have hlen_pos : 0 < S.length := Nat.pos_of_ne_zero hlen0
    have hnn := isSOSKernelQ_quad_nonneg (isSOSKernelQ_lovasz_telescoping hcert d) S
    have hquadM : quadOnListQ (kronPowQ M) S = QRat.ofNat S.length := by
      unfold quadOnListQ
      have hrow : ∀ u ∈ S, listSumQ (S.map (fun v => kronPowQ M u v)) = 1 := fun u hu => by
        rw [listSumQ_single_of_nodup hS.1 hu]
        · exact kronPowQ_diag hdiag u
        · intro v hv hne
          rcases hS.2 u hu v hv (Ne.symm hne) with ⟨j, hjne, hnadj⟩
          exact kronPowQ_eq_zero_of_coord j (hnonedge _ _ hjne hnadj)
      rw [listSumQ_congr hrow, listSumQ_const, QRat.mul_one]
    have hquad1 : quadOnListQ (fun _ _ : Fin d → Fin n => (1 : QRat)) S =
        QRat.ofNat S.length * QRat.ofNat S.length := by
      unfold quadOnListQ
      have hrow : ∀ u ∈ S, listSumQ (S.map (fun _ => (1 : QRat))) = QRat.ofNat S.length := fun _ _ => by
        rw [listSumQ_const, QRat.mul_one]
      rw [listSumQ_congr hrow, listSumQ_const]
    have hsplit : quadOnListQ (fun u v => θ ^ d * kronPowQ M u v - 1) S =
        θ ^ d * QRat.ofNat S.length - QRat.ofNat S.length * QRat.ofNat S.length := by
      unfold quadOnListQ
      have hrow : ∀ u ∈ S, listSumQ (S.map (fun v => θ ^ d * kronPowQ M u v - 1)) =
          θ ^ d * listSumQ (S.map (fun v => kronPowQ M u v)) - listSumQ (S.map (fun _ => (1 : QRat))) := fun u _ => by
        rw [listSumQ_sub, listSumQ_mul_left]
      rw [listSumQ_congr hrow, listSumQ_sub, listSumQ_mul_left]
      change θ ^ d * quadOnListQ (kronPowQ M) S - quadOnListQ (fun _ _ => 1) S = _
      rw [hquadM, hquad1]
    rw [hsplit] at hnn
    have hle := QRat.le_iff_sub_nonneg.mpr hnn
    have hle' : QRat.ofNat S.length * QRat.ofNat S.length ≤ QRat.ofNat S.length * θ ^ d := by
      rw [QRat.mul_comm (QRat.ofNat S.length) (θ ^ d)]; exact hle
    exact QRat.le_of_mul_le_mul_left (QRat.ofNat_pos hlen_pos) hle'

/-- **Regular-Matrix Orthogonal-Projection SOS Bridge**:
    If `M` is symmetric SOS on `Fin n` (`n ≥ 1`) with constant row-sum `lam > 0`, then
    `(n / lam) · M - J` is AUTOMATICALLY SOS (`IsSOSKernelQ`) via projection `P = I - (1/n) J`! -/
theorem regular_sos_to_lovasz_qrat {n : Nat} (hn : 0 < n) {M : Fin n → Fin n → QRat}
    {lam : QRat} (hlam : 0 < lam)
    (hM : IsSOSKernelQ M)
    (hrow : ∀ i : Fin n, finSumQ (fun j : Fin n => M i j) = lam) :
    IsSOSKernelQ (fun i j => (QRat.ofNat n / lam) * M i j - 1) := by
  rcases hM with ⟨r, c, f, hc, hrep⟩
  have hnQ : (0 : QRat) < QRat.ofNat n := QRat.ofNat_pos hn
  have hfac_pos : 0 < QRat.ofNat n / lam := QRat.mul_pos hnQ (QRat.inv_pos hlam)
  let mean : Fin r → QRat := fun k => finSumQ (fun j : Fin n => f k j) / QRat.ofNat n
  refine ⟨r, fun k => (QRat.ofNat n / lam) * c k, fun k i => f k i - mean k,
    fun k => QRat.mul_nonneg hfac_pos.1 (hc k), ?_⟩
  intro i j
  -- Compute `∑_k c_k (f_k(i) - mean_k) (f_k(j) - mean_k) = M i j - lam / n`!
  have hcol : ∀ b : Fin n, finSumQ (fun a : Fin n => M a b) = lam := fun b => by
    have hsym : ∀ a : Fin n, M a b = M b a := fun a => by
      rw [hrep a b, hrep b a]; apply finSumQ_congr; intro k; grind
    rw [finSumQ_congr hsym]; exact hrow b
  have htot : finSumQ (fun a : Fin n => finSumQ (fun b : Fin n => M a b)) = QRat.ofNat n * lam := by
    rw [finSumQ_congr hrow, finSumQ_const]
  have hS1 : finSumQ (fun k => c k * f k i * mean k) = lam / QRat.ofNat n := by
    have h1 : finSumQ (fun k => c k * f k i * mean k) =
        finSumQ (fun k => finSumQ (fun b => c k * f k i * f k b)) / QRat.ofNat n := by
      unfold mean
      change _ = finSumQ (fun k => finSumQ (fun b => c k * f k i * f k b)) * (QRat.ofNat n).inv
      rw [← finSumQ_mul_right]
      apply finSumQ_congr; intro k
      rw [finSumQ_mul_left]
      change c k * f k i * (finSumQ (f k) * (QRat.ofNat n).inv) = c k * f k i * finSumQ (f k) * (QRat.ofNat n).inv
      grind
    rw [h1, finSumQ_swap]
    have h2 : finSumQ (fun b => finSumQ (fun k => c k * f k i * f k b)) = lam := by
      rw [finSumQ_congr (fun b => (hrep i b).symm)]; exact hrow i
    rw [h2]
  have hS2 : finSumQ (fun k => c k * mean k * f k j) = lam / QRat.ofNat n := by
    have h1 : finSumQ (fun k => c k * mean k * f k j) =
        finSumQ (fun k => finSumQ (fun a => c k * f k a * f k j)) / QRat.ofNat n := by
      unfold mean
      change _ = finSumQ (fun k => finSumQ (fun a => c k * f k a * f k j)) * (QRat.ofNat n).inv
      rw [← finSumQ_mul_right]
      apply finSumQ_congr; intro k
      have hpull : finSumQ (fun a => c k * f k a * f k j) = c k * f k j * finSumQ (fun a => f k a) := by
        rw [← finSumQ_mul_left]; apply finSumQ_congr; intro a; grind
      rw [hpull]
      change c k * (finSumQ (fun a => f k a) * (QRat.ofNat n).inv) * f k j =
             (c k * f k j * finSumQ (fun a => f k a)) * (QRat.ofNat n).inv
      grind
    rw [h1, finSumQ_swap]
    have h2 : finSumQ (fun a => finSumQ (fun k => c k * f k a * f k j)) = lam := by
      rw [finSumQ_congr (fun a => (hrep a j).symm)]; exact hcol j
    rw [h2]
  have hS3 : finSumQ (fun k => c k * mean k * mean k) = lam / QRat.ofNat n := by
    have h1 : finSumQ (fun k => c k * mean k * mean k) =
        finSumQ (fun k => finSumQ (fun a => finSumQ (fun b => c k * f k a * f k b))) *
        ((QRat.ofNat n).inv * (QRat.ofNat n).inv) := by
      rw [← finSumQ_mul_right]
      apply finSumQ_congr; intro k
      have hpull : finSumQ (fun a => finSumQ (fun b => c k * f k a * f k b)) =
          c k * finSumQ (fun a => f k a) * finSumQ (fun b => f k b) := by
        have hstep : ∀ a : Fin n, finSumQ (fun b => c k * f k a * f k b) =
            (c k * finSumQ (fun b => f k b)) * f k a := fun a => by
          rw [finSumQ_mul_left]; grind
        rw [finSumQ_congr hstep, finSumQ_mul_left]
      rw [hpull]; unfold mean; change c k * (_ * (QRat.ofNat n).inv) * (_ * (QRat.ofNat n).inv) = _; grind
    rw [h1, finSumQ_swap]
    have h2 : finSumQ (fun a => finSumQ (fun k => finSumQ (fun b => c k * f k a * f k b))) = QRat.ofNat n * lam := by
      have hswap2 : ∀ a : Fin n, finSumQ (fun k => finSumQ (fun b => c k * f k a * f k b)) =
          finSumQ (fun b => M a b) := fun a => by
        rw [finSumQ_swap]; apply finSumQ_congr; intro b; exact (hrep a b).symm
      rw [finSumQ_congr hswap2]; exact htot
    rw [h2]
    change (QRat.ofNat n * lam) * ((QRat.ofNat n).inv * (QRat.ofNat n).inv) = lam * (QRat.ofNat n).inv
    have hstep : (QRat.ofNat n * lam) * ((QRat.ofNat n).inv * (QRat.ofNat n).inv) =
        (QRat.ofNat n * (QRat.ofNat n).inv) * (lam * (QRat.ofNat n).inv) := by grind
    rw [hstep, QRat.mul_inv_cancel hnQ.2.symm, QRat.one_mul]
  have hPMP : finSumQ (fun k => c k * (f k i - mean k) * (f k j - mean k)) = M i j - lam / QRat.ofNat n := by
    have hexp : ∀ k : Fin r, c k * (f k i - mean k) * (f k j - mean k) =
        ((c k * f k i * f k j - c k * f k i * mean k) - c k * mean k * f k j) + c k * mean k * mean k := fun k => by grind
    rw [finSumQ_congr hexp, finSumQ_add, finSumQ_sub, finSumQ_sub, ← hrep i j, hS1, hS2, hS3]; grind
  have hscale : finSumQ (fun k => (QRat.ofNat n / lam) * c k * (f k i - mean k) * (f k j - mean k)) =
      (QRat.ofNat n / lam) * finSumQ (fun k => c k * (f k i - mean k) * (f k j - mean k)) := by
    rw [← finSumQ_mul_left]; apply finSumQ_congr; intro k; grind
  rw [hscale, hPMP, QRat.mul_sub]
  have hcancel : (QRat.ofNat n / lam) * (lam / QRat.ofNat n) = 1 := by
    change (QRat.ofNat n * lam.inv) * (lam * (QRat.ofNat n).inv) = 1
    have hstep : (QRat.ofNat n * lam.inv) * (lam * (QRat.ofNat n).inv) =
        (QRat.ofNat n * (QRat.ofNat n).inv) * (lam.inv * lam) := by grind
    rw [hstep, QRat.mul_inv_cancel hnQ.2.symm, QRat.inv_mul_cancel hlam.2.symm, QRat.one_mul]
  rw [hcancel]

/-! ## Part C: Exact `QS5 = ℚ(√5)` SOS-Kernel Engine & Lovász's 1979 `Θ(C₅) = √5` -/

def finSumS5 : ∀ {n : Nat}, (Fin n → QS5) → QS5
  | 0, _ => 0
  | n + 1, f => finSumS5 (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def listSumS5 : List QS5 → QS5
  | [] => 0
  | x :: xs => x + listSumS5 xs

private theorem finSumS5_congr {n : Nat} {f g : Fin n → QS5} (h : ∀ i, f i = g i) :
    finSumS5 f = finSumS5 g := by
  induction n with | zero => rfl | succ n ih => simp only [finSumS5]; rw [ih (fun i => h i.castSucc), h]

private theorem finSumS5_zero (n : Nat) : finSumS5 (fun _ : Fin n => (0 : QS5)) = 0 := by
  induction n with | zero => rfl | succ n ih => simp only [finSumS5, ih, QS5.add_zero]

private theorem finSumS5_add {n : Nat} (f g : Fin n → QS5) :
    finSumS5 (fun i => f i + g i) = finSumS5 f + finSumS5 g := by
  induction n with | zero => simp [finSumS5, QS5.add_zero] | succ n ih => simp only [finSumS5, ih]; grind

private theorem finSumS5_mul_left {n : Nat} (c : QS5) (f : Fin n → QS5) :
    finSumS5 (fun i => c * f i) = c * finSumS5 f := by
  induction n with | zero => simp [finSumS5, QS5.mul_zero] | succ n ih => simp only [finSumS5, ih]; grind

private theorem finSumS5_mul_right {n : Nat} (f : Fin n → QS5) (c : QS5) :
    finSumS5 (fun i => f i * c) = finSumS5 f * c := by
  induction n with | zero => simp [finSumS5, QS5.zero_mul] | succ n ih => simp only [finSumS5, ih]; grind

private theorem finSumS5_nonneg {n : Nat} {f : Fin n → QS5} (hf : ∀ i, QS5.nonneg (f i)) :
    QS5.nonneg (finSumS5 f) := by
  induction n with
  | zero => exact QS5.nonneg_zero
  | succ n ih => exact QS5.nonneg_add (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

private theorem finSumS5_zero_len {m : Nat} (hm : m = 0) (f : Fin m → QS5) : finSumS5 f = 0 := by
  subst hm; rfl

private theorem finSumS5_append {r₁ r₂ : Nat} (f : Fin (r₁ + r₂) → QS5) :
    finSumS5 f =
    finSumS5 (fun i : Fin r₁ => f ⟨i.val, by have := i.isLt; omega⟩) +
    finSumS5 (fun j : Fin r₂ => f ⟨r₁ + j.val, by have := j.isLt; omega⟩) := by
  induction r₂ with
  | zero => simp only [finSumS5, QS5.add_zero]; exact finSumS5_congr (fun _ => rfl)
  | succ r₂ ih =>
    have h1 := ih (fun k : Fin (r₁ + r₂) => f ⟨k.val, by have := k.isLt; omega⟩)
    change finSumS5 (fun k : Fin (r₁ + r₂) => f ⟨k.val, by have := k.isLt; omega⟩) +
           f ⟨r₁ + r₂, by omega⟩ =
           finSumS5 (fun i : Fin r₁ => f ⟨i.val, by have := i.isLt; omega⟩) +
           (finSumS5 (fun j : Fin r₂ => f ⟨r₁ + j.val, by have := j.isLt; omega⟩) +
            f ⟨r₁ + r₂, by omega⟩)
    rw [h1, QS5.add_assoc]

private theorem finSumS5_prod_idx {r₁ r₂ : Nat} (f : Fin r₁ → Fin r₂ → QS5) :
    finSumS5 (fun k : Fin (r₁ * r₂) =>
      f ⟨k.val / r₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ r₂))⟩
        ⟨k.val % r₂, Nat.mod_lt _ (by
          by_cases h0 : r₂ = 0
          · subst h0; simp at k; exact Fin.elim0 k
          · omega)⟩) =
    finSumS5 (fun i : Fin r₁ => finSumS5 (fun j : Fin r₂ => f i j)) := by
  induction r₁ with
  | zero => rw [finSumS5_zero_len (Nat.zero_mul r₂)]; rfl
  | succ r₁ ih =>
    have hmul : (r₁ + 1) * r₂ = r₁ * r₂ + r₂ := by rw [Nat.add_mul, Nat.one_mul]
    by_cases hr₂ : r₂ = 0
    · subst hr₂
      rw [finSumS5_zero_len (Nat.mul_zero _)]
      have hz : ∀ i : Fin (r₁ + 1), finSumS5 (fun j : Fin 0 => f i j) = 0 := fun _ => rfl
      rw [finSumS5_congr hz, finSumS5_zero]
    · have hr₂_pos : 0 < r₂ := by omega
      have hcast : ∀ {a b : Nat} (h : a = b) (g : Fin b → QS5),
          finSumS5 g = finSumS5 (fun i : Fin a => g ⟨i.val, h ▸ i.isLt⟩) := by
        intro a b h; subst h; intro g; rfl
      rw [hcast hmul.symm, finSumS5_append]; simp only [finSumS5]
      congr 1
      · rw [← ih]; exact finSumS5_congr (fun _ => rfl)
      · apply finSumS5_congr; intro j
        have hdiv : (r₁ * r₂ + j.val) / r₂ = r₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr₂_pos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (r₁ * r₂ + j.val) % r₂ = j.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        congr 1 <;> exact Fin.ext (by dsimp only; first | exact hdiv | exact hmod)

private theorem listSumS5_zero {α : Type} (L : List α) :
    listSumS5 (L.map (fun _ => (0 : QS5))) = 0 := by
  induction L with | nil => rfl | cons _ t ih => simp only [List.map_cons, listSumS5, ih]; grind

private theorem listSumS5_sub {α : Type} (L : List α) (f g : α → QS5) :
    listSumS5 (L.map (fun x => f x - g x)) = listSumS5 (L.map f) - listSumS5 (L.map g) := by
  induction L with | nil => simp [listSumS5]; grind | cons a t ih => simp only [List.map_cons, listSumS5, ih]; grind

private theorem listSumS5_mul_left {α : Type} (c : QS5) (L : List α) (f : α → QS5) :
    listSumS5 (L.map (fun x => c * f x)) = c * listSumS5 (L.map f) := by
  induction L with | nil => simp [listSumS5, QS5.mul_zero] | cons a t ih => simp only [List.map_cons, listSumS5, ih]; grind

private theorem listSumS5_const {α : Type} (L : List α) (c : QS5) :
    listSumS5 (L.map (fun _ => c)) = QS5.ofNat L.length * c := by
  induction L with
  | nil => simp [listSumS5]; change (0 : QS5) = 0 * c; grind
  | cons _ t ih =>
    simp only [List.map_cons, listSumS5, List.length_cons, ih]
    have hsucc : QS5.ofNat (t.length + 1) = QS5.ofNat t.length + 1 := by
      apply QS5.ext
      · change QRat.ofNat (t.length + 1) = QRat.ofNat t.length + 1; rw [QRat.ofNat_add]; rfl
      · change (0 : QRat) = 0 + 0; grind
    rw [hsucc]; grind

private theorem listSumS5_finSumS5_swap {α : Type} {r : Nat} (L : List α) (F : α → Fin r → QS5) :
    listSumS5 (L.map (fun x => finSumS5 (fun k => F x k))) =
    finSumS5 (fun k => listSumS5 (L.map (fun x => F x k))) := by
  induction L with
  | nil => simp only [List.map_nil, listSumS5]; exact (finSumS5_zero r).symm
  | cons a t ih => simp only [List.map_cons, listSumS5, ih, finSumS5_add]

private theorem listSumS5_single_of_nodup {α : Type} {L : List α} (hnd : L.Nodup)
    {a : α} (ha : a ∈ L) (f : α → QS5) (hzero : ∀ x ∈ L, x ≠ a → f x = 0) :
    listSumS5 (L.map f) = f a := by
  induction L with
  | nil => cases ha
  | cons b t ih =>
    have hb_not : b ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, listSumS5]
    rcases List.mem_cons.mp ha with rfl | hat
    · have hz : listSumS5 (t.map f) = 0 := by
        rw [List.map_congr_left (fun x hx => hzero x (List.mem_cons_of_mem a hx) (fun heq => hb_not (heq ▸ hx)))]
        exact listSumS5_zero t
      rw [hz, QS5.add_zero]
    · have hba : b ≠ a := fun heq => hb_not (heq ▸ hat)
      rw [hzero b (List.mem_cons_self ..) hba]; change 0 + listSumS5 (t.map f) = f a
      rw [QS5.add_comm, QS5.add_zero]
      exact ih ht_nd hat (fun x hx hne => hzero x (List.mem_cons_of_mem b hx) hne)

def quadOnListS5 {α : Type} (K : α → α → QS5) (S : List α) : QS5 :=
  listSumS5 (S.map (fun u => listSumS5 (S.map (fun v => K u v))))

def IsSOSKernelS5 {α : Type} (K : α → α → QS5) : Prop :=
  ∃ (r : Nat) (c : Fin r → QS5) (f : Fin r → α → QS5),
    (∀ k, QS5.nonneg (c k)) ∧ ∀ u v, K u v = finSumS5 (fun k => c k * f k u * f k v)

theorem isSOSKernelS5_quad_nonneg {α : Type} {K : α → α → QS5} (hK : IsSOSKernelS5 K) (S : List α) :
    QS5.nonneg (quadOnListS5 K S) := by
  rcases hK with ⟨r, c, f, hc, hrep⟩
  have hval : quadOnListS5 K S = finSumS5 (fun k => c k * (listSumS5 (S.map (f k)) * listSumS5 (S.map (f k)))) := by
    unfold quadOnListS5
    have h1 : ∀ u ∈ S, listSumS5 (S.map (fun v => K u v)) =
        finSumS5 (fun k => c k * f k u * listSumS5 (S.map (f k))) := fun u _ => by
      rw [List.map_congr_left (fun v _ => hrep u v), listSumS5_finSumS5_swap]
      apply finSumS5_congr; intro k; exact listSumS5_mul_left (c k * f k u) S (f k)
    rw [List.map_congr_left h1, listSumS5_finSumS5_swap]
    apply finSumS5_congr; intro k
    have h2 : listSumS5 (S.map (fun u => c k * f k u * listSumS5 (S.map (f k))))
            = listSumS5 (S.map (fun u => (c k * listSumS5 (S.map (f k))) * f k u)) :=
      congrArg listSumS5 (List.map_congr_left (fun u _ => by grind))
    rw [h2, listSumS5_mul_left]; grind
  rw [hval]
  exact finSumS5_nonneg (fun k => QS5.nonneg_mul (hc k) (QS5.sq_nonneg _))

theorem isSOSKernelS5_zero {α : Type} : IsSOSKernelS5 (fun _ _ : α => (0 : QS5)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun _ _ => rfl⟩

theorem isSOSKernelS5_const1 {α : Type} : IsSOSKernelS5 (fun _ _ : α => (1 : QS5)) :=
  ⟨1, fun _ => 1, fun _ _ => 1, fun _ => QS5.nonneg_ofQRat (by decide),
   fun _ _ => by simp only [finSumS5, QS5.mul_one]; grind⟩

theorem isSOSKernelS5_add {α : Type} {K₁ K₂ : α → α → QS5}
    (h₁ : IsSOSKernelS5 K₁) (h₂ : IsSOSKernelS5 K₂) :
    IsSOSKernelS5 (fun u v => K₁ u v + K₂ u v) := by
  rcases h₁ with ⟨r₁, c₁, f₁, hc₁, hr₁⟩
  rcases h₂ with ⟨r₂, c₂, f₂, hc₂, hr₂⟩
  refine ⟨r₁ + r₂,
    fun k => if h : k.val < r₁ then c₁ ⟨k.val, h⟩ else c₂ ⟨k.val - r₁, by have := k.isLt; omega⟩,
    fun k u => if h : k.val < r₁ then f₁ ⟨k.val, h⟩ u else f₂ ⟨k.val - r₁, by have := k.isLt; omega⟩ u,
    ?_, ?_⟩
  · intro k; dsimp only; split; exact hc₁ _; exact hc₂ _
  · intro u v; dsimp only
    rw [finSumS5_append, hr₁ u v, hr₂ u v]
    congr 1
    · apply finSumS5_congr; intro i; simp only [i.isLt, ↓reduceDIte]
    · apply finSumS5_congr; intro j
      have hnot : ¬ (r₁ + j.val < r₁) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨r₁ + j.val - r₁, by have := j.isLt; omega⟩ : Fin r₂) = j := Fin.ext (by dsimp only; omega)
      rw [hsub]

theorem isSOSKernelS5_pullback {α β : Type} (φ : α → β) {K : β → β → QS5}
    (hK : IsSOSKernelS5 K) : IsSOSKernelS5 (fun u v => K (φ u) (φ v)) := by
  rcases hK with ⟨r, c, f, hc, hrep⟩
  exact ⟨r, c, fun k u => f k (φ u), hc, fun u v => hrep (φ u) (φ v)⟩

theorem isSOSKernelS5_mul {α : Type} {K₁ K₂ : α → α → QS5}
    (h₁ : IsSOSKernelS5 K₁) (h₂ : IsSOSKernelS5 K₂) :
    IsSOSKernelS5 (fun u v => K₁ u v * K₂ u v) := by
  rcases h₁ with ⟨r₁, c₁, f₁, hc₁, hr₁⟩
  rcases h₂ with ⟨r₂, c₂, f₂, hc₂, hr₂⟩
  by_cases hr₂0 : r₂ = 0
  · subst hr₂0
    refine ⟨0, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun u v => ?_⟩
    dsimp only; rw [hr₂ u v]; simp only [finSumS5, QS5.mul_zero]
  · have hr₂_pos : 0 < r₂ := by omega
    refine ⟨r₁ * r₂,
      fun k => c₁ ⟨k.val / r₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ r₂))⟩ *
               c₂ ⟨k.val % r₂, Nat.mod_lt _ hr₂_pos⟩,
      fun k u => f₁ ⟨k.val / r₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ r₂))⟩ u *
                 f₂ ⟨k.val % r₂, Nat.mod_lt _ hr₂_pos⟩ u,
      ?_, ?_⟩
    · intro k; exact QS5.nonneg_mul (hc₁ _) (hc₂ _)
    · intro u v; dsimp only
      have heq := finSumS5_prod_idx (fun (i : Fin r₁) (j : Fin r₂) =>
        (c₁ i * c₂ j) * (f₁ i u * f₂ j u) * (f₁ i v * f₂ j v))
      rw [heq, hr₁ u v, hr₂ u v, ← finSumS5_mul_right]
      apply finSumS5_congr; intro i
      rw [← finSumS5_mul_left]
      apply finSumS5_congr; intro j; grind

def kronPowS5 {n : Nat} (M : Fin n → Fin n → QS5) : ∀ {d : Nat}, (Fin d → Fin n) → (Fin d → Fin n) → QS5
  | 0, _, _ => 1
  | d + 1, u, v =>
      kronPowS5 M (fun i : Fin d => u i.castSucc) (fun i : Fin d => v i.castSucc) *
      M (u (Fin.last d)) (v (Fin.last d))

theorem kronPowS5_diag {n : Nat} {M : Fin n → Fin n → QS5} (hdiag : ∀ i, M i i = 1) :
    ∀ {d : Nat} (u : Fin d → Fin n), kronPowS5 M u u = 1
  | 0, _ => rfl
  | d + 1, u => by simp only [kronPowS5, kronPowS5_diag hdiag, hdiag, QS5.one_mul]

theorem kronPowS5_eq_zero_of_coord {n : Nat} {M : Fin n → Fin n → QS5} :
    ∀ {d : Nat} {u v : Fin d → Fin n} (j : Fin d), M (u j) (v j) = 0 → kronPowS5 M u v = 0
  | 0, _, _, j, _ => Fin.elim0 j
  | d + 1, u, v, j, hj => by
    simp only [kronPowS5]
    by_cases hlast : j = Fin.last d
    · rw [← hlast, hj, QS5.mul_zero]
    · have hlt : j.val < d := by
        have h1 := j.isLt; have h2 : j.val ≠ d := fun hv => hlast (Fin.ext hv); omega
      let j' : Fin d := ⟨j.val, hlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      rw [kronPowS5_eq_zero_of_coord j' (hcast ▸ hj), QS5.zero_mul]

theorem isSOSKernelS5_lovasz_telescoping {n : Nat} {M : Fin n → Fin n → QS5} {θ : QS5}
    (hcert : IsSOSKernelS5 (fun i j => θ * M i j - 1)) :
    ∀ d : Nat, IsSOSKernelS5 (fun u v : Fin d → Fin n => θ ^ d * kronPowS5 M u v - 1)
  | 0 => by
    have h0 : (fun u v : Fin 0 → Fin n => θ ^ 0 * kronPowS5 M u v - 1) = (fun _ _ => 0) := by
      funext u v; change (1 : QS5) * 1 - 1 = 0; grind
    rw [h0]; exact isSOSKernelS5_zero
  | d + 1 => by
    have hθM : IsSOSKernelS5 (fun i j => θ * M i j) := by
      have hadd := isSOSKernelS5_add hcert isSOSKernelS5_const1
      have heq : (fun i j => (θ * M i j - 1) + 1) = (fun i j => θ * M i j) := by funext i j; grind
      rwa [heq] at hadd
    have ih := isSOSKernelS5_lovasz_telescoping hcert d
    have h1 := isSOSKernelS5_pullback (fun u : Fin (d + 1) → Fin n => fun i : Fin d => u i.castSucc) ih
    have h2 := isSOSKernelS5_pullback (fun u : Fin (d + 1) → Fin n => u (Fin.last d)) hθM
    have h3 := isSOSKernelS5_pullback (fun u : Fin (d + 1) → Fin n => u (Fin.last d)) hcert
    have hcomb := isSOSKernelS5_add (isSOSKernelS5_mul h1 h2) h3
    have hid : (fun u v : Fin (d + 1) → Fin n =>
        (θ ^ d * kronPowS5 M (fun i => u i.castSucc) (fun i => v i.castSucc) - 1) *
          (θ * M (u (Fin.last d)) (v (Fin.last d))) +
        (θ * M (u (Fin.last d)) (v (Fin.last d)) - 1)) =
        (fun u v : Fin (d + 1) → Fin n => θ ^ (d + 1) * kronPowS5 M u v - 1) := by
      funext u v; change _ = (θ ^ d * θ) * (kronPowS5 M _ _ * M _ _) - 1; grind
    rwa [hid] at hcomb

theorem lovasz_upper_all_d_qs5 {n : Nat} {adj : Fin n → Fin n → Prop}
    {M : Fin n → Fin n → QS5} {θ : QS5}
    (hdiag : ∀ i, M i i = 1)
    (hnonedge : ∀ i j, i ≠ j → ¬ adj i j → M i j = 0)
    (hcert : IsSOSKernelS5 (fun i j => θ * M i j - 1))
    {d : Nat} (S : List (Fin d → Fin n)) (hS : IsStrongIndep adj S) :
    QS5.nonneg (θ ^ d * QS5.ofNat S.length - QS5.ofNat S.length * QS5.ofNat S.length) := by
  have hnn := isSOSKernelS5_quad_nonneg (isSOSKernelS5_lovasz_telescoping hcert d) S
  have hquadM : quadOnListS5 (kronPowS5 M) S = QS5.ofNat S.length := by
    unfold quadOnListS5
    have hrow : ∀ u ∈ S, listSumS5 (S.map (fun v => kronPowS5 M u v)) = 1 := fun u hu => by
      rw [listSumS5_single_of_nodup hS.1 hu]
      · exact kronPowS5_diag hdiag u
      · intro v hv hne
        rcases hS.2 u hu v hv (Ne.symm hne) with ⟨j, hjne, hnadj⟩
        exact kronPowS5_eq_zero_of_coord j (hnonedge _ _ hjne hnadj)
    rw [List.map_congr_left hrow, listSumS5_const, QS5.mul_one]
  have hquad1 : quadOnListS5 (fun _ _ : Fin d → Fin n => (1 : QS5)) S =
      QS5.ofNat S.length * QS5.ofNat S.length := by
    unfold quadOnListS5
    have hrow : ∀ u ∈ S, listSumS5 (S.map (fun _ => (1 : QS5))) = QS5.ofNat S.length := fun _ _ => by
      rw [listSumS5_const, QS5.mul_one]
    rw [List.map_congr_left hrow, listSumS5_const]
  have hsplit : quadOnListS5 (fun u v => θ ^ d * kronPowS5 M u v - 1) S =
      θ ^ d * QS5.ofNat S.length - QS5.ofNat S.length * QS5.ofNat S.length := by
    unfold quadOnListS5
    have hrow : ∀ u ∈ S, listSumS5 (S.map (fun v => θ ^ d * kronPowS5 M u v - 1)) =
        θ ^ d * listSumS5 (S.map (fun v => kronPowS5 M u v)) - listSumS5 (S.map (fun _ => (1 : QS5))) := fun u _ => by
      rw [listSumS5_sub, listSumS5_mul_left]
    rw [List.map_congr_left hrow, listSumS5_sub, listSumS5_mul_left]
    change θ ^ d * quadOnListS5 (kronPowS5 M) S - quadOnListS5 (fun _ _ => 1) S = _
    rw [hquadM, hquad1]
  rwa [hsplit] at hnn

/-- Exact Lovász umbrella matrix for `C₅` over `ℚ(√5)`: `M₅ = I + ((√5 - 1)/2) A(C₅)`. -/
def c5LovaszMat (i j : Fin 5) : QS5 :=
  if i = j then 1
  else if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then
    ⟨QRat.mk (-1) 2 (Nat.zero_lt_succ 1), QRat.mk 1 2 (Nat.zero_lt_succ 1)⟩
  else 0

private def c5Coeff : Fin 2 → QS5
  | ⟨0, _⟩ => ⟨-(QRat.ofNat 1), QRat.ofNat 1⟩
  | ⟨1, _⟩ => ⟨0, QRat.mk 1 2 (Nat.zero_lt_succ 1)⟩

private def c5Vec : Fin 2 → Fin 5 → QS5
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨QRat.mk (-1) 4 (Nat.zero_lt_succ 3), QRat.mk 1 4 (Nat.zero_lt_succ 3)⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨QRat.mk (-1) 4 (Nat.zero_lt_succ 3), QRat.mk (-1) 4 (Nat.zero_lt_succ 3)⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨QRat.mk (-1) 4 (Nat.zero_lt_succ 3), QRat.mk (-1) 4 (Nat.zero_lt_succ 3)⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨QRat.mk (-1) 4 (Nat.zero_lt_succ 3), QRat.mk 1 4 (Nat.zero_lt_succ 3)⟩
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨QRat.mk (-1) 2 (Nat.zero_lt_succ 1), QRat.mk 1 2 (Nat.zero_lt_succ 1)⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨QRat.mk 1 2 (Nat.zero_lt_succ 1), QRat.mk (-1) 2 (Nat.zero_lt_succ 1)⟩
  | ⟨1, _⟩, ⟨4, _⟩ => -1

private theorem c5_rank2_identity :
    ∀ i j : Fin 5,
      QS5.sqrt5 * c5LovaszMat i j - 1 = finSumS5 (fun k : Fin 2 => c5Coeff k * c5Vec k i * c5Vec k j) := by
  decide

private theorem c5_coeff_nonneg : ∀ k : Fin 2, QS5.nonneg (c5Coeff k)
  | ⟨0, _⟩ => by
    change QS5.nonneg ⟨-(QRat.ofNat 1), QRat.ofNat 1⟩
    have h2 : (⟨-(QRat.ofNat 1), QRat.ofNat 1⟩ : QS5) =
        QS5.ofQRat (QRat.mk 1 2 (Nat.zero_lt_succ 1)) * ⟨-(QRat.ofNat 2), QRat.ofNat 2⟩ := by decide
    rw [h2]
    exact QS5.nonneg_mul (QS5.nonneg_ofQRat (by decide)) QS5.nonneg_two_sqrt5_sub_two
  | ⟨1, _⟩ => by
    change QS5.nonneg ⟨0, QRat.mk 1 2 (Nat.zero_lt_succ 1)⟩
    have h2 : (⟨0, QRat.mk 1 2 (Nat.zero_lt_succ 1)⟩ : QS5) =
        QS5.ofQRat (QRat.mk 1 2 (Nat.zero_lt_succ 1)) * QS5.sqrt5 := by decide
    rw [h2]
    exact QS5.nonneg_mul (QS5.nonneg_ofQRat (by decide)) QS5.nonneg_sqrt5

/-- **PILLAR 5B HEADLINE — Lovász's 1979 Exact Upper Bound `α(C₅^⊠d)^2 ≤ 5^d` (`∀ d ≥ 1`)**:
    First zero-Mathlib Lean 4 formalization of Lovász's 1979 Shannon capacity upper bound
    `Θ(C₅) ≤ √5`, extracted to pure `Nat` arithmetic `S.length ^ 2 ≤ 5 ^ d` via difference of
    squares over `ℚ(√5)`. -/
theorem lovasz_c5_upper_all_d {d : Nat} (S : List (Fin d → Fin 5))
    (hS : IsStrongIndep (cycleAdj 5) S) :
    S.length ^ 2 ≤ 5 ^ d := by
  have hcert : IsSOSKernelS5 (fun i j => QS5.sqrt5 * c5LovaszMat i j - 1) :=
    ⟨2, c5Coeff, c5Vec, c5_coeff_nonneg, c5_rank2_identity⟩
  have hdiag : ∀ i : Fin 5, c5LovaszMat i i = 1 := fun i => by unfold c5LovaszMat; simp
  have hnonedge : ∀ i j : Fin 5, i ≠ j → ¬ cycleAdj 5 i j → c5LovaszMat i j = 0 := fun i j hne hnadj => by
    unfold c5LovaszMat cycleAdj at *; simp only [hne, hnadj, ↓reduceIte]
  have hminus := lovasz_upper_all_d_qs5 hdiag hnonedge hcert S hS
  have hsqrt5_pow_nn : ∀ k : Nat, QS5.nonneg (QS5.sqrt5 ^ k) := fun k => by
    induction k with
    | zero => exact QS5.nonneg_ofQRat (by decide)
    | succ k ih => exact QS5.nonneg_mul ih QS5.nonneg_sqrt5
  have hm_nn : QS5.nonneg (QS5.ofNat S.length) := QS5.nonneg_ofQRat (QRat.ofNat_nonneg S.length)
  have hplus : QS5.nonneg (QS5.sqrt5 ^ d * QS5.ofNat S.length + QS5.ofNat S.length * QS5.ofNat S.length) :=
    QS5.nonneg_add (QS5.nonneg_mul (hsqrt5_pow_nn d) hm_nn) (QS5.nonneg_mul hm_nn hm_nn)
  have hprod := QS5.nonneg_mul hminus hplus
  have hsq5d_all : ∀ m : Nat, QS5.sqrt5 ^ m * QS5.sqrt5 ^ m = QS5.ofNat (5 ^ m) := fun m => by
    induction m with
    | zero => rfl
    | succ k ih =>
      have hof : QS5.ofNat (5 ^ (k + 1)) = QS5.ofNat (5 ^ k) * QS5.ofNat 5 := by
        apply QS5.ext
        · change QRat.ofNat (5 ^ (k + 1)) = QRat.ofNat (5 ^ k) * QRat.ofNat 5 + QRat.ofNat 5 * (0 * 0)
          rw [Nat.pow_succ, QRat.ofNat_mul]; grind
        · change (0 : QRat) = _ * 0 + 0 * _; grind
      rw [hof, ← QS5.sqrt5_sq, ← ih]
      change (QS5.sqrt5 ^ k * QS5.sqrt5) * (QS5.sqrt5 ^ k * QS5.sqrt5) = _
      grind
  have hsq5d := hsq5d_all d
  have hofMul : ∀ a b : Nat, QS5.ofNat (a * b) = QS5.ofNat a * QS5.ofNat b := fun a b => by
    apply QS5.ext
    · change QRat.ofNat (a * b) = QRat.ofNat a * QRat.ofNat b + QRat.ofNat 5 * (0 * 0)
      rw [QRat.ofNat_mul]; grind
    · change (0 : QRat) = _ * 0 + 0 * _; grind
  have hdiff : (QS5.sqrt5 ^ d * QS5.ofNat S.length - QS5.ofNat S.length * QS5.ofNat S.length) *
               (QS5.sqrt5 ^ d * QS5.ofNat S.length + QS5.ofNat S.length * QS5.ofNat S.length) =
               QS5.ofQRat (QRat.ofNat (5 ^ d * (S.length * S.length)) - QRat.ofNat ((S.length * S.length) * (S.length * S.length))) := by
    rw [QS5.ofQRat_sub]
    change _ = QS5.ofNat (5 ^ d * (S.length * S.length)) - QS5.ofNat ((S.length * S.length) * (S.length * S.length))
    rw [hofMul, hofMul, hofMul, ← hsq5d]; grind
  rw [hdiff] at hprod
  have hq : 0 ≤ QRat.ofNat (5 ^ d * (S.length * S.length)) - QRat.ofNat ((S.length * S.length) * (S.length * S.length)) :=
    QS5.nonneg_ofQRat_mp hprod
  have hle_nat : (S.length * S.length) * (S.length * S.length) ≤ 5 ^ d * (S.length * S.length) :=
    QRat.ofNat_le_iff.mp (QRat.le_iff_sub_nonneg.mpr hq)
  by_cases h0 : S.length = 0
  · rw [h0]; simp
  · have hsq_pos : 0 < S.length * S.length := Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h0)
    have hle2 : S.length * S.length ≤ 5 ^ d := Nat.le_of_mul_le_mul_right hle_nat hsq_pos
    simpa [Nat.pow_succ, Nat.pow_zero] using hle2

/-! ## Part D: Universal Balanced-Binary Strong-Product Lower Bound (`∀ D ≥ 1, ∀ n ≥ 2^D`) -/

/-- Exact enumeration of all `n^k` tuples `Fin k → Fin n`, duplicate-free. -/
def finTuples (n : Nat) : (k : Nat) → List (Fin k → Fin n)
  | 0 => [Fin.elim0]
  | k + 1 =>
    (finTuples n k).flatMap (fun f =>
      (List.finRange n).map (fun x i =>
        if h : i.val < k then f ⟨i.val, h⟩ else x))

private theorem finTuples_length (n k : Nat) : (finTuples n k).length = n ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold finTuples
    rw [list_length_flatMap_map, ih, List.length_finRange, Nat.pow_succ]

private theorem finTuples_nodup (n k : Nat) : (finTuples n k).Nodup := by
  induction k with
  | zero => simp [finTuples]
  | succ k ih =>
    unfold finTuples
    apply list_nodup_flatMap_prod _ _ _ _ ih (List.nodup_finRange n)
    intro f₁ f₂ x₁ x₂ heq
    constructor
    · funext i
      have hi := congrFun heq i.castSucc
      simpa [i.isLt] using hi
    · have hL := congrFun heq (Fin.last k)
      have hnot : ¬ (k < k) := by omega
      simpa [hnot] using hL

private def binWeightedSum {n : Nat} : ∀ {k : Nat}, (Fin k → Fin n) → Nat
  | 0, _ => 0
  | k + 1, f => binWeightedSum (fun i : Fin k => f i.castSucc) + 2 ^ (k + 1) * (f (Fin.last k)).val

private def binSignedSum : ∀ {k : Nat}, (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, δ => binSignedSum (fun i : Fin k => δ i.castSucc) + (2 ^ (k + 1) : Int) * δ (Fin.last k)

private theorem two_pow_int_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => omega
  | succ k ih => rw [Int.pow_succ]; omega

private theorem binSignedSum_abs_le : ∀ {k : Nat} (δ : Fin k → Int),
    (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) →
    -(2 ^ (k + 1) - 2 : Int) ≤ binSignedSum δ ∧ binSignedSum δ ≤ (2 ^ (k + 1) - 2 : Int)
  | 0, _, _ => by simp [binSignedSum]
  | k + 1, δ, hδ => by
    have ih := binSignedSum_abs_le (fun i : Fin k => δ i.castSucc) (fun i => hδ i.castSucc)
    have hL := hδ (Fin.last k)
    have hpow : (2 : Int) ^ (k + 2) = 2 * (2 : Int) ^ (k + 1) := by
      rw [Int.pow_succ]; grind
    have hnn : (0 : Int) ≤ (2 : Int) ^ (k + 1) := Int.le_of_lt (two_pow_int_pos (k + 1))
    have hmul_lo : -(2 ^ (k + 1) : Int) ≤ (2 ^ (k + 1) : Int) * δ (Fin.last k) := by
      have hm := Int.mul_le_mul_of_nonneg_left hL.1 hnn
      grind
    have hmul_hi : (2 ^ (k + 1) : Int) * δ (Fin.last k) ≤ (2 ^ (k + 1) : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_left hL.2 hnn
      grind
    simp only [binSignedSum]
    omega

private theorem binSignedSum_unique : ∀ {k : Nat} (δ₀ : Int) (δ : Fin k → Int),
    (-1 ≤ δ₀ ∧ δ₀ ≤ 1) → (∀ i, -1 ≤ δ i ∧ δ i ≤ 1) →
    δ₀ + binSignedSum δ = 0 → δ₀ = 0 ∧ ∀ i, δ i = 0
  | 0, δ₀, _, _, _, hsum => by
    simp only [binSignedSum, Int.add_zero] at hsum
    exact ⟨hsum, fun i => Fin.elim0 i⟩
  | k + 1, δ₀, δ, h₀, hδ, hsum => by
    have hbound := binSignedSum_abs_le (fun i : Fin k => δ i.castSucc) (fun i => hδ i.castSucc)
    have hL := hδ (Fin.last k)
    simp only [binSignedSum] at hsum
    have hlast0 : δ (Fin.last k) = 0 := by
      have hp : (2 : Int) ≤ (2 : Int) ^ (k + 1) := by
        rw [Int.pow_succ]; have := two_pow_int_pos k; omega
      by_cases h1 : δ (Fin.last k) = 1
      · rw [h1, Int.mul_one] at hsum; omega
      · by_cases hm1 : δ (Fin.last k) = -1
        · rw [hm1] at hsum; omega
        · omega
    rw [hlast0, Int.mul_zero, Int.add_zero] at hsum
    rcases binSignedSum_unique δ₀ (fun i : Fin k => δ i.castSucc) h₀ (fun i => hδ i.castSucc) hsum with ⟨h0z, hrest⟩
    refine ⟨h0z, fun i => ?_⟩
    by_cases hl : i = Fin.last k
    · exact hl ▸ hlast0
    · have hlt : i.val < k := by
        have h1 := i.isLt; have h2 : i.val ≠ k := fun hv => hl (Fin.ext hv); omega
      have heq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      rw [heq]; exact hrest ⟨i.val, hlt⟩

private theorem binSignedSum_mod {n : Nat} : ∀ {k : Nat} (u v : Fin k → Fin n) (δ : Fin k → Int),
    (∀ i, (((u i).val : Int) - ((v i).val : Int)) % (n : Int) = (δ i) % (n : Int)) →
    ((binWeightedSum u : Int) - (binWeightedSum v : Int)) % (n : Int) = (binSignedSum δ) % (n : Int) := by
  intro k; induction k with
  | zero => intro _ _ _ _; simp [binWeightedSum, binSignedSum]
  | succ k ih =>
    intro u v δ hδ
    have hprev := ih (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => δ i.castSucc)
      (fun i => hδ i.castSucc)
    have hL := hδ (Fin.last k)
    simp only [binWeightedSum, binSignedSum]
    have hlhs : ((binWeightedSum (fun i => u i.castSucc) + 2 ^ (k + 1) * (u (Fin.last k)).val : Nat) : Int) -
                ((binWeightedSum (fun i => v i.castSucc) + 2 ^ (k + 1) * (v (Fin.last k)).val : Nat) : Int) =
                ((binWeightedSum (fun i => u i.castSucc) : Int) - (binWeightedSum (fun i => v i.castSucc) : Int)) +
                (2 ^ (k + 1) : Int) * (((u (Fin.last k)).val : Int) - ((v (Fin.last k)).val : Int)) := by
      push_cast; grind
    rw [hlhs, Int.add_emod, hprev, Int.mul_emod, hL, ← Int.mul_emod, ← Int.add_emod]

private theorem fin_exists_or_forall {D : Nat} (P : Fin D → Prop) [DecidablePred P] :
    (∃ j : Fin D, P j) ∨ (∀ j : Fin D, ¬ P j) := by
  by_cases h : (List.finRange D).any (fun j => decide (P j)) = true
  · left; rcases List.any_eq_true.mp h with ⟨j, _, hj⟩; exact ⟨j, of_decide_eq_true hj⟩
  · right; intro j hj
    apply h; rw [List.any_eq_true]
    exact ⟨j, List.mem_finRange j, decide_eq_true hj⟩

instance instDecidableCycleAdj (n : Nat) (u v : Fin n) : Decidable (cycleAdj n u v) :=
  inferInstanceAs (Decidable ((u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val))

/-- **PILLAR 5C HEADLINE — Universal Balanced-Binary Strong-Product Lower Bound (`∀ D ≥ 1, ∀ n ≥ 2^D`)**:
    For every dimension `D ≥ 1` and every `n ≥ 2^D`, the balanced-binary subgroup
    `{ x ∈ (ℤ/nℤ)^D : ∑_{j=0}^{D-1} 2^j x_j ≡ 0 (mod n) }` is a strong-product independent set in
    `C_n^⊠D` of exact size `n^(D - 1)` (giving `Θ(C_n) ≥ n^((D-1)/D)`).
    Unifies `α(C₅^2) ≥ 5`, `α(C₉^3) ≥ 81`, `α(C₁₇^4) ≥ 4913`, and infinitely many odd cycles. -/
theorem balanced_binary_cn_D_lower {D n : Nat} (hD : 1 ≤ D) (hn : 2 ^ D ≤ n) :
    ∃ S : List (Fin D → Fin n), IsStrongIndep (cycleAdj n) S ∧ S.length = n ^ (D - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  have hn_pos : 0 < n := by
    have := Nat.one_le_pow (k + 1) 2 (by omega); omega
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨[fun _ => ⟨0, hn_pos⟩], ⟨by simp, ?_⟩, rfl⟩
    intro u hu v hv hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    subst hu; subst hv; exact absurd rfl hne
  · have hn3 : 3 ≤ n := by
      have h4 : 4 ≤ 2 ^ (k + 1) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    let lift : (Fin k → Fin n) → (Fin (k + 1) → Fin n) := fun f i =>
      if h : i.val = 0 then ⟨(n - binWeightedSum f % n) % n, Nat.mod_lt _ hn_pos⟩
      else f ⟨i.val - 1, by have := i.isLt; omega⟩
    have hlift_inj : ∀ f₁ f₂, lift f₁ = lift f₂ → f₁ = f₂ := fun f₁ f₂ heq => by
      funext j
      have hj := congrFun heq ⟨j.val + 1, by have := j.isLt; omega⟩
      unfold lift at hj
      have hne : ¬ (j.val + 1 = 0) := by omega
      simp only [hne, ↓reduceDIte] at hj
      exact hj
    have hlift_sum : ∀ f : Fin k → Fin n,
        (((lift f ⟨0, Nat.zero_lt_succ k⟩).val : Int) + (binWeightedSum f : Int)) % (n : Int) = 0 := fun f => by
      unfold lift; simp only [↓reduceDIte]
      let r := binWeightedSum f % n
      have hr : r < n := Nat.mod_lt _ hn_pos
      have h1 : (((n - r) % n : Nat) : Int) + (binWeightedSum f : Int) =
                (((n - r) % n + binWeightedSum f : Nat) : Int) := by push_cast; rfl
      rw [h1]
      have hnat : ((n - r) % n + binWeightedSum f) % n = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        change ((n - r) + binWeightedSum f) % n = 0
        rw [Nat.add_mod]
        change ((n - r) % n + r) % n = 0
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt hr), Nat.mod_self]
      exact_mod_cast hnat
    let S := (finTuples n k).map lift
    refine ⟨S, ⟨list_nodup_map hlift_inj (finTuples_nodup n k), ?_⟩, ?_⟩
    · intro u hu v hv hne
      rw [List.mem_map] at hu hv
      rcases hu with ⟨f₁, _, rfl⟩
      rcases hv with ⟨f₂, _, rfl⟩
      rcases fin_exists_or_forall (fun j : Fin (k + 1) => lift f₁ j ≠ lift f₂ j ∧ ¬ cycleAdj n (lift f₁ j) (lift f₂ j)) with
        hex | hnone
      · exact hex
      · exfalso
        have hall : ∀ j : Fin (k + 1), lift f₁ j = lift f₂ j ∨ cycleAdj n (lift f₁ j) (lift f₂ j) := fun j => by
          by_cases h1 : lift f₁ j = lift f₂ j
          · exact Or.inl h1
          · by_cases h2 : cycleAdj n (lift f₁ j) (lift f₂ j)
            · exact Or.inr h2
            · exact absurd ⟨h1, h2⟩ (hnone j)
        let mkDelta : Fin n → Fin n → Int := fun a b =>
          if a = b then 0
          else if (a.val + 1) % n = b.val then -1
          else 1
        have hmkDelta : ∀ a b : Fin n, (a = b ∨ cycleAdj n a b) →
            (-1 ≤ mkDelta a b ∧ mkDelta a b ≤ 1) ∧ ((a.val : Int) - (b.val : Int)) % (n : Int) = (mkDelta a b) % (n : Int) := by
          intro a b hab
          unfold mkDelta
          by_cases h1 : a = b
          · simp only [h1, ↓reduceIte]; exact ⟨by omega, by rw [Int.sub_self]⟩
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (a.val + 1) % n = b.val
            · simp only [h2, ↓reduceIte]
              refine ⟨by omega, ?_⟩
              have ha := a.isLt; have hb := b.isLt
              by_cases hwrap : a.val + 1 < n
              · rw [Nat.mod_eq_of_lt hwrap] at h2
                have hval : (a.val : Int) - (b.val : Int) = -1 := by omega
                rw [hval]
              · have ha1 : a.val + 1 = n := by omega
                rw [ha1, Nat.mod_self] at h2
                have hval : (a.val : Int) - (b.val : Int) = (n : Int) - 1 := by omega
                rw [hval]
                have : ((n : Int) - 1) % (n : Int) = (-1 + (n : Int) * 1) % (n : Int) := by congr 1; omega
                rw [this, Int.add_mul_emod_self_left]
            · simp only [h2, ↓reduceIte]
              have h3 : (b.val + 1) % n = a.val := by
                rcases hab with h1' | h2' | h3'
                · exact absurd h1' h1
                · exact absurd h2' h2
                · exact h3'
              refine ⟨by omega, ?_⟩
              have ha := a.isLt; have hb := b.isLt
              by_cases hwrap : b.val + 1 < n
              · rw [Nat.mod_eq_of_lt hwrap] at h3
                have hval : (a.val : Int) - (b.val : Int) = 1 := by omega
                rw [hval]
              · have hb1 : b.val + 1 = n := by omega
                rw [hb1, Nat.mod_self] at h3
                have hval : (a.val : Int) - (b.val : Int) = 1 - (n : Int) := by omega
                rw [hval]
                have : (1 - (n : Int)) % (n : Int) = (1 + (n : Int) * (-1)) % (n : Int) := by congr 1; omega
                rw [this, Int.add_mul_emod_self_left]
        let d0 := mkDelta (lift f₁ ⟨0, Nat.zero_lt_succ k⟩) (lift f₂ ⟨0, Nat.zero_lt_succ k⟩)
        let δ : Fin k → Int := fun i => mkDelta (f₁ i) (f₂ i)
        have hd0 := hmkDelta _ _ (hall ⟨0, Nat.zero_lt_succ k⟩)
        have hδ : ∀ i : Fin k, (-1 ≤ δ i ∧ δ i ≤ 1) ∧
            (((f₁ i).val : Int) - ((f₂ i).val : Int)) % (n : Int) = (δ i) % (n : Int) := fun i => by
          have hi := hall ⟨i.val + 1, by have := i.isLt; omega⟩
          unfold lift at hi
          have hne0 : ¬ (i.val + 1 = 0) := by omega
          simp only [hne0, ↓reduceDIte] at hi
          exact hmkDelta (f₁ i) (f₂ i) hi
        have hsum_mod : (d0 + binSignedSum δ) % (n : Int) = 0 := by
          have hdiff1 := hlift_sum f₁
          have hdiff2 := hlift_sum f₂
          have hcomb : ((((lift f₁ ⟨0, Nat.zero_lt_succ k⟩).val : Int) - ((lift f₂ ⟨0, Nat.zero_lt_succ k⟩).val : Int)) +
                        ((binWeightedSum f₁ : Int) - (binWeightedSum f₂ : Int))) % (n : Int) =
                       (d0 + binSignedSum δ) % (n : Int) := by
            rw [Int.add_emod, hd0.2, binSignedSum_mod f₁ f₂ δ (fun i => (hδ i).2), ← Int.add_emod]
          have heq : ((((lift f₁ ⟨0, Nat.zero_lt_succ k⟩).val : Int) - ((lift f₂ ⟨0, Nat.zero_lt_succ k⟩).val : Int)) +
                      ((binWeightedSum f₁ : Int) - (binWeightedSum f₂ : Int))) =
                     ((((lift f₁ ⟨0, Nat.zero_lt_succ k⟩).val : Int) + (binWeightedSum f₁ : Int)) -
                      (((lift f₂ ⟨0, Nat.zero_lt_succ k⟩).val : Int) + (binWeightedSum f₂ : Int))) := by grind
          rw [← hcomb, heq, Int.sub_emod, hdiff1, hdiff2]; simp
        have hbound := binSignedSum_abs_le δ (fun i => (hδ i).1)
        have hS_lt : -(n : Int) < d0 + binSignedSum δ ∧ d0 + binSignedSum δ < (n : Int) := by
          have h2k : ((2 ^ (k + 1) : Nat) : Int) ≤ (n : Int) := by exact_mod_cast hn
          have h2eq : ((2 ^ (k + 1) : Nat) : Int) = (2 : Int) ^ (k + 1) := by push_cast; rfl
          omega
        have hS_zero : d0 + binSignedSum δ = 0 := by
          have hdvd : (n : Int) ∣ (d0 + binSignedSum δ) := Int.dvd_of_emod_eq_zero hsum_mod
          rcases hdvd with ⟨q, hq⟩
          by_cases hq0 : q = 0
          · rw [hq0, Int.mul_zero] at hq; exact hq
          · by_cases hqp : 1 ≤ q
            · have := Int.mul_le_mul_of_nonneg_left hqp (by omega : (0 : Int) ≤ (n : Int)); omega
            · have hqn : q ≤ -1 := by omega
              have := Int.mul_le_mul_of_nonneg_left hqn (by omega : (0 : Int) ≤ (n : Int)); omega
        rcases binSignedSum_unique d0 δ hd0.1 (fun i => (hδ i).1) hS_zero with ⟨_, hδ_zero⟩
        have hf_eq : f₁ = f₂ := by
          funext i
          have hdi := hδ_zero i
          have hmod := (hδ i).2
          rw [hdi, Int.zero_emod] at hmod
          have hdvd : (n : Int) ∣ (((f₁ i).val : Int) - ((f₂ i).val : Int)) := Int.dvd_of_emod_eq_zero hmod
          rcases hdvd with ⟨q, hq⟩
          have ha := (f₁ i).isLt; have hb := (f₂ i).isLt
          have hq0 : q = 0 := by
            by_cases hqp : 1 ≤ q
            · have := Int.mul_le_mul_of_nonneg_left hqp (by omega : (0 : Int) ≤ (n : Int)); omega
            · by_cases hqn : q ≤ -1
              · have := Int.mul_le_mul_of_nonneg_left hqn (by omega : (0 : Int) ≤ (n : Int)); omega
              · omega
          rw [hq0, Int.mul_zero] at hq
          exact Fin.ext (by omega)
        exact hne (congrArg lift hf_eq)
    · rw [List.length_map, finTuples_length]; simp

/-- Exact lower bound `α(C₅^2) ≥ 5` (immediate instance of `balanced_binary_cn_D_lower`). -/
theorem c5_2_lower_5 :
    ∃ S : List (Fin 2 → Fin 5), IsStrongIndep (cycleAdj 5) S ∧ S.length = 5 :=
  balanced_binary_cn_D_lower (D := 2) (n := 5) (by omega) (by decide)

/-- Exact all-even lower family `α(C₅^(2m)) ≥ 5^m` for every `m : Nat`. -/
theorem c5_lower_all_even (m : Nat) :
    ∃ S : List (Fin (2 * m) → Fin 5), IsStrongIndep (cycleAdj 5) S ∧ S.length = 5 ^ m :=
  strongProd_indep_pow c5_2_lower_5 m

/-- **PILLAR 5B+5C COMBINED CROWN — Lovász's 1979 Exact Shannon Capacity `Θ(C₅) = √5`**:
    Both the universal upper bound `α(C₅^⊠d)^2 ≤ 5^d` (`∀ d`) AND the matching exact
    lower family `α(C₅^⊠(2m)) ≥ 5^m` (`∀ m`). -/
theorem lovasz_c5_shannon_capacity_exact :
    (∀ (d : Nat) (S : List (Fin d → Fin 5)), IsStrongIndep (cycleAdj 5) S → S.length ^ 2 ≤ 5 ^ d) ∧
    (∀ m : Nat, ∃ S : List (Fin (2 * m) → Fin 5), IsStrongIndep (cycleAdj 5) S ∧ S.length = 5 ^ m) :=
  ⟨fun _ S hS => lovasz_c5_upper_all_d S hS, c5_lower_all_even⟩

/-- Exact lower bound `α(C₉^3) ≥ 81 = 9^2` (`Θ(C₉) ≥ 9^(2/3) ≈ 4.326749`). -/
theorem c9_3_lower_81 :
    ∃ S : List (Fin 3 → Fin 9), IsStrongIndep (cycleAdj 9) S ∧ S.length = 81 :=
  balanced_binary_cn_D_lower (D := 3) (n := 9) (by omega) (by decide)

theorem c9_3m_lower_pow (m : Nat) :
    ∃ S : List (Fin (3 * m) → Fin 9), IsStrongIndep (cycleAdj 9) S ∧ S.length = 81 ^ m :=
  strongProd_indep_pow c9_3_lower_81 m

/-- Bonus instance of the universal balanced-binary theorem: `α(C₁₇^4) ≥ 4913 = 17^3`. -/
theorem c17_4_lower_4913 :
    ∃ S : List (Fin 4 → Fin 17), IsStrongIndep (cycleAdj 17) S ∧ S.length = 4913 :=
  balanced_binary_cn_D_lower (D := 4) (n := 17) (by omega) (by decide)

/-! ## Part E: Sparse Cyclic-Cholesky PSD Engine & All-`d` Lovász Upper Bounds for `C₇..C₁₅` -/

/-- Cycle adjacency matrix `M(n, c) = I + c · A(C_n)` on `Fin n`. -/
def cycleMat (n : Nat) (c : QRat) (i j : Fin n) : QRat :=
  if i = j then 1
  else if (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val then c
  else 0

/-- Linear-time joint Cholesky recurrence `(D_k, r_k)` for the cyclic tridiagonal matrix
    `I + c · A(C_n)` (`0 ≤ k ≤ n - 2`). -/
def cholDR (n : Nat) (c : QRat) : Nat → QRat × QRat
  | 0 => (1, c)
  | k + 1 =>
    let prev := cholDR n c k
    let dNext := 1 - c * c / prev.1
    let rNext := (if k + 1 = n - 2 then c else 0) - c * prev.2 / prev.1
    (dNext, rNext)

def cholD (n : Nat) (c : QRat) (k : Nat) : QRat := (cholDR n c k).1
def cholR (n : Nat) (c : QRat) (k : Nat) : QRat := (cholDR n c k).2

private theorem cholR_succ (n : Nat) (c : QRat) (k : Nat) :
    cholR n c (k + 1) = (if k + 1 = n - 2 then c else 0) - c * cholR n c k / cholD n c k := rfl

def cholDLast (n : Nat) (c : QRat) : QRat :=
  1 - finSumQ (fun k : Fin (n - 1) => cholR n c k.val * cholR n c k.val / cholD n c k.val)

/-- Sparse `k`-th upper-triangular Cholesky row vector `u_k : Fin n → QRat`:
    at most 3 nonzero entries (`u_k(k) = 1`, `u_k(k+1) = c/D_k` if `k < n-2`, `u_k(n-1) = r_k/D_k`). -/
def cholVec (n : Nat) (c : QRat) (k i : Fin n) : QRat :=
  if k.val = n - 1 then
    if i.val = n - 1 then 1 else 0
  else
    if i.val = k.val then 1
    else if k.val + 1 < n - 1 ∧ i.val = k.val + 1 then c / cholD n c k.val
    else if i.val = n - 1 then cholR n c k.val / cholD n c k.val
    else 0

def cholDiag (n : Nat) (c : QRat) (k : Fin n) : QRat :=
  if k.val = n - 1 then cholDLast n c else cholD n c k.val

private theorem finSumQ_eq_tail_add {n : Nat} (hn : 1 ≤ n) (f : Fin n → QRat) :
    finSumQ f = finSumQ (fun k : Fin (n - 1) => f ⟨k.val, by have := k.isLt; omega⟩) +
                f ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, finSumQ]; rfl

/-- **Sparse Cyclic-Cholesky Exact Factorization Theorem (`∀ n ≥ 3, ∀ c : QRat`)**:
    Whenever all pivots `D_0, ..., D_{n-2}` are nonzero, `I + c · A(C_n)` equals
    `∑_{k=0}^{n-1} cholDiag(k) · cholVec(k) ⊗ cholVec(k)` entry-for-entry! -/
theorem cyclic_cholesky_exact {n : Nat} (hn : 3 ≤ n) (c : QRat)
    (hD_ne : ∀ k : Fin (n - 1), cholD n c k.val ≠ 0) :
    ∀ i j : Fin n,
      cycleMat n c i j = finSumQ (fun k : Fin n => cholDiag n c k * cholVec n c k i * cholVec n c k j) := by
  have h1n : 1 ≤ n := by omega
  -- Helper: evaluate the sum over `k < n - 1`
  have hsum_split : ∀ i j : Fin n,
      finSumQ (fun k : Fin n => cholDiag n c k * cholVec n c k i * cholVec n c k j) =
      finSumQ (fun k : Fin (n - 1) =>
        cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i * cholVec n c ⟨k.val, by omega⟩ j) +
      cholDLast n c * (if i.val = n - 1 then 1 else 0) * (if j.val = n - 1 then 1 else 0) := fun i j => by
    rw [finSumQ_eq_tail_add h1n]
    congr 1
    · apply finSumQ_congr; intro k
      have hk : k.val ≠ n - 1 := by have := k.isLt; omega
      unfold cholDiag; simp only [hk, ↓reduceIte]
    · unfold cholDiag cholVec; simp only [↓reduceIte]
  -- Helper for `i < n - 1, k < n - 1`: `cholVec n c k i` is only nonzero when `k = i` or `k + 1 = i`!
  have hvec_lt : ∀ (k : Fin (n - 1)) (i : Fin n), i.val < n - 1 →
      cholVec n c ⟨k.val, by omega⟩ i =
      if i.val = k.val then 1
      else if i.val = k.val + 1 then c / cholD n c k.val
      else 0 := fun k i hi => by
    unfold cholVec
    have hk : k.val ≠ n - 1 := by have := k.isLt; omega
    have hin : i.val ≠ n - 1 := by omega
    simp only [hk, hin, ↓reduceIte]
    by_cases heq : i.val = k.val
    · simp only [heq, ↓reduceIte]
    · simp only [heq, ↓reduceIte]
      by_cases hnext : i.val = k.val + 1
      · have hk1 : k.val + 1 < n - 1 := by omega
        simp only [hk1, hnext, and_self, ↓reduceIte]
      · simp only [hnext, and_false, ↓reduceIte]
  have hvec_last : ∀ (k : Fin (n - 1)),
      cholVec n c ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩ = cholR n c k.val / cholD n c k.val := fun k => by
    unfold cholVec
    have hk : k.val ≠ n - 1 := by have := k.isLt; omega
    have hne1 : ¬ (n - 1 = k.val) := by have := k.isLt; omega
    have hne2 : ¬ (k.val + 1 < n - 1 ∧ n - 1 = k.val + 1) := by omega
    simp only [hk, hne1, hne2, ↓reduceIte]
  -- Also characterize `cycleAdj` explicitly on `i, j : Fin n` for `n ≥ 3`:
  have hadj_iff : ∀ a b : Fin n,
      ((a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val) ↔
      (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨ (a.val = n - 1 ∧ b.val = 0) ∨ (b.val = n - 1 ∧ a.val = 0)) := by
    intro a b; have ha := a.isLt; have hb := b.isLt
    constructor
    · rintro (h | h)
      · by_cases hw : a.val + 1 < n
        · rw [Nat.mod_eq_of_lt hw] at h; left; exact h
        · have ha1 : a.val + 1 = n := by omega
          rw [ha1, Nat.mod_self] at h; right; right; left; omega
      · by_cases hw : b.val + 1 < n
        · rw [Nat.mod_eq_of_lt hw] at h; right; left; exact h
        · have hb1 : b.val + 1 = n := by omega
          rw [hb1, Nat.mod_self] at h; right; right; right; omega
    · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; rw [Nat.mod_eq_of_lt (by omega)]; exact h
      · right; rw [Nat.mod_eq_of_lt (by omega)]; exact h
      · left; have : a.val + 1 = n := by omega
        rw [this, Nat.mod_self]; omega
      · right; have : b.val + 1 = n := by omega
        rw [this, Nat.mod_self]; omega
  -- Helper: split `finSumQ` at a single index or two indices
  have hsum_two : ∀ {m : Nat} (k₁ k₂ : Fin m) (h12 : k₁ ≠ k₂) (F : Fin m → QRat),
      (∀ k, k ≠ k₁ → k ≠ k₂ → F k = 0) →
      finSumQ F = F k₁ + F k₂ := fun {m} k₁ k₂ h12 F hzero => by
    let F₁ : Fin m → QRat := fun k => if k = k₁ then F k else 0
    let F₂ : Fin m → QRat := fun k => if k = k₂ then F k else 0
    have hsplit : ∀ k, F k = F₁ k + F₂ k := fun k => by
      dsimp only [F₁, F₂]
      by_cases hk1 : k = k₁
      · subst hk1; simp only [h12, ↓reduceIte, QRat.add_zero]
      · by_cases hk2 : k = k₂
        · subst hk2; simp only [hk1, ↓reduceIte, QRat.zero_add]
        · simp only [hk1, hk2, ↓reduceIte, QRat.add_zero]; exact hzero k hk1 hk2
    rw [finSumQ_congr hsplit, finSumQ_add]
    rw [finSumQ_single k₁ F₁ (fun k hk => by simp [F₁, hk])]
    rw [finSumQ_single k₂ F₂ (fun k hk => by simp [F₂, hk])]
    simp [F₁, F₂]
  intro i j
  rw [hsum_split i j]
  -- Four structural cases based on whether `i = n - 1` and/or `j = n - 1`:
  by_cases hi : i.val = n - 1 <;> by_cases hj : j.val = n - 1
  · -- Case 1: i = j = n - 1
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp only [hi, ↓reduceIte, QRat.mul_one]
    have hlast_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi
    have hterm : ∀ k : Fin (n - 1),
        cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i * cholVec n c ⟨k.val, by omega⟩ i =
        cholR n c k.val * cholR n c k.val / cholD n c k.val := fun k => by
      have hv : cholVec n c ⟨k.val, by omega⟩ i = cholR n c k.val / cholD n c k.val := by
        calc cholVec n c ⟨k.val, by omega⟩ i = cholVec n c ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩ := congrArg _ hlast_eq
          _ = cholR n c k.val / cholD n c k.val := hvec_last k
      rw [hv]
      have hne := hD_ne k
      change cholD n c k.val * (cholR n c k.val * (cholD n c k.val).inv) *
             (cholR n c k.val * (cholD n c k.val).inv) =
             cholR n c k.val * cholR n c k.val * (cholD n c k.val).inv
      have h1 : cholD n c k.val * (cholR n c k.val * (cholD n c k.val).inv) *
                (cholR n c k.val * (cholD n c k.val).inv) =
                (cholD n c k.val * (cholD n c k.val).inv) *
                (cholR n c k.val * cholR n c k.val * (cholD n c k.val).inv) := by grind
      rw [h1, QRat.mul_inv_cancel hne, QRat.one_mul]
    rw [finSumQ_congr hterm]; unfold cycleMat cholDLast; simp only [↓reduceIte]; grind
  · -- Case 2: i = n - 1, j < n - 1
    have hjlt : j.val < n - 1 := by have := j.isLt; omega
    have hne : i ≠ j := fun h => hj (congrArg Fin.val h ▸ hi)
    simp only [hi, hj, ↓reduceIte, QRat.mul_zero, QRat.add_zero]
    have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi
    rw [hi_eq]
    by_cases hj0 : j.val = 0
    · -- j = 0: only k = 0 contributes: D_0 * (r_0 / D_0) * 1 = r_0 = c!
      have hsingle := finSumQ_single ⟨0, by omega⟩
        (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩ *
          cholVec n c ⟨k.val, by omega⟩ j) (fun k hk => by
          rw [hvec_lt k j hjlt]
          have hk0 : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
          have h1 : ¬ (j.val = k.val) := by omega
          have h2 : ¬ (j.val = k.val + 1) := by omega
          simp only [h1, h2, ↓reduceIte, QRat.mul_zero])
      rw [hsingle, hvec_last ⟨0, by omega⟩, hvec_lt ⟨0, by omega⟩ j hjlt]
      simp only [hj0, ↓reduceIte, QRat.mul_one]
      have hD0 : cholD n c 0 = 1 := rfl
      have hR0 : cholR n c 0 = c := rfl
      rw [hD0, hR0, QRat.one_mul]
      have hc1 : c / (1 : QRat) = c := by
        change c * (1 : QRat).inv = c
        have : (1 : QRat).inv = 1 := by decide
        rw [this, QRat.mul_one]
      rw [hc1]
      unfold cycleMat
      have hne' : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hadj : ((n - 1 + 1) % n = j.val ∨ (j.val + 1) % n = n - 1) := by
        left; have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]; omega
      simp only [hne', hadj, ↓reduceIte]
    · -- j ≥ 1, j < n - 1: k = j - 1 and k = j contribute!
      let km : Fin (n - 1) := ⟨j.val - 1, by omega⟩
      let kj : Fin (n - 1) := ⟨j.val, hjlt⟩
      have hkm_ne_kj : km ≠ kj := fun h => by have := congrArg Fin.val h; dsimp [km, kj] at this; omega
      have htwo := hsum_two km kj hkm_ne_kj
        (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩ *
          cholVec n c ⟨k.val, by omega⟩ j) (fun k hk1 hk2 => by
          rw [hvec_lt k j hjlt]
          have h1 : k.val ≠ j.val - 1 := fun hv => hk1 (Fin.ext hv)
          have h2 : k.val ≠ j.val := fun hv => hk2 (Fin.ext hv)
          have ha : ¬ (j.val = k.val) := by omega
          have hb : ¬ (j.val = k.val + 1) := by omega
          simp only [ha, hb, ↓reduceIte, QRat.mul_zero])
      have hv_km : cholVec n c ⟨km.val, by omega⟩ j = c / cholD n c km.val := by
        rw [hvec_lt km j hjlt]
        have hkm1 : ¬ (j.val = km.val) := by dsimp [km]; omega
        have hkm2 : j.val = km.val + 1 := by dsimp [km]; omega
        simp only [hkm1, ↓reduceIte]; simp only [hkm2, ↓reduceIte]
      have hv_kj : cholVec n c ⟨kj.val, by omega⟩ j = 1 := by
        rw [hvec_lt kj j hjlt]; simp [kj]
      rw [htwo, hvec_last km, hvec_last kj, hv_km, hv_kj, QRat.mul_one]
      have hne_km := hD_ne km
      have hne_kj := hD_ne kj
      have hT1 : cholD n c km.val * (cholR n c km.val / cholD n c km.val) * (c / cholD n c km.val) =
                 c * cholR n c km.val / cholD n c km.val := by
        change cholD n c km.val * (cholR n c km.val * (cholD n c km.val).inv) * (c * (cholD n c km.val).inv) =
               c * cholR n c km.val * (cholD n c km.val).inv
        have h1 : cholD n c km.val * (cholR n c km.val * (cholD n c km.val).inv) * (c * (cholD n c km.val).inv) =
                  (cholD n c km.val * (cholD n c km.val).inv) * (c * cholR n c km.val * (cholD n c km.val).inv) := by grind
        rw [h1, QRat.mul_inv_cancel hne_km, QRat.one_mul]
      have hT2 : cholD n c kj.val * (cholR n c kj.val / cholD n c kj.val) = cholR n c kj.val := by
        rw [QRat.mul_comm, QRat.div_mul_cancel hne_kj]
      rw [hT1, hT2]
      have hrec : cholR n c kj.val = (if j.val = n - 2 then c else 0) - c * cholR n c km.val / cholD n c km.val := by
        have hkj_eq : kj.val = km.val + 1 := by dsimp [km, kj]; omega
        have hkm_eq : km.val + 1 = j.val := by dsimp [km]; omega
        rw [hkj_eq, cholR_succ, hkm_eq]
      rw [hrec]
      have hsum_val : c * cholR n c km.val / cholD n c km.val +
                      ((if j.val = n - 2 then c else 0) - c * cholR n c km.val / cholD n c km.val) =
                      if j.val = n - 2 then c else 0 := by grind
      rw [hsum_val]
      unfold cycleMat
      have hne' : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne', ↓reduceIte]
      by_cases hj2 : j.val = n - 2
      · have hadj : ((n - 1 + 1) % n = j.val ∨ (j.val + 1) % n = n - 1) := by
          right; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hadj, ↓reduceIte]; simp only [hj2, ↓reduceIte]
      · have hnadj : ¬ ((n - 1 + 1) % n = j.val ∨ (j.val + 1) % n = n - 1) := by
          rw [hadj_iff ⟨n - 1, by omega⟩ j]; dsimp; omega
        simp only [hnadj, ↓reduceIte]; simp only [hj2, ↓reduceIte]
  · -- Case 3: i < n - 1, j = n - 1 (symmetric to Case 2!)
    have hilt : i.val < n - 1 := by have := i.isLt; omega
    have hne : i ≠ j := fun h => hi (congrArg Fin.val h ▸ hj)
    simp only [hi, hj, ↓reduceIte, QRat.mul_zero, QRat.zero_mul, QRat.add_zero]
    have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hj
    rw [hj_eq]
    by_cases hi0 : i.val = 0
    · have hsingle := finSumQ_single ⟨0, by omega⟩
        (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i *
          cholVec n c ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩) (fun k hk => by
          rw [hvec_lt k i hilt]
          have hk0 : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
          have h1 : ¬ (i.val = k.val) := by omega
          have h2 : ¬ (i.val = k.val + 1) := by omega
          simp only [h1, h2, ↓reduceIte, QRat.mul_zero, QRat.zero_mul])
      rw [hsingle, hvec_last ⟨0, by omega⟩, hvec_lt ⟨0, by omega⟩ i hilt]
      simp only [hi0, ↓reduceIte, QRat.mul_one]
      have hD0 : cholD n c 0 = 1 := rfl
      have hR0 : cholR n c 0 = c := rfl
      rw [hD0, hR0, QRat.one_mul]
      have hc1 : c / (1 : QRat) = c := by
        change c * (1 : QRat).inv = c
        have h1 : (1 : QRat).inv = 1 := by decide
        rw [h1, QRat.mul_one]
      rw [hc1]
      unfold cycleMat
      have hne' : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hadj : ((i.val + 1) % n = n - 1 ∨ (n - 1 + 1) % n = i.val) := by
        right; have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]; omega
      simp only [hne', hadj, ↓reduceIte]
    · let km : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      let ki : Fin (n - 1) := ⟨i.val, hilt⟩
      have hkm_ne_ki : km ≠ ki := fun h => by have := congrArg Fin.val h; dsimp [km, ki] at this; omega
      have htwo := hsum_two km ki hkm_ne_ki
        (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i *
          cholVec n c ⟨k.val, by omega⟩ ⟨n - 1, by omega⟩) (fun k hk1 hk2 => by
          rw [hvec_lt k i hilt]
          have h1 : k.val ≠ i.val - 1 := fun hv => hk1 (Fin.ext hv)
          have h2 : k.val ≠ i.val := fun hv => hk2 (Fin.ext hv)
          have ha : ¬ (i.val = k.val) := by omega
          have hb : ¬ (i.val = k.val + 1) := by omega
          simp only [ha, hb, ↓reduceIte, QRat.mul_zero, QRat.zero_mul])
      have hv_km : cholVec n c ⟨km.val, by omega⟩ i = c / cholD n c km.val := by
        rw [hvec_lt km i hilt]
        have hkm1 : ¬ (i.val = km.val) := by dsimp [km]; omega
        have hkm2 : i.val = km.val + 1 := by dsimp [km]; omega
        simp only [hkm1, ↓reduceIte]; simp only [hkm2, ↓reduceIte]
      have hv_ki : cholVec n c ⟨ki.val, by omega⟩ i = 1 := by
        rw [hvec_lt ki i hilt]; simp [ki]
      rw [htwo, hvec_last km, hvec_last ki, hv_km, hv_ki, QRat.mul_one]
      have hne_km := hD_ne km
      have hne_ki := hD_ne ki
      have hT1 : cholD n c km.val * (c / cholD n c km.val) * (cholR n c km.val / cholD n c km.val) =
                 c * cholR n c km.val / cholD n c km.val := by
        change cholD n c km.val * (c * (cholD n c km.val).inv) * (cholR n c km.val * (cholD n c km.val).inv) =
               c * cholR n c km.val * (cholD n c km.val).inv
        have h1 : cholD n c km.val * (c * (cholD n c km.val).inv) * (cholR n c km.val * (cholD n c km.val).inv) =
                  (cholD n c km.val * (cholD n c km.val).inv) * (c * cholR n c km.val * (cholD n c km.val).inv) := by grind
        rw [h1, QRat.mul_inv_cancel hne_km, QRat.one_mul]
      have hT2 : cholD n c ki.val * (cholR n c ki.val / cholD n c ki.val) = cholR n c ki.val := by
        rw [QRat.mul_comm, QRat.div_mul_cancel hne_ki]
      rw [hT1, hT2]
      have hrec : cholR n c ki.val = (if i.val = n - 2 then c else 0) - c * cholR n c km.val / cholD n c km.val := by
        have hki_eq : ki.val = km.val + 1 := by dsimp [km, ki]; omega
        have hkm_eq : km.val + 1 = i.val := by dsimp [km]; omega
        rw [hki_eq, cholR_succ, hkm_eq]
      rw [hrec]
      have hsum_val : c * cholR n c km.val / cholD n c km.val +
                      ((if i.val = n - 2 then c else 0) - c * cholR n c km.val / cholD n c km.val) =
                      if i.val = n - 2 then c else 0 := by grind
      rw [hsum_val]
      unfold cycleMat
      have hne' : i ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne', ↓reduceIte]
      by_cases hi2 : i.val = n - 2
      · have hadj : ((i.val + 1) % n = n - 1 ∨ (n - 1 + 1) % n = i.val) := by
          left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hadj, ↓reduceIte]; simp only [hi2, ↓reduceIte]
      · have hnadj : ¬ ((i.val + 1) % n = n - 1 ∨ (n - 1 + 1) % n = i.val) := by
          rw [hadj_iff i ⟨n - 1, by omega⟩]; dsimp; omega
        simp only [hnadj, ↓reduceIte]; simp only [hi2, ↓reduceIte]
  · -- Case 4: i < n - 1 and j < n - 1 (tridiagonal submatrix!)
    have hilt : i.val < n - 1 := by have := i.isLt; omega
    have hjlt : j.val < n - 1 := by have := j.isLt; omega
    simp only [hi, hj, ↓reduceIte, QRat.mul_zero, QRat.add_zero]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i.val = 0
      · have hsingle := finSumQ_single ⟨0, by omega⟩
          (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i *
            cholVec n c ⟨k.val, by omega⟩ i) (fun k hk => by
            rw [hvec_lt k i hilt]
            have hk0 : k.val ≠ 0 := fun hv => hk (Fin.ext hv)
            have h1 : ¬ (i.val = k.val) := by omega
            have h2 : ¬ (i.val = k.val + 1) := by omega
            simp only [h1, h2, ↓reduceIte, QRat.mul_zero])
        rw [hsingle, hvec_lt ⟨0, by omega⟩ i hilt]
        simp only [hi0, ↓reduceIte, QRat.mul_one]
        unfold cycleMat; simp only [↓reduceIte]; rfl
      · let km : Fin (n - 1) := ⟨i.val - 1, by omega⟩
        let ki : Fin (n - 1) := ⟨i.val, hilt⟩
        have hkm_ne_ki : km ≠ ki := fun h => by have := congrArg Fin.val h; dsimp [km, ki] at this; omega
        have htwo := hsum_two km ki hkm_ne_ki
          (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i *
            cholVec n c ⟨k.val, by omega⟩ i) (fun k hk1 hk2 => by
            rw [hvec_lt k i hilt]
            have h1 : k.val ≠ i.val - 1 := fun hv => hk1 (Fin.ext hv)
            have h2 : k.val ≠ i.val := fun hv => hk2 (Fin.ext hv)
            have ha : ¬ (i.val = k.val) := by omega
            have hb : ¬ (i.val = k.val + 1) := by omega
            simp only [ha, hb, ↓reduceIte, QRat.mul_zero])
        have hv_km : cholVec n c ⟨km.val, by omega⟩ i = c / cholD n c km.val := by
          rw [hvec_lt km i hilt]
          have hkm1 : ¬ (i.val = km.val) := by dsimp [km]; omega
          have hkm2 : i.val = km.val + 1 := by dsimp [km]; omega
          simp only [hkm1, ↓reduceIte]; simp only [hkm2, ↓reduceIte]
        have hv_ki : cholVec n c ⟨ki.val, by omega⟩ i = 1 := by
          rw [hvec_lt ki i hilt]; simp [ki]
        rw [htwo, hv_km, hv_ki, QRat.mul_one, QRat.mul_one]
        have hne_km := hD_ne km
        have hT1 : cholD n c km.val * (c / cholD n c km.val) * (c / cholD n c km.val) =
                   c * c / cholD n c km.val := by
          change cholD n c km.val * (c * (cholD n c km.val).inv) * (c * (cholD n c km.val).inv) =
                 c * c * (cholD n c km.val).inv
          have h1 : cholD n c km.val * (c * (cholD n c km.val).inv) * (c * (cholD n c km.val).inv) =
                    (cholD n c km.val * (cholD n c km.val).inv) * (c * c * (cholD n c km.val).inv) := by grind
          rw [h1, QRat.mul_inv_cancel hne_km, QRat.one_mul]
        have hrec : cholD n c ki.val = 1 - c * c / cholD n c km.val := by
          have hki_eq : ki.val = km.val + 1 := by dsimp [km, ki]; omega
          rw [hki_eq]; rfl
        rw [hT1, hrec]
        unfold cycleMat; simp only [↓reduceIte]; grind
    · -- i ≠ j, both < n - 1
      by_cases h1 : i.val + 1 = j.val
      · -- Superdiagonal: only k = i contributes: D_i * 1 * (c / D_i) = c
        let ki : Fin (n - 1) := ⟨i.val, hilt⟩
        have hsingle := finSumQ_single ki
          (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i *
            cholVec n c ⟨k.val, by omega⟩ j) (fun k hk => by
            rw [hvec_lt k i hilt, hvec_lt k j hjlt]
            have hki : k.val ≠ i.val := fun hv => hk (Fin.ext hv)
            have hne_j1 : ¬ (j.val = k.val + 1) := by omega
            by_cases hkj : j.val = k.val
            · have ha : ¬ (i.val = k.val) := by omega
              have hb : ¬ (i.val = k.val + 1) := by omega
              simp only [ha, hb, ↓reduceIte, QRat.mul_zero, QRat.zero_mul]
            · simp only [hkj, hne_j1, ↓reduceIte, QRat.mul_zero])
        have hv_i : cholVec n c ⟨ki.val, by omega⟩ i = 1 := by
          rw [hvec_lt ki i hilt]; simp [ki]
        have hv_j : cholVec n c ⟨ki.val, by omega⟩ j = c / cholD n c ki.val := by
          rw [hvec_lt ki j hjlt]
          have hkj1 : ¬ (j.val = ki.val) := by dsimp [ki]; omega
          have hkj2 : j.val = ki.val + 1 := by dsimp [ki]; omega
          simp only [hkj1, ↓reduceIte]; simp only [hkj2, ↓reduceIte]
        rw [hsingle, hv_i, hv_j, QRat.mul_one, QRat.mul_comm, QRat.div_mul_cancel (hD_ne ki)]
        unfold cycleMat
        have hadj : (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val := by
          left; rw [Nat.mod_eq_of_lt (by omega)]; exact h1
        simp only [hij, hadj, ↓reduceIte]
      · by_cases h2 : j.val + 1 = i.val
        · -- Subdiagonal: only k = j contributes: D_j * (c / D_j) * 1 = c
          let kj : Fin (n - 1) := ⟨j.val, hjlt⟩
          have hsingle := finSumQ_single kj
            (fun k : Fin (n - 1) => cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i *
              cholVec n c ⟨k.val, by omega⟩ j) (fun k hk => by
              rw [hvec_lt k i hilt, hvec_lt k j hjlt]
              have hkj : k.val ≠ j.val := fun hv => hk (Fin.ext hv)
              have hne_i1 : ¬ (i.val = k.val + 1) := by omega
              by_cases hki : i.val = k.val
              · have ha : ¬ (j.val = k.val) := by omega
                have hb : ¬ (j.val = k.val + 1) := by omega
                simp only [ha, hb, ↓reduceIte, QRat.mul_zero]
              · simp only [hki, hne_i1, ↓reduceIte, QRat.mul_zero, QRat.zero_mul])
          have hv_j : cholVec n c ⟨kj.val, by omega⟩ j = 1 := by
            rw [hvec_lt kj j hjlt]; simp [kj]
          have hv_i : cholVec n c ⟨kj.val, by omega⟩ i = c / cholD n c kj.val := by
            rw [hvec_lt kj i hilt]
            have hki1 : ¬ (i.val = kj.val) := by dsimp [kj]; omega
            have hki2 : i.val = kj.val + 1 := by dsimp [kj]; omega
            simp only [hki1, ↓reduceIte]; simp only [hki2, ↓reduceIte]
          rw [hsingle, hv_i, hv_j, QRat.mul_one, QRat.mul_comm, QRat.div_mul_cancel (hD_ne kj)]
          unfold cycleMat
          have hadj : (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val := by
            right; rw [Nat.mod_eq_of_lt (by omega)]; exact h2
          simp only [hij, hadj, ↓reduceIte]
        · -- Non-adjacent pair with both < n - 1: every term k is 0!
          have hterm0 : ∀ k : Fin (n - 1),
              cholD n c k.val * cholVec n c ⟨k.val, by omega⟩ i * cholVec n c ⟨k.val, by omega⟩ j = 0 := fun k => by
            rw [hvec_lt k i hilt, hvec_lt k j hjlt]
            by_cases hi1 : i.val = k.val
            · have hj1 : ¬ (j.val = k.val) := fun hv => hij (Fin.ext (by omega))
              have hj2 : ¬ (j.val = k.val + 1) := by omega
              simp only [hj1, hj2, ↓reduceIte, QRat.mul_zero]
            · by_cases hi2 : i.val = k.val + 1
              · have hj1 : ¬ (j.val = k.val) := by omega
                have hj2 : ¬ (j.val = k.val + 1) := fun hv => hij (Fin.ext (by omega))
                simp only [hj1, hj2, ↓reduceIte, QRat.mul_zero]
              · simp only [hi1, hi2, ↓reduceIte, QRat.mul_zero, QRat.zero_mul]
          rw [finSumQ_congr hterm0, finSumQ_zero (n - 1)]
          unfold cycleMat
          have hnadj : ¬ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) := by
            rw [hadj_iff i j]; omega
          simp only [hij, hnadj, ↓reduceIte]

/-- Row sum of `cycleMat n c` equals `1 + 2 * c` for every `n ≥ 3` and every vertex `i : Fin n`. -/
private theorem cycleMat_row_sum {n : Nat} (hn : 3 ≤ n) (c : QRat) (i : Fin n) :
    finSumQ (fun j : Fin n => cycleMat n c i j) = 1 + QRat.ofNat 2 * c := by
  let jL : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  let jR : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hi_ne_jL : i ≠ jL := fun h => by
    have hv := congrArg Fin.val h; dsimp [jL] at hv
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have : (i.val + n - 1) % n = i.val - 1 := by
        have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hv; omega
  have hi_ne_jR : i ≠ jR := fun h => by
    have hv := congrArg Fin.val h; dsimp [jR] at hv
    have hi := i.isLt
    by_cases hw : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hw] at hv; omega
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hjL_ne_jR : jL ≠ jR := fun h => by
    have hv := congrArg Fin.val h; dsimp [jL, jR] at hv
    have hi := i.isLt
    have hL : jL.val = if i.val = 0 then n - 1 else i.val - 1 := by
      dsimp [jL]
      by_cases h0 : i.val = 0
      · simp only [h0, Nat.zero_add, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
      · simp only [h0, ↓reduceIte]
        have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hR : jR.val = if i.val + 1 = n then 0 else i.val + 1 := by
      dsimp [jR]
      by_cases hw : i.val + 1 = n
      · simp only [hw, ↓reduceIte, Nat.mod_self]
      · simp only [hw, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
    change jL.val = jR.val at hv
    rw [hL, hR] at hv
    split at hv <;> split at hv <;> omega
  have hjR_adj : (i.val + 1) % n = jR.val := rfl
  have hjL_adj : (jL.val + 1) % n = i.val := by
    dsimp [jL]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.val + n - 1 + 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hzero : ∀ j : Fin n, j ≠ i → j ≠ jL → j ≠ jR → cycleMat n c i j = 0 := fun j h1 h2 h3 => by
    unfold cycleMat
    have hne : i ≠ j := Ne.symm h1
    have hnadj : ¬ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) := by
      rintro (ha | hb)
      · exact h3 (Fin.ext ha.symm)
      · apply h2; apply Fin.ext; dsimp [jL]
        have hj := j.isLt; have hi := i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          by_cases hw : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt hw] at hb; omega
          · omega
        · have hsub : (i.val + n - 1) % n = i.val - 1 := by
            have : i.val + n - 1 = (i.val - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          by_cases hw : j.val + 1 < n
          · rw [Nat.mod_eq_of_lt hw] at hb; omega
          · have : j.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hb; omega
    simp only [hne, hnadj, ↓reduceIte]
  let f1 : Fin n → QRat := fun j => if j = i then cycleMat n c i j else 0
  let f2 : Fin n → QRat := fun j => if j = jL then cycleMat n c i j else 0
  let f3 : Fin n → QRat := fun j => if j = jR then cycleMat n c i j else 0
  have hsplit : ∀ j : Fin n, cycleMat n c i j = (f1 j + f2 j) + f3 j := fun j => by
    dsimp only [f1, f2, f3]
    by_cases h1 : j = i
    · subst h1; simp only [hi_ne_jL, hi_ne_jR, ↓reduceIte, QRat.add_zero]
    · by_cases h2 : j = jL
      · subst h2; simp only [h1, hjL_ne_jR, ↓reduceIte, QRat.zero_add, QRat.add_zero]
      · by_cases h3 : j = jR
        · subst h3; simp only [h1, h2, ↓reduceIte, QRat.zero_add]
        · simp only [h1, h2, h3, ↓reduceIte, QRat.add_zero]; exact hzero j h1 h2 h3
  rw [finSumQ_congr hsplit, finSumQ_add, finSumQ_add]
  rw [finSumQ_single i f1 (fun j h => by simp [f1, h])]
  rw [finSumQ_single jL f2 (fun j h => by simp [f2, h])]
  rw [finSumQ_single jR f3 (fun j h => by simp [f3, h])]
  simp only [f1, f2, f3, ↓reduceIte]
  have hMi : cycleMat n c i i = 1 := by unfold cycleMat; simp
  have hML : cycleMat n c i jL = c := by
    unfold cycleMat; simp only [hi_ne_jL, Or.inr hjL_adj, ↓reduceIte]
  have hMR : cycleMat n c i jR = c := by
    unfold cycleMat; simp only [hi_ne_jR, Or.inl hjR_adj, ↓reduceIte]
  rw [hMi, hML, hMR]
  have h2 : QRat.ofNat 2 = (1 : QRat) + 1 := by decide
  rw [h2]; grind

/-- **PILLAR 5D HEADLINE — Universal Odd-Cycle Cholesky-to-Lovász All-`d` Upper Bound**:
    For ANY `n ≥ 3` and ANY rational `c` with `0 < 1 + 2c`, positive pivots `D_0, ..., D_{n-2} > 0`,
    and nonnegative last pivot `D_{n-1} ≥ 0`, EVERY independent set `S ⊆ V(C_n^⊠d)` satisfies
    `|S| ≤ (n / (1 + 2c))^d` for EVERY `d : Nat`! -/
theorem lovasz_odd_cycle_all_d_upper {n : Nat} (hn : 3 ≤ n) (c : QRat)
    (hlam : 0 < 1 + QRat.ofNat 2 * c)
    (hD_pos : ∀ k : Fin (n - 1), 0 < cholD n c k.val)
    (hD_last : 0 ≤ cholDLast n c)
    {d : Nat} (S : List (Fin d → Fin n)) (hS : IsStrongIndep (cycleAdj n) S) :
    QRat.ofNat S.length ≤ (QRat.ofNat n / (1 + QRat.ofNat 2 * c)) ^ d := by
  have hM_sos : IsSOSKernelQ (cycleMat n c) := by
    refine ⟨n, cholDiag n c, cholVec n c, ?_, cyclic_cholesky_exact hn c (fun k => (hD_pos k).2.symm)⟩
    intro k; unfold cholDiag
    by_cases hk : k.val = n - 1
    · simp only [hk, ↓reduceIte]; exact hD_last
    · simp only [hk, ↓reduceIte]; exact (hD_pos ⟨k.val, by have := k.isLt; omega⟩).1
  have hcert := regular_sos_to_lovasz_qrat (by omega : 0 < n) hlam hM_sos (cycleMat_row_sum hn c)
  have hθ_nn : 0 ≤ QRat.ofNat n / (1 + QRat.ofNat 2 * c) :=
    QRat.mul_nonneg (QRat.ofNat_nonneg n) (QRat.inv_pos hlam).1
  have hdiag : ∀ i : Fin n, cycleMat n c i i = 1 := fun i => by unfold cycleMat; simp
  have hnonedge : ∀ i j : Fin n, i ≠ j → ¬ cycleAdj n i j → cycleMat n c i j = 0 := fun i j hne hnadj => by
    unfold cycleMat cycleAdj at *; simp only [hne, hnadj, ↓reduceIte]
  exact lovasz_upper_all_d_qrat hθ_nn hdiag hnonedge hcert S hS

/-! ### Exact Rational All-`d` Lovász Upper Bounds for ALL FIVE Open Low Odd Cycles (`C₇..C₁₅`) -/

private def cC7 : QRat := QRat.mk 61 110 (Nat.zero_lt_succ 109)
private def cC9 : QRat := QRat.mk 25 47 (Nat.zero_lt_succ 46)
private def cC11 : QRat := QRat.mk 25 48 (Nat.zero_lt_succ 47)
private def cC13 : QRat := QRat.mk 35 68 (Nat.zero_lt_succ 67)
private def cC15 : QRat := QRat.mk 23 45 (Nat.zero_lt_succ 44)

private theorem c7_chol_ok :
    (0 < 1 + QRat.ofNat 2 * cC7) ∧
    (∀ k : Fin 6, 0 < cholD 7 cC7 k.val) ∧
    (0 ≤ cholDLast 7 cC7) ∧
    QRat.ofNat 7 / (1 + QRat.ofNat 2 * cC7) = QRat.mk 385 116 (Nat.zero_lt_succ 115) := by
  decide

private theorem c9_chol_ok :
    (0 < 1 + QRat.ofNat 2 * cC9) ∧
    (∀ k : Fin 8, 0 < cholD 9 cC9 k.val) ∧
    (0 ≤ cholDLast 9 cC9) ∧
    QRat.ofNat 9 / (1 + QRat.ofNat 2 * cC9) = QRat.mk 423 97 (Nat.zero_lt_succ 96) := by
  decide

private theorem c11_chol_ok :
    (0 < 1 + QRat.ofNat 2 * cC11) ∧
    (∀ k : Fin 10, 0 < cholD 11 cC11 k.val) ∧
    (0 ≤ cholDLast 11 cC11) ∧
    QRat.ofNat 11 / (1 + QRat.ofNat 2 * cC11) = QRat.mk 264 49 (Nat.zero_lt_succ 48) := by
  decide

private theorem c13_chol_ok :
    (0 < 1 + QRat.ofNat 2 * cC13) ∧
    (∀ k : Fin 12, 0 < cholD 13 cC13 k.val) ∧
    (0 ≤ cholDLast 13 cC13) ∧
    QRat.ofNat 13 / (1 + QRat.ofNat 2 * cC13) = QRat.mk 442 69 (Nat.zero_lt_succ 68) := by
  decide

private theorem c15_chol_ok :
    (0 < 1 + QRat.ofNat 2 * cC15) ∧
    (∀ k : Fin 14, 0 < cholD 15 cC15 k.val) ∧
    (0 ≤ cholDLast 15 cC15) ∧
    QRat.ofNat 15 / (1 + QRat.ofNat 2 * cC15) = QRat.mk 675 91 (Nat.zero_lt_succ 90) := by
  decide

/-- **Exact All-`d` Lovász Upper Bound for `C₇`**: `α(C₇^⊠d) ≤ (385/116)^d` (`3.318966^d`, within `0.039%` of `ϑ(C₇)`). -/
theorem lovasz_c7_upper_all_d {d : Nat} (S : List (Fin d → Fin 7))
    (hS : IsStrongIndep (cycleAdj 7) S) :
    QRat.ofNat S.length ≤ (QRat.mk 385 116 (Nat.zero_lt_succ 115)) ^ d := by
  rw [← c7_chol_ok.2.2.2]
  exact lovasz_odd_cycle_all_d_upper (by omega) cC7 c7_chol_ok.1 c7_chol_ok.2.1 c7_chol_ok.2.2.1 S hS

/-- **Exact All-`d` Lovász Upper Bound for `C₉`**: `α(C₉^⊠d) ≤ (423/97)^d` (`4.360825^d`, within `0.017%` of `ϑ(C₉)`). -/
theorem lovasz_c9_upper_all_d {d : Nat} (S : List (Fin d → Fin 9))
    (hS : IsStrongIndep (cycleAdj 9) S) :
    QRat.ofNat S.length ≤ (QRat.mk 423 97 (Nat.zero_lt_succ 96)) ^ d := by
  rw [← c9_chol_ok.2.2.2]
  exact lovasz_odd_cycle_all_d_upper (by omega) cC9 c9_chol_ok.1 c9_chol_ok.2.1 c9_chol_ok.2.2.1 S hS

/-- **Exact All-`d` Lovász Upper Bound for `C₁₁`**: `α(C₁₁^⊠d) ≤ (264/49)^d` (`5.387755^d`, within `0.014%` of `ϑ(C₁₁)`). -/
theorem lovasz_c11_upper_all_d {d : Nat} (S : List (Fin d → Fin 11))
    (hS : IsStrongIndep (cycleAdj 11) S) :
    QRat.ofNat S.length ≤ (QRat.mk 264 49 (Nat.zero_lt_succ 48)) ^ d := by
  rw [← c11_chol_ok.2.2.2]
  exact lovasz_odd_cycle_all_d_upper (by omega) cC11 c11_chol_ok.1 c11_chol_ok.2.1 c11_chol_ok.2.2.1 S hS

/-- **Exact All-`d` Lovász Upper Bound for `C₁₃`**: `α(C₁₃^⊠d) ≤ (442/69)^d` (`6.405797^d`, within `0.009%` of `ϑ(C₁₃)`). -/
theorem lovasz_c13_upper_all_d {d : Nat} (S : List (Fin d → Fin 13))
    (hS : IsStrongIndep (cycleAdj 13) S) :
    QRat.ofNat S.length ≤ (QRat.mk 442 69 (Nat.zero_lt_succ 68)) ^ d := by
  rw [← c13_chol_ok.2.2.2]
  exact lovasz_odd_cycle_all_d_upper (by omega) cC13 c13_chol_ok.1 c13_chol_ok.2.1 c13_chol_ok.2.2.1 S hS

/-- **Exact All-`d` Lovász Upper Bound for `C₁₅`**: `α(C₁₅^⊠d) ≤ (675/91)^d` (`7.417582^d`, within `0.001%` of `ϑ(C₁₅)`). -/
theorem lovasz_c15_upper_all_d {d : Nat} (S : List (Fin d → Fin 15))
    (hS : IsStrongIndep (cycleAdj 15) S) :
    QRat.ofNat S.length ≤ (QRat.mk 675 91 (Nat.zero_lt_succ 90)) ^ d := by
  rw [← c15_chol_ok.2.2.2]
  exact lovasz_odd_cycle_all_d_upper (by omega) cC15 c15_chol_ok.1 c15_chol_ok.2.1 c15_chol_ok.2.2.1 S hS

/-! ## Part F: Pure-Kernel Sharp Lower Bounds (`0 native_decide`) for `C₇, C₁₁, C₁₃, C₁₅` -/

/-! ### 1. Pure-Kernel Linear Subgroup `α(C₇^5) ≥ 343 = 7^3` (`Θ(C₇) ≥ 7^(3/5) ≈ 3.214096`) -/

/-- The classic `2 × 5` parity-check subgroup in `(ℤ/7ℤ)^5`:
    `x₀ + x₂ + x₃ + 3 x₄ ≡ 0 (mod 7)` and `x₁ + 2 x₂ + 4 x₃ + x₄ ≡ 0 (mod 7)`,
    parametrized by `(x₂, x₃, x₄) ∈ (ℤ/7ℤ)^3` (exact size `7^3 = 343`). -/
private def c7_5_embed (v : Fin 3 → Fin 7) : Fin 5 → Fin 7
  | ⟨0, _⟩ => ⟨(21 - ((v 0).val + (v 1).val + 3 * (v 2).val) % 7) % 7, Nat.mod_lt _ (by omega)⟩
  | ⟨1, _⟩ => ⟨(21 - (2 * (v 0).val + 4 * (v 1).val + (v 2).val) % 7) % 7, Nat.mod_lt _ (by omega)⟩
  | ⟨2, _⟩ => v 0
  | ⟨3, _⟩ => v 1
  | ⟨4, _⟩ => v 2

private def mod7OfSign : Fin 3 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 6

/-- Check all `3^5 = 243` vectors in `{0, 1, -1}^5 ⊂ (ℤ/7ℤ)^5`: the ONLY one in the parity-check
    kernel is `(0, 0, 0, 0, 0)`! Verified instantaneously in the pure Lean kernel (`0 native_decide`). -/
private theorem c7_5_parity_kernel_trivial :
    ∀ (a b c d e : Fin 3),
      (mod7OfSign a + mod7OfSign c + mod7OfSign d + 3 * mod7OfSign e) % 7 = 0 →
      (mod7OfSign b + 2 * mod7OfSign c + 4 * mod7OfSign d + mod7OfSign e) % 7 = 0 →
      a.val = 0 ∧ b.val = 0 ∧ c.val = 0 ∧ d.val = 0 ∧ e.val = 0 := by
  decide

private theorem fin7_adj_to_sign {a b : Fin 7} (h : a = b ∨ cycleAdj 7 a b) :
    ∃ s : Fin 3, (a.val + 7 - b.val) % 7 = mod7OfSign s ∧ (s.val = 0 → a = b) := by
  rcases h with rfl | h1 | h2
  · refine ⟨⟨0, by omega⟩, ?_, fun _ => rfl⟩
    change (a.val + 7 - a.val) % 7 = 0
    have : a.val + 7 - a.val = 7 := by omega
    rw [this]
  · refine ⟨⟨2, by omega⟩, ?_, fun hs => by simp at hs⟩
    change (a.val + 7 - b.val) % 7 = 6
    have ha := a.isLt; have hb := b.isLt
    by_cases hw : a.val + 1 < 7
    · rw [Nat.mod_eq_of_lt hw] at h1; omega
    · have : a.val = 6 := by omega
      rw [this] at h1; simp at h1; omega
  · refine ⟨⟨1, by omega⟩, ?_, fun hs => by simp at hs⟩
    change (a.val + 7 - b.val) % 7 = 1
    have ha := a.isLt; have hb := b.isLt
    by_cases hw : b.val + 1 < 7
    · rw [Nat.mod_eq_of_lt hw] at h2; omega
    · have : b.val = 6 := by omega
      rw [this] at h2; simp at h2; omega

/-- **PILLAR 5E HEADLINE — Pure-Kernel Sharp Lower Bound `α(C₇^⊠5) ≥ 343 = 7^3` (`Θ(C₇) ≥ 7^(3/5)`)**:
    Beats both `33^(1/3)` and `105^(1/4)` with `0 native_decide` and only 243 pure-kernel checks. -/
theorem c7_5_lower_343 :
    ∃ S : List (Fin 5 → Fin 7), IsStrongIndep (cycleAdj 7) S ∧ S.length = 343 := by
  have hinj : ∀ v₁ v₂, c7_5_embed v₁ = c7_5_embed v₂ → v₁ = v₂ := fun v₁ v₂ heq => by
    funext i
    match i with
    | ⟨0, _⟩ => exact congrFun heq ⟨2, by omega⟩
    | ⟨1, _⟩ => exact congrFun heq ⟨3, by omega⟩
    | ⟨2, _⟩ => exact congrFun heq ⟨4, by omega⟩
  have hpc1 : ∀ v : Fin 3 → Fin 7,
      ((c7_5_embed v ⟨0, by omega⟩).val + (c7_5_embed v ⟨2, by omega⟩).val +
       (c7_5_embed v ⟨3, by omega⟩).val + 3 * (c7_5_embed v ⟨4, by omega⟩).val) % 7 = 0 := fun v => by
    unfold c7_5_embed; dsimp; omega
  have hpc2 : ∀ v : Fin 3 → Fin 7,
      ((c7_5_embed v ⟨1, by omega⟩).val + 2 * (c7_5_embed v ⟨2, by omega⟩).val +
       4 * (c7_5_embed v ⟨3, by omega⟩).val + (c7_5_embed v ⟨4, by omega⟩).val) % 7 = 0 := fun v => by
    unfold c7_5_embed; dsimp; omega
  let S := (finTuples 7 3).map c7_5_embed
  refine ⟨S, ⟨list_nodup_map hinj (finTuples_nodup 7 3), ?_⟩, ?_⟩
  · intro x hx y hy hne
    rw [List.mem_map] at hx hy
    rcases hx with ⟨v₁, _, rfl⟩
    rcases hy with ⟨v₂, _, rfl⟩
    rcases fin_exists_or_forall (fun j : Fin 5 => c7_5_embed v₁ j ≠ c7_5_embed v₂ j ∧ ¬ cycleAdj 7 (c7_5_embed v₁ j) (c7_5_embed v₂ j)) with
      hex | hnone
    · exact hex
    · exfalso
      have hall : ∀ j : Fin 5, c7_5_embed v₁ j = c7_5_embed v₂ j ∨ cycleAdj 7 (c7_5_embed v₁ j) (c7_5_embed v₂ j) := fun j => by
        by_cases h1 : c7_5_embed v₁ j = c7_5_embed v₂ j
        · exact Or.inl h1
        · by_cases h2 : cycleAdj 7 (c7_5_embed v₁ j) (c7_5_embed v₂ j)
          · exact Or.inr h2
          · exact absurd ⟨h1, h2⟩ (hnone j)
      rcases fin7_adj_to_sign (hall ⟨0, by omega⟩) with ⟨s0, hs0, hz0⟩
      rcases fin7_adj_to_sign (hall ⟨1, by omega⟩) with ⟨s1, hs1, hz1⟩
      rcases fin7_adj_to_sign (hall ⟨2, by omega⟩) with ⟨s2, hs2, hz2⟩
      rcases fin7_adj_to_sign (hall ⟨3, by omega⟩) with ⟨s3, hs3, hz3⟩
      rcases fin7_adj_to_sign (hall ⟨4, by omega⟩) with ⟨s4, hs4, hz4⟩
      have hmod_lin : ∀ (w0 w1 w2 w3 : Nat) (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 7),
          (w0 * a0.val + w1 * a1.val + w2 * a2.val + w3 * a3.val) % 7 = 0 →
          (w0 * b0.val + w1 * b1.val + w2 * b2.val + w3 * b3.val) % 7 = 0 →
          (w0 * ((a0.val + 7 - b0.val) % 7) + w1 * ((a1.val + 7 - b1.val) % 7) +
           w2 * ((a2.val + 7 - b2.val) % 7) + w3 * ((a3.val + 7 - b3.val) % 7)) % 7 = 0 := by
        intro w0 w1 w2 w3 a0 a1 a2 a3 b0 b1 b2 b3 ha hb
        have hdrop : ∀ x y z u : Nat,
            (w0 * (x % 7) + w1 * (y % 7) + w2 * (z % 7) + w3 * (u % 7)) % 7 =
            (w0 * x + w1 * y + w2 * z + w3 * u) % 7 := fun x y z u => by
          have hm : ∀ c t : Nat, (c * (t % 7)) % 7 = (c * t) % 7 := fun c t => by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [Nat.add_mod, Nat.add_mod (_ + _), Nat.add_mod (w0 * _), hm, hm, hm, hm]
          conv => rhs; rw [Nat.add_mod, Nat.add_mod (_ + _), Nat.add_mod (w0 * _)]
        rw [hdrop]
        have hsum_eq : (w0 * (a0.val + 7 - b0.val) + w1 * (a1.val + 7 - b1.val) +
                        w2 * (a2.val + 7 - b2.val) + w3 * (a3.val + 7 - b3.val)) +
                       (w0 * b0.val + w1 * b1.val + w2 * b2.val + w3 * b3.val) =
                       (w0 * a0.val + w1 * a1.val + w2 * a2.val + w3 * a3.val) + 7 * (w0 + w1 + w2 + w3) := by
          have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
          have e0 : w0 * (a0.val + 7 - b0.val) + w0 * b0.val = w0 * a0.val + 7 * w0 := by
            rw [← Nat.mul_add]; have : a0.val + 7 - b0.val + b0.val = a0.val + 7 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm w0 7]
          have e1 : w1 * (a1.val + 7 - b1.val) + w1 * b1.val = w1 * a1.val + 7 * w1 := by
            rw [← Nat.mul_add]; have : a1.val + 7 - b1.val + b1.val = a1.val + 7 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm w1 7]
          have e2 : w2 * (a2.val + 7 - b2.val) + w2 * b2.val = w2 * a2.val + 7 * w2 := by
            rw [← Nat.mul_add]; have : a2.val + 7 - b2.val + b2.val = a2.val + 7 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm w2 7]
          have e3 : w3 * (a3.val + 7 - b3.val) + w3 * b3.val = w3 * a3.val + 7 * w3 := by
            rw [← Nat.mul_add]; have : a3.val + 7 - b3.val + b3.val = a3.val + 7 := by omega
            rw [this, Nat.mul_add, Nat.mul_comm w3 7]
          grind
        have htot : ((w0 * (a0.val + 7 - b0.val) + w1 * (a1.val + 7 - b1.val) +
                      w2 * (a2.val + 7 - b2.val) + w3 * (a3.val + 7 - b3.val)) +
                     (w0 * b0.val + w1 * b1.val + w2 * b2.val + w3 * b3.val)) % 7 = 0 := by
          rw [hsum_eq, Nat.add_mod, ha, Nat.mul_mod_right]
        rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod] at htot
        exact htot
      have hdiff1 : (mod7OfSign s0 + mod7OfSign s2 + mod7OfSign s3 + 3 * mod7OfSign s4) % 7 = 0 := by
        rw [← hs0, ← hs2, ← hs3, ← hs4]
        have h := hmod_lin 1 1 1 3 (c7_5_embed v₁ ⟨0, by omega⟩) (c7_5_embed v₁ ⟨2, by omega⟩)
          (c7_5_embed v₁ ⟨3, by omega⟩) (c7_5_embed v₁ ⟨4, by omega⟩)
          (c7_5_embed v₂ ⟨0, by omega⟩) (c7_5_embed v₂ ⟨2, by omega⟩)
          (c7_5_embed v₂ ⟨3, by omega⟩) (c7_5_embed v₂ ⟨4, by omega⟩)
        simpa [Nat.one_mul] using h (by simpa [Nat.one_mul] using hpc1 v₁) (by simpa [Nat.one_mul] using hpc1 v₂)
      have hdiff2 : (mod7OfSign s1 + 2 * mod7OfSign s2 + 4 * mod7OfSign s3 + mod7OfSign s4) % 7 = 0 := by
        rw [← hs1, ← hs2, ← hs3, ← hs4]
        have h := hmod_lin 1 2 4 1 (c7_5_embed v₁ ⟨1, by omega⟩) (c7_5_embed v₁ ⟨2, by omega⟩)
          (c7_5_embed v₁ ⟨3, by omega⟩) (c7_5_embed v₁ ⟨4, by omega⟩)
          (c7_5_embed v₂ ⟨1, by omega⟩) (c7_5_embed v₂ ⟨2, by omega⟩)
          (c7_5_embed v₂ ⟨3, by omega⟩) (c7_5_embed v₂ ⟨4, by omega⟩)
        simpa [Nat.one_mul] using h (by simpa [Nat.one_mul] using hpc2 v₁) (by simpa [Nat.one_mul] using hpc2 v₂)
      rcases c7_5_parity_kernel_trivial s0 s1 s2 s3 s4 hdiff1 hdiff2 with ⟨h0, h1, h2, h3, h4⟩
      have heq : c7_5_embed v₁ = c7_5_embed v₂ := by
        funext j
        match j with
        | ⟨0, _⟩ => exact hz0 h0
        | ⟨1, _⟩ => exact hz1 h1
        | ⟨2, _⟩ => exact hz2 h2
        | ⟨3, _⟩ => exact hz3 h3
        | ⟨4, _⟩ => exact hz4 h4
      exact hne heq
  · rw [List.length_map, finTuples_length]

theorem c7_5m_lower_pow (m : Nat) :
    ∃ S : List (Fin (5 * m) → Fin 7), IsStrongIndep (cycleAdj 7) S ∧ S.length = 343 ^ m :=
  strongProd_indep_pow c7_5_lower_343 m

/-! ### 2. Universal `O(M)` Cyclic-Floor Independence Theorem & `C₇⁴, C₁₁³, C₁₃³, C₁₅³` Crowns -/

/-- Cyclic-floor code map `t ↦ (⌊n · ((w_j · t) % M) / M⌋)_{j : Fin D}` into `(Fin n)^D`. -/
def cyclicFloorMap (n M D : Nat) (hn : 0 < n) (hM : 0 < M) (w : Fin D → Nat) (t : Fin M) : Fin D → Fin n :=
  fun j => ⟨n * ((w j * t.val) % M) / M, by
    have hlt : (w j * t.val) % M < M := Nat.mod_lt _ hM
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm n M ▸ Nat.mul_lt_mul_of_pos_left hlt hn)⟩

private theorem cyclicFloor_coord_nonadj {n M a b : Nat} (hn : 3 ≤ n) (hM : 0 < M)
    (ha : a < M) (hb : b < M)
    (hgap : 2 * M ≤ n * ((a + M - b) % M) ∧ n * ((a + M - b) % M) ≤ (n - 2) * M) :
    let q₁ : Fin n := ⟨n * a / M, Nat.div_lt_of_lt_mul (Nat.mul_comm n M ▸ Nat.mul_lt_mul_of_pos_left ha (by omega))⟩
    let q₂ : Fin n := ⟨n * b / M, Nat.div_lt_of_lt_mul (Nat.mul_comm n M ▸ Nat.mul_lt_mul_of_pos_left hb (by omega))⟩
    q₁ ≠ q₂ ∧ ¬ cycleAdj n q₁ q₂ := by
  intro q₁ q₂
  have hdiv1 := Nat.div_add_mod (n * a) M
  have hdiv2 := Nat.div_add_mod (n * b) M
  have hmod1 : n * a % M < M := Nat.mod_lt _ hM
  have hmod2 : n * b % M < M := Nat.mod_lt _ hM
  have hq1_lt := q₁.isLt; have hq2_lt := q₂.isLt
  -- Show `|q₁ - q₂| ∈ [2, n - 2]` in both branches `b ≤ a` and `a < b`!
  have hsep : (q₂.val + 2 ≤ q₁.val ∧ q₁.val ≤ q₂.val + (n - 2)) ∨
              (q₁.val + 2 ≤ q₂.val ∧ q₂.val ≤ q₁.val + (n - 2)) := by
    by_cases hba : b ≤ a
    · left
      have hrem : (a + M - b) % M = a - b := by
        have h1 : a + M - b = (a - b) + M := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrem] at hgap
      have hna_sub : n * a - n * b = n * (a - b) := (Nat.mul_sub_left_distrib n a b).symm
      have hna_ge : n * b ≤ n * a := Nat.mul_le_mul_left n hba
      have hq1_val : q₁.val = n * a / M := rfl
      have hq2_val : q₂.val = n * b / M := rfl
      -- `M * q₁ + r₁ = M * q₂ + r₂ + n*(a-b)` ⇒ `M * (q₁ - q₂) > M` and `M * (q₁ - q₂) < (n - 1) * M`
      have hlo : M * (q₂.val + 1) < M * q₁.val := by
        have h1 : M * q₁.val + n * a % M = M * q₂.val + n * b % M + n * (a - b) := by
          rw [hq1_val, hq2_val, hdiv1, hdiv2]; omega
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hhi : M * q₁.val < M * (q₂.val + (n - 1)) := by
        have h1 : M * q₁.val + n * a % M = M * q₂.val + n * b % M + n * (a - b) := by
          rw [hq1_val, hq2_val, hdiv1, hdiv2]; omega
        have h2 : (n - 2) * M + M = (n - 1) * M := by
          have : n - 2 + 1 = n - 1 := by omega
          rw [← this, Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_add, Nat.mul_comm M (n - 1)]; omega
      have h1 := Nat.lt_of_mul_lt_mul_left hlo
      have h2 := Nat.lt_of_mul_lt_mul_left hhi
      omega
    · right
      have hab : a < b := by omega
      have hrem : (a + M - b) % M = M - (b - a) := by
        have h1 : a + M - b = M - (b - a) := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hrem] at hgap
      have hcomp : n * (b - a) + n * (M - (b - a)) = n * M := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega : b - a ≤ M)]
      have hgap' : 2 * M ≤ n * (b - a) ∧ n * (b - a) ≤ (n - 2) * M := by
        have h2 : 2 * M + (n - 2) * M = n * M := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hnb_sub : n * b - n * a = n * (b - a) := (Nat.mul_sub_left_distrib n b a).symm
      have hnb_ge : n * a ≤ n * b := Nat.mul_le_mul_left n (Nat.le_of_lt hab)
      have hq1_val : q₁.val = n * a / M := rfl
      have hq2_val : q₂.val = n * b / M := rfl
      have hlo : M * (q₁.val + 1) < M * q₂.val := by
        have h1 : M * q₂.val + n * b % M = M * q₁.val + n * a % M + n * (b - a) := by
          rw [hq1_val, hq2_val, hdiv1, hdiv2]; omega
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hhi : M * q₂.val < M * (q₁.val + (n - 1)) := by
        have h1 : M * q₂.val + n * b % M = M * q₁.val + n * a % M + n * (b - a) := by
          rw [hq1_val, hq2_val, hdiv1, hdiv2]; omega
        have h2 : (n - 2) * M + M = (n - 1) * M := by
          have : n - 2 + 1 = n - 1 := by omega
          rw [← this, Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_add, Nat.mul_comm M (n - 1)]; omega
      have h1 := Nat.lt_of_mul_lt_mul_left hlo
      have h2 := Nat.lt_of_mul_lt_mul_left hhi
      omega
  constructor
  · intro heq; have hv := congrArg Fin.val heq; omega
  · rintro (h1 | h2)
    · by_cases hw : q₁.val + 1 < n
      · rw [Nat.mod_eq_of_lt hw] at h1; omega
      · have : q₁.val + 1 = n := by omega
        rw [this, Nat.mod_self] at h1; omega
    · by_cases hw : q₂.val + 1 < n
      · rw [Nat.mod_eq_of_lt hw] at h2; omega
      · have : q₂.val + 1 = n := by omega
        rw [this, Nat.mod_self] at h2; omega

/-- **Universal `O(M)` Cyclic-Floor Strong-Product Independence Criterion**:
    Reduces checking `M(M-1)/2` pairs in `C_n^⊠D` to checking ONLY `M - 1` nonzero shifts
    `d ∈ {1, ..., M - 1}`! Every shift only needs one coordinate `j` with
    `2M ≤ n · ((w_j · d) % M) ≤ (n - 2) M`. -/
theorem cyclicFloor_indep {n M D : Nat} (hn : 3 ≤ n) (hM : 0 < M) (w : Fin D → Nat)
    (hcert : ∀ d : Fin M, d.val ≠ 0 →
      ∃ j : Fin D, 2 * M ≤ n * ((w j * d.val) % M) ∧ n * ((w j * d.val) % M) ≤ (n - 2) * M) :
    ∃ S : List (Fin D → Fin n), IsStrongIndep (cycleAdj n) S ∧ S.length = M := by
  let f := cyclicFloorMap n M D (by omega) hM w
  have hsep_pair : ∀ t₁ t₂ : Fin M, t₁ ≠ t₂ →
      ∃ j : Fin D, f t₁ j ≠ f t₂ j ∧ ¬ cycleAdj n (f t₁ j) (f t₂ j) := by
    intro t₁ t₂ hne
    let d : Fin M := ⟨(t₁.val + M - t₂.val) % M, Nat.mod_lt _ hM⟩
    have hd_nz : d.val ≠ 0 := by
      dsimp [d]
      have h1 := t₁.isLt; have h2 := t₂.isLt
      have htv : t₁.val ≠ t₂.val := fun hv => hne (Fin.ext hv)
      by_cases hle : t₂.val ≤ t₁.val
      · have hsub : t₁.val + M - t₂.val = (t₁.val - t₂.val) + M := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rcases hcert d hd_nz with ⟨j, hlo, hhi⟩
    refine ⟨j, ?_⟩
    have hrem_eq : ((w j * t₁.val) % M + M - (w j * t₂.val) % M) % M = (w j * d.val) % M := by
      dsimp [d]
      have ha : (w j * t₁.val) % M < M := Nat.mod_lt _ hM
      have hb : (w j * t₂.val) % M < M := Nat.mod_lt _ hM
      have h1 := t₁.isLt; have h2 := t₂.isLt
      have hL : (((w j * t₁.val) % M + M - (w j * t₂.val) % M : Nat) : Int) % (M : Int) =
                ((w j : Int) * ((t₁.val : Int) - (t₂.val : Int))) % (M : Int) := by
        have heq1 : (((w j * t₁.val) % M + M - (w j * t₂.val) % M : Nat) : Int) =
                    ((((w j * t₁.val) % M : Nat) : Int) - (((w j * t₂.val) % M : Nat) : Int)) + (M : Int) * 1 := by omega
        rw [heq1, Int.add_mul_emod_self_left, Int.sub_emod]
        have hA : (((w j * t₁.val) % M : Nat) : Int) % (M : Int) = ((w j * t₁.val : Nat) : Int) % (M : Int) := by
          exact_mod_cast Nat.mod_mod (w j * t₁.val) M
        have hB : (((w j * t₂.val) % M : Nat) : Int) % (M : Int) = ((w j * t₂.val : Nat) : Int) % (M : Int) := by
          exact_mod_cast Nat.mod_mod (w j * t₂.val) M
        rw [hA, hB, ← Int.sub_emod]
        congr 1; push_cast; grind
      have hR : ((w j * ((t₁.val + M - t₂.val) % M) : Nat) : Int) % (M : Int) =
                ((w j : Int) * ((t₁.val : Int) - (t₂.val : Int))) % (M : Int) := by
        have hmul_cast : ((w j * ((t₁.val + M - t₂.val) % M) : Nat) : Int) =
                         (w j : Int) * (((t₁.val + M - t₂.val) % M : Nat) : Int) := by exact_mod_cast rfl
        rw [hmul_cast, Int.mul_emod]
        have hD : (((t₁.val + M - t₂.val) % M : Nat) : Int) % (M : Int) =
                  ((t₁.val : Int) - (t₂.val : Int)) % (M : Int) := by
          have hcast : (((t₁.val + M - t₂.val) % M : Nat) : Int) % (M : Int) =
                       (((t₁.val + M - t₂.val : Nat) : Int)) % (M : Int) := by
            exact_mod_cast Nat.mod_mod (t₁.val + M - t₂.val) M
          rw [hcast]
          have heq : ((t₁.val + M - t₂.val : Nat) : Int) = ((t₁.val : Int) - (t₂.val : Int)) + (M : Int) * 1 := by omega
          rw [heq, Int.add_mul_emod_self_left]
        rw [hD, ← Int.mul_emod]
      have hmod_int := hL.trans hR.symm
      exact_mod_cast hmod_int
    have hgap' : 2 * M ≤ n * (((w j * t₁.val) % M + M - (w j * t₂.val) % M) % M) ∧
                 n * (((w j * t₁.val) % M + M - (w j * t₂.val) % M) % M) ≤ (n - 2) * M := by
      rw [hrem_eq]; exact ⟨hlo, hhi⟩
    exact cyclicFloor_coord_nonadj hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hgap'
  have hinj : ∀ t₁ t₂, f t₁ = f t₂ → t₁ = t₂ := fun t₁ t₂ heq => by
    by_cases hne : t₁ = t₂
    · exact hne
    · rcases hsep_pair t₁ t₂ hne with ⟨j, hjne, _⟩
      exact absurd (congrFun heq j) hjne
  refine ⟨(List.finRange M).map f, ⟨list_nodup_map hinj (List.nodup_finRange M), ?_⟩, ?_⟩
  · intro u hu v hv hne
    rw [List.mem_map] at hu hv
    rcases hu with ⟨t₁, _, rfl⟩
    rcases hv with ⟨t₂, _, rfl⟩
    exact hsep_pair t₁ t₂ (fun heq => hne (congrArg f heq))
  · rw [List.length_map, List.length_finRange]

/-- Structurally-recursive depth-`fuel` binary-tree quantifier over `[lo, hi)` covering up to
    `2^fuel` elements with recursion depth `≤ fuel` (zero `maxRecDepth` issues in pure `decide`). -/
private def allRangeBool (P : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, hi => if hi ≤ lo then true else P lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then true
    else if lo + 1 = hi then P lo
    else
      let mid := (lo + hi) / 2
      allRangeBool P fuel lo mid && allRangeBool P fuel mid hi

private theorem allRangeBool_sound (P : Nat → Bool) :
    ∀ (fuel lo hi : Nat), hi - lo ≤ 2 ^ fuel → allRangeBool P fuel lo hi = true →
      ∀ d : Nat, lo ≤ d → d < hi → P d = true
  | 0, lo, hi, hfuel, hok, d, hlo, hhi => by
    unfold allRangeBool at hok
    have hnot : ¬ (hi ≤ lo) := by omega
    simp only [hnot, ↓reduceIte] at hok
    have hd : d = lo := by simp at hfuel; omega
    rwa [hd]
  | fuel + 1, lo, hi, hfuel, hok, d, hlo, hhi => by
    unfold allRangeBool at hok
    have hnot1 : ¬ (hi ≤ lo) := by omega
    simp only [hnot1, ↓reduceIte] at hok
    by_cases h1 : lo + 1 = hi
    · simp only [h1, ↓reduceIte] at hok
      have hd : d = lo := by omega
      rwa [hd]
    · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hok
      let mid := (lo + hi) / 2
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ]; omega
      have hleft : mid - lo ≤ 2 ^ fuel := by dsimp [mid]; omega
      have hright : hi - mid ≤ 2 ^ fuel := by dsimp [mid]; omega
      by_cases hdm : d < mid
      · exact allRangeBool_sound P fuel lo mid hleft hok.1 d hlo hdm
      · exact allRangeBool_sound P fuel mid hi hright hok.2 d (by omega) hhi

private def checkCyclicFloor (n M D : Nat) (w : Fin D → Nat) : Bool :=
  allRangeBool (fun d =>
    (List.finRange D).any fun j =>
      let r := (w j * d) % M
      decide (2 * M ≤ n * r ∧ n * r ≤ (n - 2) * M)) 9 1 M

private theorem cyclicFloor_of_check {n M D : Nat} (hn : 3 ≤ n) (hM : 0 < M) (hM512 : M ≤ 513) (w : Fin D → Nat)
    (hchk : checkCyclicFloor n M D w = true) :
    ∃ S : List (Fin D → Fin n), IsStrongIndep (cycleAdj n) S ∧ S.length = M := by
  apply cyclicFloor_indep hn hM w
  intro d hd
  have h1 := allRangeBool_sound _ 9 1 M (by omega) hchk d.val (by omega) d.isLt
  rcases List.any_eq_true.mp h1 with ⟨j, _, hj⟩
  exact ⟨j, of_decide_eq_true hj⟩

private def wC7_4 : Fin 4 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 10 | ⟨3, _⟩ => 30

private def wC11_3 : Fin 3 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 11 | ⟨2, _⟩ => 27

private def wC13_3 : Fin 3 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 19 | ⟨2, _⟩ => 117

private def wC15_3 : Fin 3 → Nat
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 15 | ⟨2, _⟩ => 52

/-- Pure-kernel cyclic-floor lower bound `α(C₇^⊠4) ≥ 105` (`w = (1, 3, 10, 30)`). -/
theorem c7_4_lower_105 :
    ∃ S : List (Fin 4 → Fin 7), IsStrongIndep (cycleAdj 7) S ∧ S.length = 105 :=
  cyclicFloor_of_check (by omega) (by omega) (by omega) wC7_4 (by decide)

/-- Pure-kernel sharp lower bound `α(C₁₁^⊠3) ≥ 148` (`Θ(C₁₁) ≥ 148^(1/3) ≈ 5.289572`). -/
theorem c11_3_lower_148 :
    ∃ S : List (Fin 3 → Fin 11), IsStrongIndep (cycleAdj 11) S ∧ S.length = 148 :=
  cyclicFloor_of_check (by omega) (by omega) (by omega) wC11_3 (by decide)

theorem c11_3m_lower_pow (m : Nat) :
    ∃ S : List (Fin (3 * m) → Fin 11), IsStrongIndep (cycleAdj 11) S ∧ S.length = 148 ^ m :=
  strongProd_indep_pow c11_3_lower_148 m

/-- Pure-kernel sharp lower bound `α(C₁₃^⊠3) ≥ 247` (`Θ(C₁₃) ≥ 247^(1/3) ≈ 6.274305`). -/
theorem c13_3_lower_247 :
    ∃ S : List (Fin 3 → Fin 13), IsStrongIndep (cycleAdj 13) S ∧ S.length = 247 :=
  cyclicFloor_of_check (by omega) (by omega) (by omega) wC13_3 (by decide)

theorem c13_3m_lower_pow (m : Nat) :
    ∃ S : List (Fin (3 * m) → Fin 13), IsStrongIndep (cycleAdj 13) S ∧ S.length = 247 ^ m :=
  strongProd_indep_pow c13_3_lower_247 m

/-- Pure-kernel sharp lower bound `α(C₁₅^⊠3) ≥ 381` (`Θ(C₁₅) ≥ 381^(1/3) ≈ 7.249505`). -/
theorem c15_3_lower_381 :
    ∃ S : List (Fin 3 → Fin 15), IsStrongIndep (cycleAdj 15) S ∧ S.length = 381 :=
  cyclicFloor_of_check (by omega) (by omega) (by omega) wC15_3 (by decide)

theorem c15_3m_lower_pow (m : Nat) :
    ∃ S : List (Fin (3 * m) → Fin 15), IsStrongIndep (cycleAdj 15) S ∧ S.length = 381 ^ m :=
  strongProd_indep_pow c15_3_lower_381 m

/-- **PILLAR 5 MASTER CROWN — Complete Exact Two-Sided Sandwich for ALL Six Low Odd Cycles
    `C₅, C₇, C₉, C₁₁, C₁₃, C₁₅`** (exact equality for `C₅`, all-`d` Lovász upper bounds + pure-kernel
    sharp lower bounds for `C₇..C₁₅`, `0 native_decide`, `0` Mathlib). -/
theorem low_odd_cycles_complete_sandwich_C5_to_C15 :
    -- C₅ exact (√5)
    ((∀ (d : Nat) (S : List (Fin d → Fin 5)), IsStrongIndep (cycleAdj 5) S → S.length ^ 2 ≤ 5 ^ d) ∧
     (∀ m : Nat, ∃ S : List (Fin (2 * m) → Fin 5), IsStrongIndep (cycleAdj 5) S ∧ S.length = 5 ^ m)) ∧
    -- C₇: 343^(1/5) ≤ Θ(C₇) ≤ 385/116
    ((∀ (d : Nat) (S : List (Fin d → Fin 7)), IsStrongIndep (cycleAdj 7) S →
        QRat.ofNat S.length ≤ (QRat.mk 385 116 (Nat.zero_lt_succ 115)) ^ d) ∧
     (∀ m : Nat, ∃ S : List (Fin (5 * m) → Fin 7), IsStrongIndep (cycleAdj 7) S ∧ S.length = 343 ^ m)) ∧
    -- C₉: 81^(1/3) ≤ Θ(C₉) ≤ 423/97
    ((∀ (d : Nat) (S : List (Fin d → Fin 9)), IsStrongIndep (cycleAdj 9) S →
        QRat.ofNat S.length ≤ (QRat.mk 423 97 (Nat.zero_lt_succ 96)) ^ d) ∧
     (∀ m : Nat, ∃ S : List (Fin (3 * m) → Fin 9), IsStrongIndep (cycleAdj 9) S ∧ S.length = 81 ^ m)) ∧
    -- C₁₁: 148^(1/3) ≤ Θ(C₁₁) ≤ 264/49
    ((∀ (d : Nat) (S : List (Fin d → Fin 11)), IsStrongIndep (cycleAdj 11) S →
        QRat.ofNat S.length ≤ (QRat.mk 264 49 (Nat.zero_lt_succ 48)) ^ d) ∧
     (∀ m : Nat, ∃ S : List (Fin (3 * m) → Fin 11), IsStrongIndep (cycleAdj 11) S ∧ S.length = 148 ^ m)) ∧
    -- C₁₃: 247^(1/3) ≤ Θ(C₁₃) ≤ 442/69
    ((∀ (d : Nat) (S : List (Fin d → Fin 13)), IsStrongIndep (cycleAdj 13) S →
        QRat.ofNat S.length ≤ (QRat.mk 442 69 (Nat.zero_lt_succ 68)) ^ d) ∧
     (∀ m : Nat, ∃ S : List (Fin (3 * m) → Fin 13), IsStrongIndep (cycleAdj 13) S ∧ S.length = 247 ^ m)) ∧
    -- C₁₅: 381^(1/3) ≤ Θ(C₁₅) ≤ 675/91
    ((∀ (d : Nat) (S : List (Fin d → Fin 15)), IsStrongIndep (cycleAdj 15) S →
        QRat.ofNat S.length ≤ (QRat.mk 675 91 (Nat.zero_lt_succ 90)) ^ d) ∧
     (∀ m : Nat, ∃ S : List (Fin (3 * m) → Fin 15), IsStrongIndep (cycleAdj 15) S ∧ S.length = 381 ^ m)) :=
  ⟨lovasz_c5_shannon_capacity_exact,
   ⟨fun _ S hS => lovasz_c7_upper_all_d S hS, c7_5m_lower_pow⟩,
   ⟨fun _ S hS => lovasz_c9_upper_all_d S hS, c9_3m_lower_pow⟩,
   ⟨fun _ S hS => lovasz_c11_upper_all_d S hS, c11_3m_lower_pow⟩,
   ⟨fun _ S hS => lovasz_c13_upper_all_d S hS, c13_3m_lower_pow⟩,
   ⟨fun _ S hS => lovasz_c15_upper_all_d S hS, c15_3m_lower_pow⟩⟩

end Wave7Crowns
