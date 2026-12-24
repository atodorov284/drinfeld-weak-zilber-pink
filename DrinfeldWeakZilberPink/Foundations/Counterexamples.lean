module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Counterexamples to weak CIT without the hypotheses of `thm:weakCIT`

Self-contained concrete formalization of two examples of Section 7 of the manuscript
*Uniform Ax-Schanuel and weak Zilber-Pink for Drinfeld modules*
(`~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`):

* `prop:specialchar` (`specialChar_counterexample`, `specialChar_weakCIT_fails`): for the Drinfeld
  module `ψ_T(Z) = Z ^ q` of special characteristic, weak CIT fails for `U = V × V ⊆ ψ⁴`,
  `V = {xy = 1}`, with the Frobenius graphs `H_j` of `ψ_{T^j}`;
* `prop:allsubgroups` (`allSubgroups_counterexample`, `allSubgroups_no_finite_cover`): for `C⁴`
  (Carlitz) and `U = X × X`, `X = {v = u ^ (q + 1)}`, the non-special Frobenius graphs `H_j` show that
  special subgroups cannot be replaced by all algebraic subgroups.

Nothing here depends on `WeakZilberPink.Defs`. Points of `𝔾ₐ⁴` are functions `Fin 4 → K`, and the
finiteness statements quantify over arbitrary additive subgroups of `K⁴` (`AddSubgroup (Fin 4 → K)`),
which is stronger than quantifying over connected sub-modules or algebraic subgroups. Dimensions
are recorded through explicit parametrizations (`specialCurve_eq`, `parabolaCurve_eq`,
`graphMap_injective`) and infinitude (`specialCurve_infinite`, `parabolaCurve_infinite`). See
`goals/weak-zilber-pink/COUNTEREXAMPLES.md`.
-/

set_option autoImplicit false

namespace WeakZilberPink.Counterexamples

open Polynomial

section RootLemma

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, `z ^ N + u * z ^ M = c` is solvable whenever `M < N`. -/
theorem exists_pow_add_mul_pow_eq {N M : ℕ} (hMN : M < N) (u c : K) :
    ∃ z : K, z ^ N + u * z ^ M = c := by
  set f : K[X] := X ^ N + (C u * X ^ M - C c) with hf
  have hlow : (C u * X ^ M - C c : K[X]).degree < N := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le M u) (by exact_mod_cast hMN)
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (Nat.zero_lt_of_lt hMN))
  have hmon : f.Monic := monic_X_pow_add hlow
  have hdeg : f.natDegree = N := by
    rw [hf, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne')
  refine ⟨z, ?_⟩
  have := hz.eq_zero
  simp only [hf, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at this
  linear_combination this

/-- `z ^ A - z ^ B = c` is solvable for `A ≠ B`. -/
theorem exists_pow_sub_pow_eq {A B : ℕ} (hAB : A ≠ B) (c : K) :
    ∃ z : K, z ^ A - z ^ B = c := by
  rcases lt_or_gt_of_ne hAB with h | h
  · obtain ⟨z, hz⟩ := exists_pow_add_mul_pow_eq h (-1) (-c)
    exact ⟨z, by linear_combination -hz⟩
  · obtain ⟨z, hz⟩ := exists_pow_add_mul_pow_eq h (-1) c
    exact ⟨z, by linear_combination hz⟩

end RootLemma

section Generation

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- A subset `C` of the plane `K × K` whose differences generate `K × K` as an additive group.
Equivalently: every additive subgroup `S` with `C ⊆ c₀ + S` is everything. In particular `C` lies
in no coset of a proper (algebraic, or even abstract) subgroup of `𝔾ₐ²`. -/
def DifferencesGenerate (C : Set (K × K)) : Prop :=
  ∀ S : AddSubgroup (K × K), (∀ x ∈ C, ∀ y ∈ C, x - y ∈ S) → S = ⊤

/-- The hyperbola `V = {xy = 1}` of `prop:specialchar`. -/
def hyperbola (K : Type*) [Field K] : Set (K × K) := {z | z.1 * z.2 = 1}

/-- The curve `X = {v = u ^ (q + 1)}` of `prop:allsubgroups`. -/
def frobParabola (K : Type*) [Field K] (q : ℕ) : Set (K × K) := {z | z.2 = z.1 ^ (q + 1)}

/-- The differences of points of the hyperbola generate the plane. This is the statement that
`V` is not contained in a coset of a proper subgroup (manuscript: `V + (a,b) = V` would force
`bx² + abx + a = 0`). -/
theorem hyperbola_differencesGenerate : DifferencesGenerate (hyperbola K) := by
  intro S hS
  -- Step 1: every `(a, b)` with `a ≠ 0`, `b ≠ 0` is a difference of two points of `V`.
  have key : ∀ a b : K, a ≠ 0 → b ≠ 0 → ((a, b) : K × K) ∈ S := by
    intro a b ha hb
    obtain ⟨y, hy⟩ := exists_pow_add_mul_pow_eq (N := 2) (M := 1) (by norm_num) a (-(a / b))
    have hab : a / b ≠ 0 := div_ne_zero ha hb
    have hxy : (y + a) * y = -(a / b) := by linear_combination hy
    have hy0 : y ≠ 0 := by
      rintro rfl; apply hab; linear_combination hxy
    have hx0 : y + a ≠ 0 := by
      intro h; apply hab; rw [h, zero_mul] at hxy; linear_combination hxy
    have hmem := hS (y + a, (y + a)⁻¹) (mul_inv_cancel₀ hx0) (y, y⁻¹) (mul_inv_cancel₀ hy0)
    convert hmem using 1
    ext
    · simp
    · simp only [Prod.snd_sub]
      field_simp
      have : b * (y + a) * y = -a := by
        rw [mul_assoc, hxy]; field_simp
      linear_combination this
  -- Step 2: write an arbitrary vector as a sum of two such vectors.
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  classical
  obtain ⟨a₁, ha₁⟩ := Infinite.exists_notMem_finset ({0, a} : Finset K)
  obtain ⟨b₁, hb₁⟩ := Infinite.exists_notMem_finset ({0, b} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₁ hb₁
  have h1 := key a₁ b₁ ha₁.1 hb₁.1
  have h2 := key (a - a₁) (b - b₁) (sub_ne_zero.mpr (Ne.symm ha₁.2)) (sub_ne_zero.mpr (Ne.symm hb₁.2))
  convert S.add_mem h1 h2 using 1
  ext <;> simp

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The differences of points of `X = {v = u ^ (q + 1)}`, `q = p ^ r` with `r ≥ 1`, generate the
plane (manuscript, proof of `prop:allsubgroups`: `X` lies in no coset of a proper algebraic
subgroup of `𝔾ₐ²`). -/
theorem frobParabola_differencesGenerate {r : ℕ} (hr : 0 < r) :
    DifferencesGenerate (frobParabola K (p ^ r)) := by
  intro S hS
  set q := p ^ r with hq
  have hq1 : 1 < q := Nat.one_lt_pow hr.ne' (Fact.out : p.Prime).one_lt
  have hpt : ∀ s : K, ((s, s ^ (q + 1)) : K × K) ∈ frobParabola K q := fun s => rfl
  have h0 : ((0, 0) : K × K) ∈ frobParabola K q := by
    show (0 : K) = 0 ^ (q + 1); simp
  -- `(s, s ^ (q+1)) ∈ S`
  have hs : ∀ s : K, ((s, s ^ (q + 1)) : K × K) ∈ S := by
    intro s; simpa using hS _ (hpt s) _ h0
  -- `(0, t + t ^ q) ∈ S`, from `s = 1`
  have hvert : ∀ t : K, ((0, t + t ^ q) : K × K) ∈ S := by
    intro t
    have h := S.sub_mem (S.sub_mem (hs (1 + t)) (hs 1)) (hs t)
    convert h using 1
    ext
    · simp
    · simp only [Prod.snd_sub]
      have hfr : (1 + t) ^ q = 1 + t ^ q := by
        rw [hq, add_pow_char_pow, one_pow]
      rw [show (1 + t) ^ (q + 1) = (1 + t) ^ q * (1 + t) from pow_succ _ _, hfr]
      ring
  have hvert' : ∀ b : K, ((0, b) : K × K) ∈ S := by
    intro b
    obtain ⟨t, ht⟩ := exists_pow_add_mul_pow_eq (N := q) (M := 1) hq1 1 b
    have := hvert t
    rwa [show t + t ^ q = b by linear_combination ht] at this
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  convert S.add_mem (hs a) (hvert' (b - a ^ (q + 1))) using 1
  ext <;> simp

end Generation

section Graphs

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The additive polynomial map `𝔾ₐ² → 𝔾ₐ⁴`, `z ↦ (z₁, z₂, z₁ ^ (p ^ n), z₂ ^ (p ^ n))`. It is the
graph of the `p ^ n`-th power Frobenius on `𝔾ₐ²`. -/
def graphMap (n : ℕ) : K × K →+ (Fin 4 → K) where
  toFun z := ![z.1, z.2, z.1 ^ p ^ n, z.2 ^ p ^ n]
  map_zero' := by
    have : p ^ n ≠ 0 := pow_ne_zero n (Fact.out : p.Prime).ne_zero
    ext i; fin_cases i <;> simp [zero_pow this]
  map_add' z w := by
    ext i; fin_cases i <;> simp [add_pow_char_pow]

/-- The Frobenius graph `H = {y₃ = y₁ ^ (p ^ n), y₄ = y₂ ^ (p ^ n)} ⊆ 𝔾ₐ⁴`, an algebraic subgroup of
dimension `2` (it is the image of the injective additive polynomial map `graphMap K p n`). -/
def frobGraph (n : ℕ) : AddSubgroup (Fin 4 → K) := (graphMap K p n).range

variable {K p}

@[simp] theorem graphMap_apply (n : ℕ) (z : K × K) :
    graphMap K p n z = ![z.1, z.2, z.1 ^ p ^ n, z.2 ^ p ^ n] := rfl

theorem graphMap_injective (n : ℕ) : Function.Injective (graphMap K p n) := by
  intro z w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact Prod.ext h0 h1

/-- The defining equations of the Frobenius graph. -/
theorem mem_frobGraph_iff (n : ℕ) (y : Fin 4 → K) :
    y ∈ frobGraph K p n ↔ y 2 = y 0 ^ p ^ n ∧ y 3 = y 1 ^ p ^ n := by
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · rintro ⟨h2, h3⟩
    refine ⟨(y 0, y 1), ?_⟩
    ext i; fin_cases i <;> simp [h2, h3]

/-- Two distinct Frobenius graphs generate `𝔾ₐ⁴` (manuscript: `H_j ∩ H_{j'}` is finite, so
`H_j + H_{j'} = 𝔾ₐ⁴`). Proved here for abstract additive subgroups: every point is an explicit sum. -/
theorem frobGraph_sup_eq_top [IsAlgClosed K] {m n : ℕ} (hmn : m ≠ n) :
    frobGraph K p m ⊔ frobGraph K p n = ⊤ := by
  have hp : p ^ m ≠ p ^ n := fun h => hmn (Nat.pow_right_injective (Fact.out : p.Prime).two_le h)
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, ha⟩ := exists_pow_sub_pow_eq (K := K) hp (y 2 - y 0 ^ p ^ n)
  obtain ⟨b, hb⟩ := exists_pow_sub_pow_eq (K := K) hp (y 3 - y 1 ^ p ^ n)
  have hy : y = graphMap K p m (a, b) + graphMap K p n (y 0 - a, y 1 - b) := by
    ext i; fin_cases i
    · simp
    · simp
    · simp [sub_pow_char_pow]; linear_combination -ha
    · simp [sub_pow_char_pow]; linear_combination -hb
  rw [hy]
  exact AddSubgroup.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

/-- If the image of `C` under the Frobenius graph map lies in a coset `s + J` of an additive
subgroup and the differences of `C` generate the plane, then `J` contains the whole Frobenius
graph (manuscript: the subgroup generated by `X_j - x₀` is `H_j`). -/
theorem frobGraph_le_of_subset_coset {C : Set (K × K)} (hC : DifferencesGenerate C) (n : ℕ)
    (J : AddSubgroup (Fin 4 → K)) (s : Fin 4 → K) (h : ∀ c ∈ C, graphMap K p n c - s ∈ J) :
    frobGraph K p n ≤ J := by
  have htop : J.comap (graphMap K p n) = ⊤ := by
    refine hC _ (fun x hx y hy => ?_)
    rw [AddSubgroup.mem_comap, map_sub]
    simpa using J.sub_mem (h x hx) (h y hy)
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ J.comap (graphMap K p n) := htop ▸ AddSubgroup.mem_top z
  exact hz

/-- **Core of both counterexamples.** Let `C ⊆ 𝔾ₐ²` be a curve whose differences generate the plane
and let `e : ℕ → ℕ` be injective. There is no finite set `𝒥` of proper additive subgroups of `K⁴`
such that, for every `j ≥ 1`, the image of `C` in the Frobenius graph `H_{e j}` lies in a coset of
some member of `𝒥`. (Stated contrapositively: any such finite `𝒥` contains `⊤`.) The subgroups in
`𝒥` are arbitrary additive subgroups, so this covers connected sub-modules and algebraic subgroups. -/
theorem top_mem_of_finite_cover [IsAlgClosed K] {C : Set (K × K)} (hC : DifferencesGenerate C) (e : ℕ → ℕ)
    (he : Function.Injective e) (𝒥 : Set (AddSubgroup (Fin 4 → K))) (h𝒥 : 𝒥.Finite)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∃ J ∈ 𝒥, ∃ s : Fin 4 → K, ∀ c ∈ C, graphMap K p (e j) c - s ∈ J) :
    (⊤ : AddSubgroup (Fin 4 → K)) ∈ 𝒥 := by
  choose! F hF s hs using hcov
  obtain ⟨j, hj, j', hj', hne, heq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo (Set.Ici_infinite 1) (fun j hj => hF j hj) h𝒥
  have h1 := frobGraph_le_of_subset_coset hC (e j) (F j) (s j) (hs j hj)
  have h2 := frobGraph_le_of_subset_coset hC (e j') (F j') (s j') (hs j' hj')
  rw [← heq] at h2
  have htop : F j = ⊤ := by
    rw [eq_top_iff, ← frobGraph_sup_eq_top (K := K) (p := p) (he.ne hne)]
    exact sup_le h1 h2
  exact htop ▸ hF j hj

/-- The product surface `U = C × C ⊆ 𝔾ₐ⁴` (coordinates `(y₁, y₂)` and `(y₃, y₄)`). -/
def productSurface (C : Set (K × K)) : Set (Fin 4 → K) := {y | (y 0, y 1) ∈ C ∧ (y 2, y 3) ∈ C}

/-- If `C` is stable under the `p ^ n`-th power Frobenius, then `U ∩ H = graphMap '' C`: the
intersection of the product surface with the Frobenius graph is a copy of `C`. -/
theorem productSurface_inter_frobGraph {C : Set (K × K)} (n : ℕ)
    (hstab : ∀ c ∈ C, ((c.1 ^ p ^ n, c.2 ^ p ^ n) : K × K) ∈ C) :
    productSurface C ∩ (frobGraph K p n : Set (Fin 4 → K)) = graphMap K p n '' C := by
  ext y
  constructor
  · rintro ⟨⟨hy01, -⟩, hy⟩
    obtain ⟨h2, h3⟩ := (mem_frobGraph_iff n y).1 hy
    refine ⟨(y 0, y 1), hy01, ?_⟩
    ext i; fin_cases i <;> simp [h2, h3]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨by simpa using hc, by simpa using hstab c hc⟩, ⟨c, rfl⟩⟩

end Graphs

section SpecialCharacteristic

/-! ### `prop:specialchar`: weak CIT fails in special characteristic

`K` algebraically closed of characteristic `p`, `q = p ^ r` with `r ≥ 1`, `ψ` the Drinfeld module of
special characteristic with `ψ_T(Z) = Z ^ q`, acting coordinatewise on `G = ψ⁴ = 𝔾ₐ⁴`. The surface is
`U = V × V` with `V = {xy = 1}`, the subgroups are `H_j = {y₃ = y₁ ^ (q ^ j), y₄ = y₂ ^ (q ^ j)}`, the
graph of `ψ_{T^j}` on `ψ²`, and `U ∩ H_j = X_j = {(x, x⁻¹, x ^ (q ^ j), x ^ (-q ^ j))}`. -/

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The subgroup `H_j` of `prop:specialchar` (and of `prop:allsubgroups`), for `q = p ^ r`. -/
abbrev specialGraph (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (r j : ℕ) :
    AddSubgroup (Fin 4 → K) :=
  frobGraph K p (r * j)

/-- `H_j = {y₃ = y₁ ^ (q ^ j), y₄ = y₂ ^ (q ^ j)}` with `q = p ^ r`. -/
theorem mem_specialGraph_iff (r j : ℕ) (y : Fin 4 → K) :
    y ∈ specialGraph K p r j ↔ y 2 = y 0 ^ (p ^ r) ^ j ∧ y 3 = y 1 ^ (p ^ r) ^ j := by
  rw [← pow_mul]; exact mem_frobGraph_iff _ y

/-- `H_j` is a sub-`𝔽_q[T]`-module of `ψ⁴` for `ψ_T(Z) = Z ^ q`: it is an additive subgroup, stable
under `ψ_T` (coordinatewise `q`-th power) and under the scalars `c ∈ 𝔽_q` (the `c` with `c ^ q = c`).
It is connected, being the image of the injective additive polynomial map `graphMap` from `𝔾ₐ²`. -/
theorem specialGraph_isSubmodule (r j : ℕ) :
    (∀ y ∈ specialGraph K p r j, (fun i => y i ^ p ^ r) ∈ specialGraph K p r j) ∧
    (∀ c : K, c ^ p ^ r = c → ∀ y ∈ specialGraph K p r j, c • y ∈ specialGraph K p r j) := by
  constructor
  · intro y hy
    rw [mem_specialGraph_iff] at hy ⊢
    simp only [hy.1, hy.2, ← pow_mul]
    constructor <;> ring_nf
  · intro c hc y hy
    rw [mem_specialGraph_iff] at hy ⊢
    have hcj : ∀ k : ℕ, c ^ (p ^ r) ^ k = c := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hc]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hcj, hy.1, hy.2]
    exact ⟨trivial, trivial⟩

omit [Fact p.Prime] [CharP K p] in
/-- `ψ_{T^j}` maps `V = {xy = 1}` into itself, so `U = V × V` meets `H_j` in a copy of `V`. -/
theorem hyperbola_frob_stable (n : ℕ) :
    ∀ c ∈ hyperbola K, ((c.1 ^ p ^ n, c.2 ^ p ^ n) : K × K) ∈ hyperbola K := by
  intro c hc
  show c.1 ^ p ^ n * c.2 ^ p ^ n = 1
  rw [← mul_pow, show c.1 * c.2 = 1 from hc, one_pow]

/-- The surface `U = V × V = {y₁y₂ = 1, y₃y₄ = 1}` of `prop:specialchar`. -/
abbrev hyperbolaSurface (K : Type*) [Field K] : Set (Fin 4 → K) := productSurface (hyperbola K)

/-- The intersection `U ∩ H_j` (the atypical curve `X_j` of `prop:specialchar`). -/
abbrev specialCurve (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (r j : ℕ) :
    Set (Fin 4 → K) :=
  hyperbolaSurface K ∩ (specialGraph K p r j : Set (Fin 4 → K))

/-- Explicit computation: `U ∩ H_j = {(x, x⁻¹, x ^ (q ^ j), (x⁻¹) ^ (q ^ j)) : x ≠ 0}`. So the
intersection is the image of the injective morphism `𝔾ₘ → 𝔾ₐ⁴`, a curve, while
`dim U + dim H_j - 4 = 2 + 2 - 4 = 0`; its atypicality is `1`. -/
theorem specialCurve_eq (r j : ℕ) :
    specialCurve K p r j =
      {y | ∃ x : K, x ≠ 0 ∧ y = ![x, x⁻¹, x ^ (p ^ r) ^ j, x⁻¹ ^ (p ^ r) ^ j]} := by
  rw [specialCurve, hyperbolaSurface, specialGraph,
    productSurface_inter_frobGraph _ (hyperbola_frob_stable _)]
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hc' : c.1 * c.2 = 1 := hc
    have h1 : c.1 ≠ 0 := left_ne_zero_of_mul_eq_one hc'
    have h2 : c.2 = c.1⁻¹ := eq_inv_of_mul_eq_one_right hc'
    refine ⟨c.1, h1, ?_⟩
    simp [h2, ← pow_mul]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x, x⁻¹), mul_inv_cancel₀ hx, ?_⟩
    simp [← pow_mul]

/-- `X_j = U ∩ H_j` is infinite, hence of dimension `≥ 1 > 0`, the expected dimension. -/
theorem specialCurve_infinite [Infinite K] (r j : ℕ) : (specialCurve K p r j).Infinite := by
  rw [specialCurve_eq]
  have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
  refine Set.Infinite.mono ?_ (hinf.image (f := fun x : K => ![x, x⁻¹, x ^ (p ^ r) ^ j,
    x⁻¹ ^ (p ^ r) ^ j]) ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro x _ y _ h
    simpa using congrFun h 0

/-- **`prop:specialchar`.** For `ψ_T(Z) = Z ^ q` over an algebraically closed field of
characteristic `p`, and `U = V × V` with `V = {xy = 1}`, there is no finite set `𝒥` of proper
subgroups of `ψ⁴` such that each atypical curve `X_j = U ∩ H_j` (`j ≥ 1`) lies in a coset of a member
of `𝒥`. Contrapositive form: every such finite `𝒥` contains `⊤`. Here `𝒥` may consist of arbitrary
additive subgroups, in particular of connected sub-`𝔽_q[T]`-modules. -/
theorem specialChar_weakCIT_fails [IsAlgClosed K] {r : ℕ} (hr : 0 < r)
    (𝒥 : Set (AddSubgroup (Fin 4 → K))) (h𝒥 : 𝒥.Finite)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∃ J ∈ 𝒥, ∃ s : Fin 4 → K, ∀ x ∈ specialCurve K p r j, x - s ∈ J) :
    (⊤ : AddSubgroup (Fin 4 → K)) ∈ 𝒥 := by
  refine top_mem_of_finite_cover (p := p) hyperbola_differencesGenerate (fun j => r * j)
    (fun a b h => Nat.eq_of_mul_eq_mul_left hr h) 𝒥 h𝒥 (fun j hj => ?_)
  obtain ⟨J, hJ, s, hs⟩ := hcov j hj
  refine ⟨J, hJ, s, fun c hc => hs _ ?_⟩
  rw [specialCurve, hyperbolaSurface, specialGraph,
    productSurface_inter_frobGraph _ (hyperbola_frob_stable _)]
  exact ⟨c, hc, rfl⟩

/-- Variant with an explicit finite family: no finite list of proper additive subgroups `J₁, …, J_k`
of `K⁴` accounts for all the curves `X_j`. -/
theorem specialChar_weakCIT_fails' [IsAlgClosed K] {r : ℕ} (hr : 0 < r) {ι : Type*} [Finite ι]
    (J : ι → AddSubgroup (Fin 4 → K)) (hJ : ∀ i, J i ≠ ⊤) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ i, ∀ s : Fin 4 → K, ¬ ∀ x ∈ specialCurve K p r j, x - s ∈ J i := by
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := specialChar_weakCIT_fails (K := K) (p := p) hr (Set.range J)
    (Set.finite_range J) (fun j hj => by
      obtain ⟨i, s, hs⟩ := h j hj
      exact ⟨J i, ⟨i, rfl⟩, s, hs⟩)
  exact hJ i hi

end SpecialCharacteristic

section AllSubgroups

/-! ### `prop:allsubgroups`: all algebraic subgroups are too many

`G = C⁴` for the Carlitz module `C_T(u) = θu + u ^ q` over an algebraically closed field `K` of
characteristic `p` containing an element `θ` transcendental over `𝔽_p`. The surface is `U = X × X`
with `X = {v = u ^ (q + 1)}`, the subgroups are `H_j = {u' = u ^ (q ^ j), v' = v ^ (q ^ j)}`, and
`U ∩ H_j = {(s, s ^ (q + 1), s ^ (q ^ j), s ^ ((q + 1) q ^ j))}`. -/

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
/-- Frobenius powers map `X = {v = u ^ (q + 1)}` into itself. -/
theorem frobParabola_frob_stable (q n : ℕ) :
    ∀ c ∈ frobParabola K q, ((c.1 ^ p ^ n, c.2 ^ p ^ n) : K × K) ∈ frobParabola K q := by
  intro c hc
  show c.2 ^ p ^ n = (c.1 ^ p ^ n) ^ (q + 1)
  rw [show c.2 = c.1 ^ (q + 1) from hc, ← pow_mul, ← pow_mul, mul_comm]

/-- The surface `U = X × X` of `prop:allsubgroups`. -/
abbrev parabolaSurface (K : Type*) [Field K] (q : ℕ) : Set (Fin 4 → K) :=
  productSurface (frobParabola K q)

/-- The intersection `U ∩ H_j` of `prop:allsubgroups`, for `q = p ^ r`. -/
abbrev parabolaCurve (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (r j : ℕ) :
    Set (Fin 4 → K) :=
  parabolaSurface K (p ^ r) ∩ (specialGraph K p r j : Set (Fin 4 → K))

/-- Explicit computation: `U ∩ H_j = {(s, s ^ (q + 1), s ^ (q ^ j), s ^ ((q + 1) q ^ j)) : s ∈ K}`,
the image of the injective morphism `𝔾ₐ → 𝔾ₐ⁴`, a curve, where dimension `2 + 2 - 4 = 0` is
expected; its atypicality is `1`. -/
theorem parabolaCurve_eq (r j : ℕ) :
    parabolaCurve K p r j =
      {y | ∃ s : K, y = ![s, s ^ (p ^ r + 1), s ^ (p ^ r) ^ j, s ^ ((p ^ r + 1) * (p ^ r) ^ j)]} := by
  rw [parabolaCurve, parabolaSurface, specialGraph,
    productSurface_inter_frobGraph _ (frobParabola_frob_stable _ _)]
  ext y
  constructor
  · rintro ⟨c, hc, rfl⟩
    have h2 : c.2 = c.1 ^ (p ^ r + 1) := hc
    refine ⟨c.1, ?_⟩
    simp [h2, ← pow_mul]
  · rintro ⟨x, rfl⟩
    refine ⟨(x, x ^ (p ^ r + 1)), rfl, ?_⟩
    simp [← pow_mul]

/-- `U ∩ H_j` is infinite, hence of dimension `≥ 1 > 0`, the expected dimension. -/
theorem parabolaCurve_infinite [Infinite K] (r j : ℕ) : (parabolaCurve K p r j).Infinite := by
  rw [parabolaCurve_eq]
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun s : K =>
    ![s, s ^ (p ^ r + 1), s ^ (p ^ r) ^ j, s ^ ((p ^ r + 1) * (p ^ r) ^ j)]) ?_)
  · rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  · intro x y h
    simpa using congrFun h 0

/-- **`prop:allsubgroups`, finiteness part.** There is no finite set of proper (algebraic, or even
abstract additive) subgroups of `𝔾ₐ⁴` such that each atypical curve `U ∩ H_j`, `j ≥ 1`, lies in a
coset of one of them. Contrapositive form: every such finite `𝒥` contains `⊤`. -/
theorem allSubgroups_no_finite_cover [IsAlgClosed K] {r : ℕ} (hr : 0 < r)
    (𝒥 : Set (AddSubgroup (Fin 4 → K))) (h𝒥 : 𝒥.Finite)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∃ J ∈ 𝒥, ∃ s : Fin 4 → K, ∀ x ∈ parabolaCurve K p r j, x - s ∈ J) :
    (⊤ : AddSubgroup (Fin 4 → K)) ∈ 𝒥 := by
  refine top_mem_of_finite_cover (p := p) (frobParabola_differencesGenerate hr) (fun j => r * j)
    (fun a b h => Nat.eq_of_mul_eq_mul_left hr h) 𝒥 h𝒥 (fun j hj => ?_)
  obtain ⟨J, hJ, s, hs⟩ := hcov j hj
  refine ⟨J, hJ, s, fun c hc => hs _ ?_⟩
  rw [parabolaCurve, parabolaSurface, specialGraph,
    productSurface_inter_frobGraph _ (frobParabola_frob_stable _ _)]
  exact ⟨c, hc, rfl⟩

/-- `X = {v = u ^ (q + 1)}` lies in no coset of a proper subgroup of `𝔾ₐ²`. -/
theorem frobParabola_not_subset_coset [IsAlgClosed K] {r : ℕ} (hr : 0 < r)
    (S : AddSubgroup (K × K)) (hS : S ≠ ⊤) (s : K × K) :
    ¬ ∀ x ∈ frobParabola K (p ^ r), x - s ∈ S := by
  intro h
  exact hS (frobParabola_differencesGenerate (p := p) hr S (fun x hx y hy => by
    simpa using S.sub_mem (h x hx) (h y hy)))

omit [CharP K p] in
/-- An element `θ` transcendental over `𝔽_p` lies in no finite field: `θ ^ (p ^ n) ≠ θ` for `n ≥ 1`. -/
theorem pow_char_pow_ne_self_of_transcendental [Algebra (ZMod p) K] {θ : K}
    (hθ : Transcendental (ZMod p) θ) {n : ℕ} (hn : n ≠ 0) : θ ^ p ^ n ≠ θ := by
  intro h
  apply hθ
  refine ⟨X ^ p ^ n - X, X_pow_sub_X_ne_zero (Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt), ?_⟩
  simp [h]

/-- **`prop:allsubgroups`, non-speciality part.** If `θ ^ (q ^ j) ≠ θ` (for instance if `θ` is
transcendental over `𝔽_p`, by `pow_char_pow_ne_self_of_transcendental`), then `H_j` is not stable
under the Carlitz action `C_T(u) = θu + u ^ q` on `C⁴`, so `H_j` is not a sub-`𝔽_q[T]`-module of `C⁴`.
Since all `m_i = 1` for `C⁴`, its special subgroups are the connected sub-modules
(`prop:submodules`(c)), so `H_j` is not special. The witness is `y = (1, 0, 1, 0)`. -/
theorem specialGraph_not_carlitz_stable (θ : K) (r j : ℕ) (hθ : θ ^ (p ^ r) ^ j ≠ θ) :
    ((![1, 0, 1, 0] : Fin 4 → K) ∈ specialGraph K p r j) ∧
    (fun i => θ * (![1, 0, 1, 0] : Fin 4 → K) i + (![1, 0, 1, 0] : Fin 4 → K) i ^ p ^ r) ∉
      specialGraph K p r j := by
  have hq : p ^ r ≠ 0 := pow_ne_zero r (Fact.out : p.Prime).ne_zero
  refine ⟨by rw [mem_specialGraph_iff]; simp [zero_pow (pow_ne_zero j hq)], ?_⟩
  rw [mem_specialGraph_iff]
  rintro ⟨h2, -⟩
  apply hθ
  simp only [Matrix.cons_val, one_pow, mul_one] at h2
  have hfr : (θ + 1) ^ (p ^ r) ^ j = θ ^ (p ^ r) ^ j + 1 := by
    rw [← pow_mul, add_pow_char_pow, one_pow]
  linear_combination -h2 - hfr

end AllSubgroups

section Summary

variable {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **`prop:specialchar`, bundled.** For `q = p ^ r`, `r ≥ 1`, and every `j ≥ 1`:
`H_j` is a sub-`𝔽_q[T]`-module of `ψ⁴` (`ψ_T = Z ^ q`), `U ∩ H_j` is the explicit infinite curve `X_j`,
and no finite family of proper additive subgroups accounts for all the `X_j` up to translation. -/
theorem specialChar_counterexample {r : ℕ} (hr : 0 < r) :
    (∀ j : ℕ,
      ((∀ y ∈ specialGraph K p r j, (fun i => y i ^ p ^ r) ∈ specialGraph K p r j) ∧
        (∀ c : K, c ^ p ^ r = c → ∀ y ∈ specialGraph K p r j, c • y ∈ specialGraph K p r j)) ∧
      specialCurve K p r j =
        {y | ∃ x : K, x ≠ 0 ∧ y = ![x, x⁻¹, x ^ (p ^ r) ^ j, x⁻¹ ^ (p ^ r) ^ j]} ∧
      (specialCurve K p r j).Infinite) ∧
    ∀ 𝒥 : Set (AddSubgroup (Fin 4 → K)), 𝒥.Finite → (⊤ : AddSubgroup (Fin 4 → K)) ∉ 𝒥 →
      ∃ j : ℕ, 1 ≤ j ∧ ∀ J ∈ 𝒥, ∀ s : Fin 4 → K, ¬ ∀ x ∈ specialCurve K p r j, x - s ∈ J := by
  refine ⟨fun j => ⟨specialGraph_isSubmodule r j, specialCurve_eq r j, specialCurve_infinite r j⟩,
    fun 𝒥 h𝒥 htop => ?_⟩
  by_contra h
  push Not at h
  exact htop (specialChar_weakCIT_fails hr 𝒥 h𝒥 h)

/-- **`prop:allsubgroups`, bundled.** For `q = p ^ r`, `r ≥ 1`: `X = {v = u ^ (q + 1)}` lies in no
coset of a proper subgroup of `𝔾ₐ²`; for every `j`, `U ∩ H_j` is the explicit infinite curve; no
finite family of proper additive subgroups of `𝔾ₐ⁴` accounts for all `U ∩ H_j` up to translation;
and if `θ` is transcendental over `𝔽_p`, no `H_j` with `j ≥ 1` is stable under the Carlitz action. -/
theorem allSubgroups_counterexample [Algebra (ZMod p) K] {r : ℕ} (hr : 0 < r) (θ : K)
    (hθ : Transcendental (ZMod p) θ) :
    (∀ S : AddSubgroup (K × K), S ≠ ⊤ → ∀ s : K × K,
      ¬ ∀ x ∈ frobParabola K (p ^ r), x - s ∈ S) ∧
    (∀ j : ℕ, parabolaCurve K p r j =
        {y | ∃ s : K, y = ![s, s ^ (p ^ r + 1), s ^ (p ^ r) ^ j, s ^ ((p ^ r + 1) * (p ^ r) ^ j)]} ∧
      (parabolaCurve K p r j).Infinite) ∧
    (∀ 𝒥 : Set (AddSubgroup (Fin 4 → K)), 𝒥.Finite → (⊤ : AddSubgroup (Fin 4 → K)) ∉ 𝒥 →
      ∃ j : ℕ, 1 ≤ j ∧ ∀ J ∈ 𝒥, ∀ s : Fin 4 → K, ¬ ∀ x ∈ parabolaCurve K p r j, x - s ∈ J) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ y ∈ specialGraph K p r j,
      (fun i => θ * y i + y i ^ p ^ r) ∉ specialGraph K p r j) := by
  refine ⟨fun S hS s => frobParabola_not_subset_coset hr S hS s,
    fun j => ⟨parabolaCurve_eq r j, parabolaCurve_infinite r j⟩, fun 𝒥 h𝒥 htop => ?_,
    fun j hj => ?_⟩
  · by_contra h
    push Not at h
    exact htop (allSubgroups_no_finite_cover hr 𝒥 h𝒥 h)
  · have hne : θ ^ (p ^ r) ^ j ≠ θ := by
      rw [← pow_mul]
      exact pow_char_pow_ne_self_of_transcendental hθ (Nat.mul_ne_zero hr.ne' (by omega))
    exact ⟨_, (specialGraph_not_carlitz_stable θ r j hne).1,
      (specialGraph_not_carlitz_stable θ r j hne).2⟩

end Summary

end WeakZilberPink.Counterexamples
