module

public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Skew.Basic
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Statement
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Bridge.Normalization

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Interfaces between the layers (task S1)

Goal document `goals/carlitz-ax-schanuel/README.md`, §4.

* `RankCondition F ℬ` (L1 ⟂ L2): ms Thm `criterion` (2).
* `FieldData` (L1 ⟂ L3): ms (facts) plus the tail property.
* `forward_criterion` (L1.8) now lives in `Core/Forward.lean`, `carlitz_rankCondition` (L2.R6)
  in `Arithmetic/RankCondition.lean` and Theorem A (L4.1) in `Main.lean` (import-cycle fix).
* `fieldData_of_prime` (L3.7) and `free_of_linearIndependent` (L4.0).

**Freeness convention.** In the abstract setting, evaluating a row identity on the inputs only
shows that `(c·u)^{p^a}` lies in `⋂_b L^{p^b} = C`. So freeness means "`c·u` is not a constant"
rather than "`c·u ≠ 0`". In a formal family the two agree because `c·u` lies in the maximal ideal
(L4.0).
-/

namespace CarlitzAxSchanuel

open SkewSeries

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The image of a skew series in `K((τ))`. -/
noncomputable abbrev ι : SkewSeries K p →+* SkewLaurent K p := toLaurent

/-- **RankCondition** (ms Thm `criterion` (2)). `F` is the `m × n` output operator matrix, and `ℬ` a
set of constant rows. Whenever polynomial matrices `P` (`s × n`) and `Q` (`s × m`) give
`D`-independent rows `[P Q]`, but `P + Q F` has `D`-dependent rows, the left `D`-span of the rows
of `P + Q F` contains a member of `ℬ`. -/
def RankCondition {n m : ℕ} (F : Matrix (Fin m) (Fin n) (SkewSeries K p)) (ℬ : Set (Fin n → K)) :
    Prop :=
  ∀ (s : ℕ) (P : Matrix (Fin s) (Fin n) (SkewSeries K p)) (Q : Matrix (Fin s) (Fin m) (SkewSeries K p)),
    (∀ i j, (P i j).IsPoly) → (∀ i j, (Q i j).IsPoly) →
    LinearIndependent (SkewLaurent K p)
      (fun i : Fin s => Sum.elim (fun j => ι (P i j)) (fun j => ι (Q i j))) →
    ¬ LinearIndependent (SkewLaurent K p) (fun i : Fin s => fun j => ι ((P + Q * F) i j)) →
    ∃ c ∈ ℬ, (fun j => ι (const (c j))) ∈
      Submodule.span (SkewLaurent K p) (Set.range (fun i : Fin s => fun j => ι ((P + Q * F) i j)))

/-- **FieldData** (ms (facts) plus the tail property). A field `L ⊇ K` of characteristic `p` with
inputs `u`, outputs `Fu`, and a target dimension `h`:
* `pdeg`: `[L : L^p] = p^{h'}` for some `h' ≥ h`;
* `pinf`: `⋂_b L^{p^b} = K`;
* `gen`: `L = L^p(u, Fu)`;
* `compat`: for every output `j` and level `b`, `Fu j − Σᵢ Σ_{t<b} (F j i)_t uᵢ^{p^t}` is a
  `p^b`-th power. -/
structure FieldData {n m : ℕ} (F : Matrix (Fin m) (Fin n) (SkewSeries K p))
    (L : Type*) [Field L] [Algebra K L] [CharP L p] (u : Fin n → L) (Fu : Fin m → L) (h : ℕ) :
    Prop where
  pdeg : ∃ h' ≥ h, Module.finrank (frobenius L p).fieldRange L = p ^ h'
  pinf : ∀ y : L, (∀ b : ℕ, ∃ z : L, y = z ^ (p ^ b)) → y ∈ Set.range (algebraMap K L)
  gen : ∀ y : L, y ∈ Subfield.closure
    (((frobenius L p).fieldRange : Set L) ∪ Set.range u ∪ Set.range Fu)
  compat : ∀ (j : Fin m) (b : ℕ), ∃ z : L,
    Fu j - ∑ i, ∑ t ∈ Finset.range b, algebraMap K L ((F j i).coeff t) * u i ^ (p ^ t) = z ^ (p ^ b)

section Carlitz

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The Carlitz operator `𝓔 = Σ_a D_a⁻¹ τ^{fa}` as a skew series: its `τ^t` coefficient is
`expCoeff (p^t)`, which is `D_a⁻¹` when `p^t = q^a` and zero otherwise. -/
noncomputable def carlitzOp (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (p : ℕ) :
    SkewSeries K p :=
  ⟨fun t => algebraMap (RatFunc Fq) K (expCoeff Fq (p ^ t))⟩

/-- The diagonal operator matrix `diag(𝓔, …, 𝓔)`. -/
noncomputable def carlitzMatrix (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (p : ℕ) (n : ℕ) :
    Matrix (Fin n) (Fin n) (SkewSeries K p) :=
  Matrix.diagonal (fun _ => carlitzOp (Fq := Fq) K p)

/-- The exceptional rows for Carlitz: nonzero rows with entries in the image of `k`. -/
def kRows (K : Type*) [Field K] [Algebra (RatFunc Fq) K] (n : ℕ) : Set (Fin n → K) :=
  {c | c ≠ 0 ∧ ∀ i, c i ∈ Set.range (algebraMap (RatFunc Fq) K)}

variable {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C] [CharP C p]

/-- Helper for L3.7: reindexing `t ↦ f·a` between the sums over `p`-powers and `q`-powers. -/
theorem sum_reindex {R : Type*} [CommRing R] (p q f b : ℕ) (hp : 2 ≤ p) (hq : q = p ^ f) (hf : 1 ≤ f)
    (e d : ℕ → R) (he0 : ∀ t, (∀ a, t ≠ f * a) → e t = 0) (he : ∀ a, e (f * a) = d a) (y : R) :
    ∑ t ∈ Finset.range b, e t * y ^ (p ^ t) =
      ∑ a ∈ (Finset.range (b + 1)).filter (fun a => q ^ a < p ^ b), d a * y ^ (q ^ a) := by
  classical
  have hpow : ∀ a, q ^ a = p ^ (f * a) := fun a => by rw [hq, ← pow_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => f * a) ?_ ?_ ?_ ?_
  · intro a ha _
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_range]
    have := ha.2
    rw [hpow, Nat.pow_lt_pow_iff_right (by omega)] at this
    exact this
  · intro a _ _ a' _ _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · intro t ht hne
    rw [Finset.mem_range] at ht
    by_cases h : ∃ a, t = f * a
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, ?_, ?_, ha.symm⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        have hb : f * a < b := by omega
        refine ⟨by nlinarith, ?_⟩
        rw [hpow, Nat.pow_lt_pow_iff_right (by omega)]
        exact hb
      · intro h0
        apply hne
        rw [ha, he, ← hpow, h0]
    · exfalso; apply hne
      rw [he0 t (fun a ha => h ⟨a, ha⟩), zero_mul]
  · intro a ha _
    rw [he, hpow]

open CarlitzAxSchanuel

/-- **L3.7. FieldData for a formal family** `Frac(C⟦X⟧/𝔭)`, with target dimension any
`h ≤ dim S`. -/
theorem fieldData_of_prime (hp : p = ringChar Fq) {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C))
    [𝔭.IsPrime] [CharP (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)) p]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) C ⧸ 𝔭)) :
    FieldData (carlitzMatrix (Fq := Fq) C p n) (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))
      (fun i => graph (Fq := Fq) 𝔭 (Sum.inl i)) (fun i => graph (Fq := Fq) 𝔭 (Sum.inr i)) h := by
  haveI : IsDomain (MvPowerSeries (Fin n) C ⧸ 𝔭) := Ideal.Quotient.isDomain 𝔭
  obtain ⟨h0, hh0⟩ := Bridge.exists_ringKrullDim_eq_nat 𝔭
  have hle : h ≤ h0 := by
    rw [hh0] at hh
    exact_mod_cast hh
  obtain ⟨φ, hinj, hfin⟩ := Bridge.exists_finite_injective_of_dim 𝔭 h0 hh0
  refine ⟨⟨h0, hle, Bridge.finrank_frobenius_of_finite p φ hinj hfin⟩, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, hc⟩ := Bridge.mem_range_of_forall_pow_of_finite p φ hinj hfin y hy
    exact ⟨c, hc.symm⟩
  · intro y
    obtain ⟨a, b, hb, hy⟩ := IsFractionRing.div_surjective (A := MvPowerSeries (Fin n) C ⧸ 𝔭) y
    have key : ∀ s : MvPowerSeries (Fin n) C ⧸ 𝔭,
        algebraMap _ (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)) s ∈ Subfield.closure
          (((frobenius (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)) p).fieldRange : Set _) ∪
            Set.range (fun i => graph (Fq := Fq) 𝔭 (Sum.inl i)) ∪
            Set.range (fun i => graph (Fq := Fq) 𝔭 (Sum.inr i))) := by
      intro s
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨g, hg⟩ := Bridge.exists_frobenius_decomposition p f
      rw [hg, map_sum, map_sum]
      refine Subfield.sum_mem _ fun ε _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, Bridge.monomial_eq_prod_X p ε]
      refine Subfield.mul_mem _ ?_ ?_
      · rw [map_prod, map_prod]
        simp only [map_pow]
        refine Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ ?_ _
        exact Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Subfield.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    rw [← hy]
    exact Subfield.div_mem _ (key a) (key b)
  · intro j b
    haveI hcharFq : CharP Fq p := hp ▸ ringChar.charP Fq
    obtain ⟨f, hprime, hcard⟩ := FiniteField.card Fq p
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hf1 : 1 ≤ (f : ℕ) := f.pos
    have hq2 : 2 ≤ Fintype.card Fq := by rw [hcard]; exact le_trans hp2 (Nat.le_self_pow (by omega) p)
    obtain ⟨g, hg⟩ := Bridge.expX_sub_trunc_eq_pow (C := C) (Fq := Fq) p j b
    let ρ : MvPowerSeries (Fin n) C →+* FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭) :=
      (algebraMap (MvPowerSeries (Fin n) C ⧸ 𝔭) (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))).comp
        (Ideal.Quotient.mk 𝔭)
    have hρC : ∀ c : C, ρ (algebraMap C (MvPowerSeries (Fin n) C) c) =
        algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)) c := by
      intro c
      simp only [ρ, RingHom.comp_apply]
      rw [Ideal.Quotient.mk_algebraMap, ← IsScalarTower.algebraMap_apply]
    have hρX : ρ (MvPowerSeries.X j) = graph (Fq := Fq) 𝔭 (Sum.inl j) := rfl
    have hρE : ρ (expX (Fq := Fq) j) = graph (Fq := Fq) 𝔭 (Sum.inr j) := rfl
    refine ⟨ρ g, ?_⟩
    have h1 := congrArg ρ hg
    rw [map_sub, map_sum, map_pow] at h1
    simp only [map_mul, hρC, map_pow, hρX, hρE] at h1
    rw [← h1]
    congr 1
    have hq : Fintype.card Fq = p ^ (f : ℕ) := hcard
    -- the inner double sum collapses to the single diagonal sum
    have hcol : ∑ i, ∑ t ∈ Finset.range b, algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))
        (((carlitzMatrix (Fq := Fq) C p n) j i).coeff t) *
          (graph (Fq := Fq) 𝔭 (Sum.inl i)) ^ (p ^ t) =
        ∑ t ∈ Finset.range b, algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))
          (algebraMap (RatFunc Fq) C (expCoeff Fq (p ^ t))) *
            (graph (Fq := Fq) 𝔭 (Sum.inl j)) ^ (p ^ t) := by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun t _ => ?_
        have : (carlitzMatrix (Fq := Fq) C p n) j j = carlitzOp (Fq := Fq) C p :=
          Matrix.diagonal_apply_eq _ _
        rw [this]
        rfl
      · intro i _ hij
        refine Finset.sum_eq_zero fun t _ => ?_
        simp [carlitzMatrix, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hcol]
    have hex : ∀ t : ℕ, (∃ a, p ^ t = Fintype.card Fq ^ a) ↔ ∃ a, t = (f : ℕ) * a := by
      intro t
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rw [hq, ← pow_mul] at ha
        exact Nat.pow_right_injective hp2 ha
      · rintro ⟨a, rfl⟩
        exact ⟨a, by rw [hq, ← pow_mul]⟩
    refine sum_reindex p (Fintype.card Fq) f b hp2 hq hf1
      (fun t => algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))
        (algebraMap (RatFunc Fq) C (expCoeff Fq (p ^ t))))
      (fun a => algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))
        (algebraMap (RatFunc Fq) C (Dk Fq a)⁻¹)) ?_ ?_ _
    · intro t ht
      have : ¬ ∃ a, p ^ t = Fintype.card Fq ^ a := by
        rw [hex]; rintro ⟨a, ha⟩; exact ht a ha
      simp [expCoeff, this]
    · intro a
      have hh : ∃ a', p ^ ((f : ℕ) * a) = Fintype.card Fq ^ a' := ⟨a, by rw [hq, ← pow_mul]⟩
      have hfind : Nat.find hh = a := by
        generalize hk : Nat.find hh = k
        have hspec : p ^ ((f : ℕ) * a) = Fintype.card Fq ^ k := hk ▸ Nat.find_spec hh
        rw [hq, ← pow_mul] at hspec
        have h2 := Nat.pow_right_injective hp2 hspec
        exact (Nat.eq_of_mul_eq_mul_left hf1 h2).symm
      simp [expCoeff, hh, hfind]


/-- Helper for L4.0: in a multivariate power series ring over a field, the kernel of the
constant-coefficient map is the maximal ideal. -/
private lemma ker_constantCoeff_eq_maximalIdeal (C : Type*) [Field C] {n : ℕ} :
    RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := C)) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) C) := by
  ext f
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]
  constructor
  · intro h u
    rw [h] at u
    exact not_isUnit_zero u
  · intro h
    by_contra hc
    exact h (isUnit_iff_ne_zero.mpr hc)

/-- Helper for L4.0: every element of a prime ideal of a multivariate power series ring over a
field has zero constant coefficient. -/
private lemma constantCoeff_eq_zero_of_mem_prime {C : Type*} [Field C] {n : ℕ}
    {𝔭 : Ideal (MvPowerSeries (Fin n) C)} [𝔭.IsPrime]
    {f : MvPowerSeries (Fin n) C} (hf : f ∈ 𝔭) : MvPowerSeries.constantCoeff f = 0 := by
  have hle : 𝔭 ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) C) :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top (inferInstance : 𝔭.IsPrime))
  have hf' : f ∈ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := C)) := by
    rw [ker_constantCoeff_eq_maximalIdeal]
    exact hle hf
  exact RingHom.mem_ker.mp hf'

/-- **L4.0. Freeness in a formal family.** `k`-independent inputs give non-constant
`k`-combinations (they lie in the maximal ideal). -/
theorem free_of_linearIndependent {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    (hx : LinearIndependent (RatFunc Fq) (x 𝔭)) :
    ∀ c ∈ kRows (Fq := Fq) C n,
      ∑ i, algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭)) (c i) *
          graph (Fq := Fq) 𝔭 (Sum.inl i) ∉
        Set.range (algebraMap C (FractionRing (MvPowerSeries (Fin n) C ⧸ 𝔭))) := by
  classical
  intro c hc hmem
  let R := MvPowerSeries (Fin n) C
  let S := R ⧸ 𝔭
  let K := FractionRing S
  obtain ⟨hc0, hsum0⟩ := hmem
  have hsum : (∑ i, algebraMap C K (c i) *
      graph (Fq := Fq) 𝔭 (Sum.inl i)) = algebraMap C K hc0 := hsum0.symm
  -- choose d with c i = algebraMap k C (d i)
  have hd : ∀ i, ∃ d : RatFunc Fq, c i = algebraMap (RatFunc Fq) C d := by
    intro i
    obtain ⟨y, hy⟩ := Set.mem_range.mp (hc.2 i)
    exact ⟨y, hy.symm⟩
  choose d hd using hd
  -- descend equality to S
  have hsumS : ∑ i, algebraMap C S (c i) * x 𝔭 i = algebraMap C S hc0 := by
    apply IsFractionRing.injective S K
    have h1 : algebraMap S K (∑ i, algebraMap C S (c i) * x 𝔭 i) =
        ∑ i, algebraMap C K (c i) * graph (Fq := Fq) 𝔭 (Sum.inl i) := by
      simp only [map_sum, map_mul, graph]
      rfl
    have h2 : algebraMap S K (algebraMap C S hc0) = algebraMap C K hc0 := by
      rw [IsScalarTower.algebraMap_apply C S K]
    rw [h1, h2, hsum]
  -- rewrite coefficients via k = RatFunc Fq
  have hsumS' : ∑ i, algebraMap (RatFunc Fq) S (d i) * x 𝔭 i =
      algebraMap C S hc0 := by
    convert hsumS using 2 with i
    rw [hd i, IsScalarTower.algebraMap_apply (RatFunc Fq) C S]
  -- lift to R
  let lift : R →+* S := Ideal.Quotient.mk 𝔭
  have hmk : (∑ i, algebraMap (RatFunc Fq) R (d i) * MvPowerSeries.X i -
      algebraMap C R hc0) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmap : lift (∑ i, algebraMap (RatFunc Fq) R (d i) * MvPowerSeries.X i -
        algebraMap C R hc0) = 0 := by
      rw [map_sub, map_sum]
      have hL : (∑ i, lift (algebraMap (RatFunc Fq) R (d i) * MvPowerSeries.X i)) =
          ∑ i, algebraMap (RatFunc Fq) S (d i) * x 𝔭 i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul]
        have hsc : lift (algebraMap (RatFunc Fq) R (d i)) =
            algebraMap (RatFunc Fq) S (d i) := by
          rw [IsScalarTower.algebraMap_apply (RatFunc Fq) R S]
          rfl
        have hxi : lift (MvPowerSeries.X i) = x 𝔭 i := rfl
        rw [hsc, hxi]
      have hR : lift (algebraMap C R hc0) = algebraMap C S hc0 := by
        rw [IsScalarTower.algebraMap_apply C R S]
        rfl
      rw [hL, hR, hsumS', sub_self]
    exact hmap
  have hconst : MvPowerSeries.constantCoeff
      (∑ i, algebraMap (RatFunc Fq) R (d i) * MvPowerSeries.X i - algebraMap C R hc0) = 0 :=
    constantCoeff_eq_zero_of_mem_prime hmk
  rw [map_sub, map_sum] at hconst
  have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MvPowerSeries.constantCoeff (algebraMap (RatFunc Fq) R (d i) * MvPowerSeries.X i) = 0 := by
    intro i _
    rw [map_mul, MvPowerSeries.constantCoeff_X, mul_zero]
  rw [Finset.sum_eq_zero hterms] at hconst
  have hconstC : MvPowerSeries.constantCoeff (algebraMap C R hc0) = hc0 := by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C]
    simp
  rw [hconstC] at hconst
  have hc0zero : hc0 = 0 := by simpa using hconst
  rw [hc0zero, map_zero] at hsumS'
  -- apply linear independence
  have hlin : ∑ i, d i • x 𝔭 i = 0 := by
    convert hsumS' using 2 with i
    exact Algebra.smul_def (d i) (x 𝔭 i)
  have hdz : d = 0 := by
    funext i
    exact (Fintype.linearIndependent_iff.mp hx d hlin) i
  apply hc.1
  funext i
  rw [hd i, hdz]
  simp

end Carlitz

end CarlitzAxSchanuel
