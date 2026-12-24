module

public import Mathlib
import all Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

set_option autoImplicit false
set_option linter.style.haveILetI false

/-!
# Field-theoretic helpers for `InvariantCurves.lean`

General lemmas (no Drinfeld modules) used by the algebra leaves of `thm:invariant`:
the degree `[K(t) : K(P t)] = deg P`.
-/

namespace WeakZilberPink.Invariant.Aux

open Polynomial
open scoped IntermediateField

noncomputable section

section DegreeCount

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

/-- The `K`-embedding `RatFunc K → L` sending `X` to a transcendental `t`. -/
def ratFuncEmb (t : L) (ht : Transcendental K t) : RatFunc K →ₐ[K] L :=
  (K⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom

theorem ratFuncEmb_algebraMap (t : L) (ht : Transcendental K t) (P : K[X]) :
    ratFuncEmb t ht (algebraMap K[X] (RatFunc K) P) = aeval t P := by
  simp [ratFuncEmb, RatFunc.algEquivOfTranscendental_algebraMap]

/-- `[K(t) : K(P t)] = deg P` as the degree of the minimal polynomial. -/
theorem natDegree_minpoly_adjoin_aeval (t : L)
    (ht : Transcendental K t) (P : K[X]) (hP : 0 < P.natDegree) :
    (minpoly K⟮aeval t P⟯ t).natDegree = P.natDegree := by
  set s := aeval t P with hs
  set f : RatFunc K := algebraMap K[X] (RatFunc K) P with hf
  let ι := ratFuncEmb t ht
  have hιf : ι f = s := ratFuncEmb_algebraMap t ht P
  have hmap : (K⟮f⟯).map ι = K⟮s⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, hιf]
  let e : K⟮f⟯ ≃ₐ[K] K⟮s⟯ :=
    (IntermediateField.equivMap K⟮f⟯ ι).trans (IntermediateField.equivOfEq hmap)
  have he : ∀ u : K⟮f⟯, (e u : L) = ι u := fun u => rfl
  have hfC : ¬ ∃ c, f = RatFunc.C c := by
    rintro ⟨c, hc⟩
    rw [hf, ← RatFunc.algebraMap_C] at hc
    have := congrArg natDegree (IsFractionRing.injective K[X] (RatFunc K) hc)
    rw [natDegree_C] at this
    omega
  have hirr := RatFunc.irreducible_minpolyX f hfC
  set Q : K⟮s⟯[X] := P.map (algebraMap K K⟮s⟯) - C (IntermediateField.AdjoinSimple.gen K s)
    with hQ
  have hQe : (RatFunc.minpolyX f K⟮f⟯).map (e : K⟮f⟯ →+* K⟮s⟯) = Q := by
    unfold RatFunc.minpolyX
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map,
      Polynomial.map_C]
    have hnum : f.num = P := by rw [hf]; exact RatFunc.num_algebraMap P
    have hden : f.denom = 1 := by rw [hf]; exact RatFunc.denom_algebraMap P
    have hcomp : (e : K⟮f⟯ →+* K⟮s⟯).comp (algebraMap K K⟮f⟯) = algebraMap K K⟮s⟯ :=
      e.toAlgHom.comp_algebraMap
    rw [hcomp, hnum, hden, Polynomial.map_one, mul_one, hQ]
    congr 2
    apply Subtype.ext
    rw [RingHom.coe_coe, he]
    exact hιf
  have hQirr : Irreducible Q := by
    rw [← hQe]
    exact (hirr.map (Polynomial.mapEquiv e.toRingEquiv).toMulEquiv :)
  have hQroot : aeval t Q = 0 := by
    simp [hQ, aeval_map_algebraMap, hs]
  have hdeg : Q.natDegree = P.natDegree := by
    rw [hQ, natDegree_sub_C, natDegree_map]
  rw [← minpoly.eq_of_irreducible hQirr hQroot, natDegree_mul_C, hdeg]
  exact inv_ne_zero (leadingCoeff_ne_zero.mpr hQirr.ne_zero)

/-- `t` algebraic over `K(P t)`: a root of `P - P(t)`. -/
theorem aeval_not_mem_range {t : L} (ht : Transcendental K t) {P : K[X]} (hP : 0 < P.natDegree) :
    aeval t P ∉ Set.range (algebraMap K L) := by
  rintro ⟨c, hc⟩
  apply ht
  refine ⟨P - C c, fun h => ?_, by rw [map_sub, aeval_C, hc, sub_self]⟩
  have := congrArg natDegree h
  rw [natDegree_sub_C, natDegree_zero] at this
  omega

/-- **Degree count for an endomorphism.** If a `K`-embedding `σ` of `L` maps a transcendental `t`
to `P(t)` with `deg P ≥ 2` and `[L : K(P t)] < ∞`, then `σ` is not surjective: otherwise
`[L : K(t)] = [L : K(P t)] > [L : K(t)]`. -/
theorem not_surjective_of_map_eq_aeval (σ : L →ₐ[K] L) (t : L) (P : K[X])
    (hσ : σ t = aeval t P) (ht : Transcendental K t) (hP : 1 < P.natDegree)
    [FiniteDimensional K⟮aeval t P⟯ L] : ¬ Function.Surjective σ := by
  intro hsurj
  set s := aeval t P with hs
  let σ' : L ≃ₐ[K] L := AlgEquiv.ofBijective σ ⟨σ.toRingHom.injective, hsurj⟩
  have hmap : (K⟮t⟯).map (σ' : L →ₐ[K] L) = K⟮s⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    congr 2
  let i : K⟮t⟯ ≃ₐ[K] K⟮s⟯ :=
    (IntermediateField.equivMap K⟮t⟯ (σ' : L →ₐ[K] L)).trans (IntermediateField.equivOfEq hmap)
  have hfr : Module.finrank K⟮t⟯ L = Module.finrank K⟮s⟯ L :=
    Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv σ'.toRingEquiv (by ext x; rfl)
  have hle : K⟮s⟯ ≤ K⟮t⟯ := by
    rw [IntermediateField.adjoin_simple_le_iff, hs]
    rw [← IntermediateField.AdjoinSimple.coe_aeval_gen_apply]
    exact SetLike.coe_mem _
  have hne : K⟮s⟯ ≠ K⟮t⟯ := by
    intro h
    have hmem : t ∈ K⟮s⟯ := h ▸ IntermediateField.mem_adjoin_simple_self K t
    have h1 : (minpoly K⟮s⟯ t).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨⟨t, hmem⟩, rfl⟩
    rw [hs, natDegree_minpoly_adjoin_aeval t ht P (by omega)] at h1
    omega
  have := IntermediateField.finrank_lt_of_gt (lt_of_le_of_ne hle hne) (L := L)
  omega

/-- **Semi-invariants are constant.** Let `σ` be a non-surjective `K`-embedding of `L` such that
`[L : K(w)] < ∞` for every `w ∉ K`. If `σ w = c w` with `c ∈ K^×`, then `w ∈ K`: otherwise `σ`
maps `K(w)` onto `K(c w) = K(w)` and `L` onto `σ L ⊇ K(w)`, so `[σ L : K(w)] = [L : K(w)]` and
`σ L = L`. -/
theorem mem_range_of_semiinv (σ : L →ₐ[K] L) (hσ : ¬ Function.Surjective σ)
    (hfin : ∀ w : L, w ∉ Set.range (algebraMap K L) → FiniteDimensional K⟮w⟯ L)
    (w : L) (c : K) (hc : c ≠ 0) (hw : σ w = algebraMap K L c * w) :
    w ∈ Set.range (algebraMap K L) := by
  by_contra hw0
  haveI := hfin w hw0
  have hcw : K⟮algebraMap K L c * w⟯ = K⟮w⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (IntermediateField.mem_adjoin_simple_self K w)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h : w = algebraMap K L c⁻¹ * (algebraMap K L c * w) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      have hm : algebraMap K L c⁻¹ * (algebraMap K L c * w) ∈ K⟮algebraMap K L c * w⟯ :=
        mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.mem_adjoin_simple_self K (algebraMap K L c * w))
      rwa [← h] at hm
  have hmap : (K⟮w⟯).map σ = K⟮w⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, hw, hcw]
  let i : K⟮w⟯ ≃ₐ[K] K⟮w⟯ :=
    (IntermediateField.equivMap K⟮w⟯ σ).trans (IntermediateField.equivOfEq hmap)
  have hle : K⟮w⟯ ≤ σ.fieldRange := by
    intro x hx
    rw [← hmap] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact ⟨y, rfl⟩
  let E := IntermediateField.extendScalars hle
  let j : L ≃+* E := (AlgEquiv.ofInjectiveField σ).toRingEquiv
  have hfr : Module.finrank K⟮w⟯ L = Module.finrank K⟮w⟯ E :=
    Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv j (by ext x; rfl)
  have hE : E = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
    rw [IntermediateField.finrank_top', hfr]
  apply hσ
  intro y
  have hy : y ∈ E := hE ▸ IntermediateField.mem_top
  obtain ⟨x, hx⟩ := (IntermediateField.mem_extendScalars hle).mp hy
  exact ⟨x, hx⟩

end DegreeCount


section DimOne

variable {K : Type*} [Field K]

/-- A prime of `K[Z_0, …, Z_{s-1}]` (`s ≥ 2`) that is neither `⊥` nor maximal. -/
theorem exists_prime_ne_bot_not_maximal {s : ℕ} (hs : 2 ≤ s) :
    ∃ P : Ideal (MvPolynomial (Fin s) K), P.IsPrime ∧ P ≠ ⊥ ∧ ¬ P.IsMaximal := by
  classical
  let i0 : Fin s := ⟨0, by omega⟩
  let i1 : Fin s := ⟨1, by omega⟩
  let φ0 : MvPolynomial (Fin s) K →ₐ[K] K[X] :=
    MvPolynomial.aeval fun i => if i = i1 then X else 0
  let φ1 : MvPolynomial (Fin s) K →ₐ[K] K := MvPolynomial.aeval fun _ => 0
  have hcomp : (Polynomial.aeval (0 : K)).comp φ0 = φ1 := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, φ0, φ1, MvPolynomial.aeval_X]
    split_ifs <;> simp
  refine ⟨RingHom.ker φ0, RingHom.ker_isPrime _, ?_, ?_⟩
  · intro h
    have : (MvPolynomial.X i0 : MvPolynomial (Fin s) K) ∈ RingHom.ker φ0 := by
      rw [RingHom.mem_ker]
      simp [φ0, i0, i1, Fin.ext_iff]
    rw [h, Ideal.mem_bot] at this
    exact MvPolynomial.X_ne_zero _ this
  · intro hmax
    have hle : RingHom.ker φ0 ≤ RingHom.ker φ1 := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [← hcomp]
      change Polynomial.aeval (0 : K) (φ0 f) = 0
      rw [hf, map_zero]
    have hne : RingHom.ker φ1 ≠ ⊤ := by
      intro h
      have : (1 : MvPolynomial (Fin s) K) ∈ RingHom.ker φ1 := h ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at this
      exact one_ne_zero this
    have heq := hmax.eq_of_le hne hle
    have h1 : (MvPolynomial.X i1 : MvPolynomial (Fin s) K) ∈ RingHom.ker φ1 := by
      rw [RingHom.mem_ker]; simp [φ1]
    rw [← heq, RingHom.mem_ker] at h1
    simp [φ0] at h1

/-- **Krull dimension one gives transcendence degree one** (Noether normalization and lying over):
a finitely generated `K`-domain of Krull dimension one has a transcendence basis with one
element. -/
theorem exists_isTranscendenceBasis_unit (A : Type*) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (hdim : ringKrullDim A = 1) :
    ∃ z : A, IsTranscendenceBasis K (fun _ : Unit => z) := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  have hle1 : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by rw [hdim]; rfl)
  -- `s = 1`
  have hs : s = 1 := by
    rcases Nat.lt_or_ge s 1 with h0 | h2
    · -- `s = 0`: every prime of `A` is maximal
      have hs0 : s = 0 := by omega
      subst hs0
      have hdim0 : ringKrullDim (MvPolynomial (Fin 0) K) = 0 := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
        simp
      haveI : Ring.KrullDimLE 0 (MvPolynomial (Fin 0) K) :=
        Ring.krullDimLE_iff.mpr (by rw [hdim0]; rfl)
      have : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ fun Q hQ =>
        Ideal.isMaximal_of_isIntegral_of_isMaximal_comap g.toRingHom hint Q
          (Ideal.isMaximal_of_isPrime _)
      have := Ring.krullDimLE_iff.mp this
      rw [hdim] at this
      exact absurd this (by decide)
    rcases Nat.lt_or_ge s 2 with h1 | h2'
    · omega
    exfalso
    obtain ⟨P, hP, hPbot, hPmax⟩ := exists_prime_ne_bot_not_maximal (K := K) h2'
    letI : Algebra (MvPolynomial (Fin s) K) A := g.toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨hint⟩
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
      (by
        intro f hf
        change g f ∈ (⊥ : Ideal A) at hf
        rw [Ideal.mem_bot] at hf
        have : f = 0 := hinj (show g f = g 0 by rw [map_zero]; exact hf)
        rw [this]; exact P.zero_mem)
    have hQbot : Q ≠ ⊥ := by
      rintro rfl
      apply hPbot
      rw [← hQP]
      ext f
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h => hinj (show g f = g 0 by rw [map_zero]; exact h),
        fun h => by rw [h, map_zero]⟩
    haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot hQ hQbot
    have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal g.toRingHom hint Q
    exact hPmax (hQP ▸ this)
  subst hs
  letI : Algebra (MvPolynomial (Fin 1) K) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin 1) K) A := ⟨hint⟩
  haveI : FaithfulSMul (MvPolynomial (Fin 1) K) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsScalarTower K (MvPolynomial (Fin 1) K) A :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have hTB := (IsTranscendenceBasis.mvPolynomial (Fin 1) K).algebraMap_comp (A := A)
  refine ⟨g (MvPolynomial.X 0), ?_⟩
  have e : (fun _ : Unit => g (MvPolynomial.X 0)) =
      (algebraMap (MvPolynomial (Fin 1) K) A ∘ MvPolynomial.X) ∘ (fun _ : Unit => (0 : Fin 1)) := by
    rfl
  rw [e]
  exact hTB.comp_equiv (Equiv.ofUnique Unit (Fin 1))

/-- Over an algebraically closed field, an element outside `K` is transcendental. -/
theorem transcendental_of_not_mem_range [IsAlgClosed K] {L : Type*} [Field L] [Algebra K L]
    {w : L} (hw : w ∉ Set.range (algebraMap K L)) : Transcendental K w := by
  intro halg
  apply hw
  have := (halg.isIntegral).mem_range_algebraMap_of_minpoly_splits (K := K)
    (IsAlgClosed.splits _)
  exact this

/-- **Dimension one**: in the fraction field `L` of a finitely generated `K`-domain of Krull
dimension one (`K` algebraically closed), every `w ∉ K` has `[L : K(w)] < ∞`. -/
theorem finiteDimensional_adjoin_of_dim_one [IsAlgClosed K] (A : Type*) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (hdim : ringKrullDim A = 1)
    (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (w : L) (hw : w ∉ Set.range (algebraMap K L)) :
    FiniteDimensional K⟮w⟯ L := by
  classical
  obtain ⟨z, hz⟩ := exists_isTranscendenceBasis_unit (K := K) A hdim
  haveI : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  haveI : FaithfulSMul A L :=
    (faithfulSMul_iff_algebraMap_injective A L).mpr (IsFractionRing.injective A L)
  have hzL := hz.algebraMap_comp (A := L)
  have hw' : AlgebraicIndependent K (fun _ : Unit => w) :=
    (algebraicIndependent_unique_type_iff).mpr (transcendental_of_not_mem_range hw)
  have hwTB : IsTranscendenceBasis K (fun _ : Unit => w) :=
    hw'.isTranscendenceBasis_of_lift_trdeg_le_of_finite hzL.lift_cardinalMk_eq_trdeg.symm.le
  have halg := hwTB.isAlgebraic_field
  rw [Set.range_const] at halg
  -- `L` is generated over `K(w)` by the images of finitely many generators of `A`
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let T : Set L := algebraMap A L '' (S : Set A)
  haveI : Finite T := (S.finite_toSet.image _).to_subtype
  have hT : IntermediateField.adjoin K⟮w⟯ T = ⊤ := by
    have hA : ∀ a : A, algebraMap A L a ∈ IntermediateField.adjoin K⟮w⟯ T := by
      intro a
      have ha : a ∈ Algebra.adjoin K (S : Set A) := hS ▸ Algebra.mem_top
      refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
        (fun x y _ _ hx hy => ?_) ha
      · exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
      · rw [← IsScalarTower.algebraMap_apply,
          IsScalarTower.algebraMap_apply K K⟮w⟯ L]
        exact IntermediateField.algebraMap_mem _ _
      · rw [map_add]; exact add_mem hx hy
      · rw [map_mul]; exact mul_mem hx hy
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    exact div_mem (hA a) (hA b)
  haveI : FiniteDimensional K⟮w⟯ (IntermediateField.adjoin K⟮w⟯ T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  rw [hT] at this
  exact (IntermediateField.topEquiv (F := K⟮w⟯) (E := L)).toLinearEquiv.finiteDimensional

end DimOne

section Separating

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

/-- **A separating coordinate.** Let `K` be perfect of characteristic `p`, `L = K(y_i)` with
finitely many generators, of transcendence degree one (every transcendental `u` is a
transcendence basis), and some `y_i` transcendental. Then some transcendental `y_j` has `L / K(y_j)`
separable. Proof: choose `j` with maximal separable closure `S_j` of `K(y_j)` in `L`; if some
`y_i ∉ S_j`, then `y_i` is transcendental and Stacks 0H71 (Mathlib) applied to `(y_j, y_i)` gives
either `y_i` separable over `K(y_j)` or `y_j` separable over `K(y_i)`, whence `S_j < S_i`. -/
theorem exists_separating_of_trdeg_one [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {ι : Type*} [Finite ι] (y : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range y) = ⊤)
    (htb : ∀ u : L, Transcendental K u → IsTranscendenceBasis K (fun _ : Unit => u))
    (hex : ∃ i, Transcendental K (y i)) :
    ∃ j, Transcendental K (y j) ∧ Algebra.IsSeparable K⟮y j⟯ L := by
  classical
  have : ExpChar K p := .prime hp.out
  have : CharP L p := .of_ringHom_of_ne_zero (algebraMap K L) p hp.out.ne_zero
  have H : ∀ s : Finset L, LinearIndepOn K _root_.id (s : Set L) →
      LinearIndepOn K (· ^ p) (s : Set L) := by
    intro s hs
    apply hs.map_of_injective_injective (frobeniusEquiv K p).symm (frobenius L p).toAddMonoidHom
    case hj =>
      intro r hr
      change r ^ p = 0 at hr
      exact pow_eq_zero_iff hp.out.ne_zero |>.mp hr
    case hc =>
      intro r m
      change ((frobeniusEquiv K p).symm r • m) ^ p = r • m ^ p
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, frobeniusEquiv_symm_pow_p]
    all_goals simp
  let S : ι → IntermediateField K L := fun j => (separableClosure K⟮y j⟯ L).restrictScalars K
  obtain ⟨j, hjJ, hjmax⟩ := (Set.toFinite {j | Transcendental K (y j)}).exists_maximalFor S _ hex
  refine ⟨j, hjJ, ?_⟩
  rw [← separableClosure.eq_top_iff, ← (IntermediateField.restrictScalars_injective K).eq_iff,
    IntermediateField.restrictScalars_top, eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  by_contra hi
  have hiJ : Transcendental K (y i) := by
    intro halg
    apply hi
    have hsep : IsSeparable K (y i) :=
      PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral)
    exact hsep.tower_top K⟮y j⟯
  -- apply Stacks 0H71 to the pair `(y j, y i)`
  let a : Fin 2 → L := ![y j, y i]
  have ha' : IsTranscendenceBasis K fun k : {k : Fin 2 // k ≠ 1} => a k := by
    have e : {k : Fin 2 // k ≠ 1} ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨0, by decide⟩, fun k => by
        obtain ⟨k, hk⟩ := k
        fin_cases k
        · rfl
        · exact absurd rfl hk, fun _ => rfl⟩
    have := (htb (y j) hjJ).comp_equiv e
    convert this using 1
    funext k
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · rfl
    · exact absurd rfl hk
  obtain ⟨k, -, hk⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow p hp.out H (1 : Fin 2) ha'
  fin_cases k
  · -- `y j` is separable over `K(y i)`: `S j < S i`
    have himg : a '' {(0 : Fin 2)}ᶜ = {y i} := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        fin_cases k
        · exact absurd rfl hk
        · rfl
      · rintro rfl; exact ⟨1, by decide, rfl⟩
    have key : ∀ E : IntermediateField K L, E = K⟮y i⟯ → IsSeparable E (y j) →
        IsSeparable K⟮y i⟯ (y j) := by rintro E rfl h; exact h
    replace hk := key _ (congrArg _ himg) hk
    have hle : S j ≤ S i := by
      change (separableClosure K⟮y j⟯ L).restrictScalars K ≤
        (separableClosure K⟮y i⟯ L).restrictScalars K
      rw [separableClosure_le_separableClosure_iff, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact hk
    have hyi : y i ∈ S i := le_restrictScalars_separableClosure K⟮y i⟯
      (IntermediateField.subset_adjoin K _ rfl)
    exact hi (hjmax hiJ hle hyi)
  · -- `y i` is separable over `K(y j)`
    have himg : a '' {(1 : Fin 2)}ᶜ = {y j} := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        fin_cases k
        · rfl
        · exact absurd rfl hk
      · rintro rfl; exact ⟨0, by decide, rfl⟩
    have key : ∀ E : IntermediateField K L, E = K⟮y j⟯ → IsSeparable E (y i) →
        IsSeparable K⟮y j⟯ (y i) := by rintro E rfl h; exact h
    replace hk := key _ (congrArg _ himg) hk
    exact hi hk

end Separating

section Assemble

variable {K : Type*} [Field K]

/-- In the fraction field of a domain generated by `y`, the images of `y` generate the field. -/
theorem adjoin_range_eq_top (A : Type*) [CommRing A] [IsDomain A] [Algebra K A]
    (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (T : Set A) (hT : Algebra.adjoin K T = ⊤) :
    IntermediateField.adjoin K (algebraMap A L '' T) = ⊤ := by
  have hA : ∀ a : A, algebraMap A L a ∈ IntermediateField.adjoin K (algebraMap A L '' T) := by
    intro a
    have ha : a ∈ Algebra.adjoin K T := hT ▸ Algebra.mem_top
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
      (fun x y _ _ hx hy => ?_) ha
    · exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    · rw [← IsScalarTower.algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · rw [map_add]; exact add_mem hx hy
    · rw [map_mul]; exact mul_mem hx hy
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  exact div_mem (hA a) (hA b)

/-- Transcendence degree one of the fraction field: every transcendental element is a
transcendence basis. -/
theorem isTranscendenceBasis_of_dim_one (A : Type*) [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (hdim : ringKrullDim A = 1)
    (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    (u : L) (hu : Transcendental K u) : IsTranscendenceBasis K (fun _ : Unit => u) := by
  obtain ⟨z, hz⟩ := exists_isTranscendenceBasis_unit (K := K) A hdim
  haveI : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  haveI : FaithfulSMul A L :=
    (faithfulSMul_iff_algebraMap_injective A L).mpr (IsFractionRing.injective A L)
  have hzL := hz.algebraMap_comp (A := L)
  exact ((algebraicIndependent_unique_type_iff).mpr hu).isTranscendenceBasis_of_lift_trdeg_le_of_finite
    hzL.lift_cardinalMk_eq_trdeg.symm.le

/-- In the fraction field of a finitely generated `K`-domain of Krull dimension one, some
generator is transcendental over `K`. -/
theorem exists_transcendental_of_dim_one
    (A : Type*) [CommRing A] [IsDomain A] [Algebra K A] (hdim : ringKrullDim A = 1)
    (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    {ι : Type*} [Finite ι] (y : ι → A) (hy : Algebra.adjoin K (Set.range y) = ⊤) :
    ∃ i, Transcendental K ((algebraMap A L ∘ y) i) := by
  classical
  haveI : Algebra.FiniteType K A := by
    refine ⟨⟨(Set.finite_range y).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset, hy]
  have hgen : IntermediateField.adjoin K (Set.range (algebraMap A L ∘ y)) = ⊤ := by
    rw [Set.range_comp]; exact adjoin_range_eq_top A L _ hy
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := exists_isTranscendenceBasis_unit (K := K) A hdim
  have hz' : Transcendental K (algebraMap A L z) := by
    haveI : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
    haveI : FaithfulSMul A L :=
      (faithfulSMul_iff_algebraMap_injective A L).mpr (IsFractionRing.injective A L)
    have := (hz.algebraMap_comp (A := L)).1
    exact (algebraicIndependent_unique_type_iff).mp this
  have halg : Algebra.IsAlgebraic K (IntermediateField.adjoin K (Set.range (algebraMap A L ∘ y))) :=
    IntermediateField.isAlgebraic_adjoin fun x ⟨i, hi⟩ => hi ▸ (not_not.mp (hcon i)).isIntegral
  have hmem : algebraMap A L z ∈
      IntermediateField.adjoin K (Set.range (algebraMap A L ∘ y)) := hgen ▸ trivial
  exact hz' (IntermediateField.isAlgebraic_iff.mp (halg.isAlgebraic ⟨_, hmem⟩))

/-- **A separating generator** of the function field of a curve over an algebraically closed field
of characteristic `p`: among the generators `y_i` of `A`, some `y_j ∉ K` has `L / K(y_j)` separable. -/
theorem exists_separating_of_dim_one [IsAlgClosed K]
    (A : Type*) [CommRing A] [IsDomain A] [Algebra K A] (hdim : ringKrullDim A = 1)
    (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    {ι : Type*} [Finite ι] (y : ι → A) (hy : Algebra.adjoin K (Set.range y) = ⊤) :
    ∃ j, algebraMap A L (y j) ∉ Set.range (algebraMap K L) ∧
      Algebra.IsSeparable K⟮algebraMap A L (y j)⟯ L := by
  classical
  haveI : Algebra.FiniteType K A := by
    refine ⟨⟨(Set.finite_range y).toFinset, ?_⟩⟩
    rw [Set.Finite.coe_toFinset, hy]
  have hgen : IntermediateField.adjoin K (Set.range (algebraMap A L ∘ y)) = ⊤ := by
    rw [Set.range_comp]; exact adjoin_range_eq_top A L _ hy
  have htb := isTranscendenceBasis_of_dim_one (K := K) A hdim L
  have hex := exists_transcendental_of_dim_one (K := K) A hdim L y hy
  obtain ⟨j, hj, hsep⟩ : ∃ j, Transcendental K ((algebraMap A L ∘ y) j) ∧
      Algebra.IsSeparable K⟮(algebraMap A L ∘ y) j⟯ L := by
    obtain _ | ⟨p, hp, hpK⟩ := CharP.exists' K
    · obtain ⟨j, hj⟩ := hex
      refine ⟨j, hj, ?_⟩
      have halg := (htb _ hj).isAlgebraic_field
      rw [Set.range_const] at halg
      haveI : CharZero K⟮(algebraMap A L ∘ y) j⟯ :=
        charZero_of_injective_algebraMap (algebraMap K _).injective
      exact Algebra.IsAlgebraic.isSeparable_of_perfectField
    · exact exists_separating_of_trdeg_one p (algebraMap A L ∘ y) hgen htb hex
  refine ⟨j, fun ⟨c, hc⟩ => hj ?_, hsep⟩
  rw [Function.comp_apply, ← hc]
  exact isAlgebraic_algebraMap c

end Assemble

end

end WeakZilberPink.Invariant.Aux
