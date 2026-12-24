module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Noether normalization for `C⟦X⟧/𝔭`: ingredients (task E19b)

From LemmaFinch's E19b drafts, completed and moved here by claude-formal.
* c1: the maximal ideal of `C⟦X⟧` is spanned by the `Xᵢ`; `ringKrullDim C⟦X₁..Xₘ⟧ ≤ m`;
  Krull dimension does not increase along finite ring maps (incomparability).
* c3 (E19b-1): the generic linear change `θ_l` (`X_{j+1} ↦ X_{j+1} + l_j X_0`), its inverse, and
  `exists_regular`: over an infinite field some `θ_l f` is `X_0`-regular.
* c4 (E19b-2): `finite_quot_of_regular` — Weierstrass division makes `C⟦X⟧/I` finite over
  `C⟦X₁..Xₙ⟧` when `I` contains an `X_0`-regular series.
-/

open MvPowerSeries

namespace CarlitzAxSchanuel.Bridge.E19b


theorem mem_span_X_of_constantCoeff_eq_zero {C : Type*} [Field C] {n : ℕ} (f : MvPowerSeries (Fin n) C)
    (hf : constantCoeff f = 0) : f ∈ Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) C)) := by
  classical
  let P : Fin n → (Fin n →₀ ℕ) → Prop := fun i d => d i ≠ 0 ∧ ∀ j < i, d j = 0
  let g : Fin n → MvPowerSeries (Fin n) C := fun i e =>
    if P i (e + Finsupp.single i 1) then coeff (e + Finsupp.single i 1) f else 0
  have hcoef : ∀ i d, coeff d (X i * g i) = if P i d then coeff d f else 0 := by
    intro i d
    rw [show (X i : MvPowerSeries (Fin n) C) = monomial (Finsupp.single i 1) 1 from rfl,
      coeff_monomial_mul]
    by_cases hd : Finsupp.single i 1 ≤ d
    · rw [if_pos hd, one_mul]
      have : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le hd
      show (if P i (d - Finsupp.single i 1 + Finsupp.single i 1) then
        coeff (d - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
      rw [this]
    · rw [if_neg hd]
      have : ¬ P i d := fun h => hd (by
        intro j
        by_cases hj : j = i
        · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr h.1
        · simp [Finsupp.single_apply, Ne.symm hj])
      rw [if_neg this]
  have hsum : f = ∑ i, X i * g i := by
    ext d
    rw [map_sum]
    simp only [hcoef]
    by_cases hd : d = 0
    · subst hd
      simp only [P]
      rw [Finset.sum_eq_zero (fun i _ => if_neg (fun h => h.1 rfl))]
      simpa using hf
    · have hne : (Finset.univ.filter fun i => d i ≠ 0).Nonempty := by
        by_contra h
        apply hd
        ext i
        by_contra hi
        exact h ⟨i, by simpa using hi⟩
      set i0 := (Finset.univ.filter fun i => d i ≠ 0).min' hne with hi0
      have hP : P i0 d := by
        refine ⟨?_, fun j hj => ?_⟩
        · have := Finset.min'_mem _ hne
          simpa [hi0] using this
        · by_contra hj0
          have : j ∈ (Finset.univ.filter fun i => d i ≠ 0) := by simpa using hj0
          exact absurd (Finset.min'_le _ _ this) (by simpa [hi0] using hj)
      rw [Finset.sum_eq_single i0]
      · rw [if_pos hP]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hj with h | h
        · exact hj1 (hP.2 j h)
        · exact hP.1 (hj2 i0 h)
      · intro h; exact absurd (Finset.mem_univ i0) h
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem ringKrullDim_le_of_finite {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hfin : φ.Finite) :
    ringKrullDim S ≤ ringKrullDim R := by
  letI : Algebra R S := φ.toAlgebra
  haveI : Module.Finite R S := hfin
  haveI : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hmono : StrictMono (PrimeSpectrum.comap φ) := by
    intro P Q hPQ
    have h1 : P.asIdeal < Q.asIdeal := hPQ
    haveI : P.asIdeal.IsPrime := P.isPrime
    have := Ideal.IsIntegral.under_lt_under (R := R) h1
    exact this
  exact Order.krullDim_le_of_strictMono _ hmono

theorem ringKrullDim_powerSeries_le {C : Type*} [Field C] (m : ℕ) :
    ringKrullDim (MvPowerSeries (Fin m) C) ≤ m := by
  haveI : IsNoetherianRing (MvPowerSeries (Fin m) C) := inferInstance
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  have hm : IsLocalRing.maximalIdeal (MvPowerSeries (Fin m) C) =
      Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) C)) := by
    apply le_antisymm
    · intro f hf
      apply mem_span_X_of_constantCoeff_eq_zero
      by_contra h
      exact hf (isUnit_iff_ne_zero.mpr h |> fun h' => by simpa [MvPowerSeries.isUnit_iff_constantCoeff] using h')
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        MvPowerSeries.isUnit_iff_constantCoeff]
      simp
  rw [hm]
  have h1 := Ideal.height_le_spanFinrank
    (Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) C)))
    (hm ▸ (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
  have h2 : (Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) C))).spanFinrank ≤ m := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    have := Set.ncard_image_le (f := (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) C)) (Set.finite_univ (α := Fin m))
    simpa [Set.image_univ] using this
  exact_mod_cast h1.trans (by exact_mod_cast h2)


variable {C : Type*} [Field C] {n : ℕ}

/-- Setting `X_{i+1} = 0`: `C⟦X_0..X_n⟧ → C⟦X⟧`. -/
noncomputable def ev0 : MvPowerSeries (Fin (n + 1)) C →+* PowerSeries C :=
  (PowerSeries.map (MvPowerSeries.constantCoeff (σ := Fin n) (R := C))).comp
    (MvPowerSeries.finSuccEquiv C n).toRingEquiv.toRingHom

theorem coeff_ev0 (u : MvPowerSeries (Fin (n + 1)) C) (k : ℕ) :
    PowerSeries.coeff k (ev0 u) = coeff (Finsupp.cons k 0) u := by
  simp only [ev0, RingHom.comp_apply, PowerSeries.coeff_map]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
  exact MvPowerSeries.coeff_coeff_finSuccEquiv u

theorem ev0_X_zero : ev0 (X 0 : MvPowerSeries (Fin (n + 1)) C) = PowerSeries.X := by
  simp [ev0, MvPowerSeries.finSuccEquiv_X_zero]

theorem ev0_X_succ (j : Fin n) : ev0 (X j.succ : MvPowerSeries (Fin (n + 1)) C) = 0 := by
  simp [ev0, MvPowerSeries.finSuccEquiv_X_succ]


/-- the linear substitution `X_{j+1} ↦ X_{j+1} + λ_j X_0` -/
noncomputable def aSub (l : Fin n → C) : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) C :=
  Fin.cons (X 0) (fun j => X j.succ + MvPowerSeries.C (l j) * X 0)

theorem hasSubst_aSub (l : Fin n → C) : HasSubst (aSub l) := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [aSub]

noncomputable def theta (l : Fin n → C) :
    MvPowerSeries (Fin (n + 1)) C →ₐ[C] MvPowerSeries (Fin (n + 1)) C :=
  substAlgHom (hasSubst_aSub l)

theorem theta_theta (l : Fin n → C) (f : MvPowerSeries (Fin (n + 1)) C) :
    theta (-l) (theta l f) = f := by
  unfold theta
  rw [substAlgHom_comp_substAlgHom_apply (hasSubst_aSub l) (hasSubst_aSub (-l))]
  have hb := hasSubst_aSub (-l)
  have hC : ∀ (a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) C) (ha : HasSubst a) (c : C),
      substAlgHom ha (MvPowerSeries.C c : MvPowerSeries (Fin (n + 1)) C) =
        MvPowerSeries.C c := fun a ha c => by
    have := (substAlgHom ha).commutes c
    simpa [MvPowerSeries.algebraMap_apply] using this
  have hX : ∀ i, substAlgHom hb (aSub l i) = X i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [aSub, Fin.cons_zero, substAlgHom_X]
    · simp only [aSub, Fin.cons_succ, map_add, map_mul, substAlgHom_X, Fin.cons_zero]
      rw [hC _ _ (l j)]
      simp only [Pi.neg_apply, map_neg]
      ring
  have hfun : (fun s => substAlgHom hb (aSub l s)) = X := funext hX
  rw [substAlgHom_apply]
  show subst (fun s => substAlgHom hb (aSub l s)) f = f
  rw [hfun, subst_self]
  rfl


theorem ev0_C (c : C) : ev0 (MvPowerSeries.C c : MvPowerSeries (Fin (n + 1)) C) = PowerSeries.C c := by
  simp [ev0, MvPowerSeries.finSuccEquiv_C]

theorem ev0_aSub (l : Fin n → C) (s : Fin (n + 1)) :
    ev0 (aSub l s) = PowerSeries.C ((Fin.cons 1 l : Fin (n + 1) → C) s) * PowerSeries.X := by
  refine Fin.cases ?_ (fun j => ?_) s
  · simp [aSub, ev0_X_zero]
  · simp [aSub, ev0_X_succ, ev0_X_zero, ev0_C]

theorem coeff_prod_aSub (l : Fin n → C) (d : Fin (n + 1) →₀ ℕ) (k : ℕ) :
    coeff (Finsupp.cons k 0) (d.prod fun s e => aSub l s ^ e) =
      if Finsupp.degree d = k then ∏ s : Fin (n + 1), ((Fin.cons 1 l : Fin (n + 1) → C) s) ^ (d s)
      else 0 := by
  rw [← coeff_ev0]
  unfold Finsupp.prod
  rw [map_prod ev0]
  simp only [map_pow, ev0_aSub, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [← map_pow]
  rw [← map_prod (PowerSeries.C : C →+* PowerSeries C)]
  have hsum : ∑ s ∈ d.support, d s = Finsupp.degree d := rfl
  have hprod : ∏ s ∈ d.support, ((Fin.cons 1 l : Fin (n + 1) → C) s) ^ (d s) =
      ∏ s : Fin (n + 1), ((Fin.cons 1 l : Fin (n + 1) → C) s) ^ (d s) := by
    refine Finset.prod_subset (Finset.subset_univ _) fun s _ hs => ?_
    rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
  rw [hsum, hprod, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : Finsupp.degree d = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem coeff_theta (l : Fin n → C) (f : MvPowerSeries (Fin (n + 1)) C) (k : ℕ) :
    coeff (Finsupp.cons k 0) (theta l f) =
      ∑ d ∈ Finset.finsuppAntidiag Finset.univ k,
        coeff d f * ∏ s : Fin (n + 1), ((Fin.cons 1 l : Fin (n + 1) → C) s) ^ (d s) := by
  unfold theta
  rw [substAlgHom_apply, coeff_subst (hasSubst_aSub l)]
  simp only [coeff_prod_aSub, smul_eq_mul, mul_ite, mul_zero]
  rw [finsum_eq_sum_of_support_subset (s := Finset.finsuppAntidiag Finset.univ k)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_finsuppAntidiag] at hd
    rw [if_pos]
    have : Finsupp.degree d = ∑ i, d i := by
      rw [Finsupp.degree_eq_sum]
    rw [this]; exact hd.1
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    by_contra hne
    apply hd
    have : Finsupp.degree d ≠ k := by
      rw [Finsupp.degree_eq_sum]; exact hne
    simp [this]

theorem exists_regular [Infinite C] (f : MvPowerSeries (Fin (n + 1)) C) (hf : f ≠ 0) :
    ∃ (l : Fin n → C) (k : ℕ), coeff (Finsupp.cons k 0) (theta l f) ≠ 0 := by
  classical
  obtain ⟨d0, hd0⟩ : ∃ d, coeff d f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (MvPowerSeries.ext h)
  set k := Finsupp.degree d0 with hk
  let tail : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) := fun d =>
    Finsupp.equivFunOnFinite.symm (fun j => d j.succ)
  let Q : MvPolynomial (Fin n) C := ∑ d ∈ Finset.finsuppAntidiag Finset.univ k,
    MvPolynomial.monomial (tail d) (coeff d f)
  have hQeval : ∀ l : Fin n → C, MvPolynomial.eval l Q = coeff (Finsupp.cons k 0) (theta l f) := by
    intro l
    rw [coeff_theta]
    simp only [Q, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fin.prod_univ_succ]
    simp [tail, Finsupp.prod_fintype, mul_comm]
  have hQ0 : Q ≠ 0 := by
    intro hQ
    have h1 : Q.coeff (tail d0) = coeff d0 f := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d0]
      · simp
      · intro d hd hne
        rw [Finset.mem_finsuppAntidiag] at hd
        rw [if_neg]
        intro htail
        apply hne
        ext s
        refine Fin.cases ?_ (fun j => ?_) s
        · have hd1 : ∑ s, d s = k := hd.1
          have hd2 : ∑ s, d0 s = k := by rw [hk, Finsupp.degree_eq_sum]
          rw [Fin.sum_univ_succ] at hd1 hd2
          have : ∑ j : Fin n, d j.succ = ∑ j : Fin n, d0 j.succ := by
            have := congrArg (fun t : Fin n →₀ ℕ => ∑ j, t j) htail
            simpa [tail] using this
          omega
        · have := DFunLike.congr_fun htail j
          simpa [tail] using this
      · intro h
        exact absurd (by rw [Finset.mem_finsuppAntidiag]; exact ⟨by rw [hk, Finsupp.degree_eq_sum], Finset.subset_univ _⟩) h
    rw [hQ, MvPolynomial.coeff_zero] at h1
    exact hd0 h1.symm
  by_contra hcon
  push Not at hcon
  apply hQ0
  apply MvPolynomial.funext
  intro l
  rw [hQeval, map_zero]
  exact hcon l k




/-- the inclusion `C⟦X_1..X_n⟧ → C⟦X_0..X_n⟧` -/
noncomputable def incl : MvPowerSeries (Fin n) C →+* MvPowerSeries (Fin (n + 1)) C :=
  (MvPowerSeries.finSuccEquiv C n).symm.toRingEquiv.toRingHom.comp
    (PowerSeries.C : MvPowerSeries (Fin n) C →+* PowerSeries (MvPowerSeries (Fin n) C))

instance : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) C))
    (MvPowerSeries (Fin n) C) := by
  have h : IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) C) =
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) C)) := by
    apply le_antisymm
    · intro f hf
      apply mem_span_X_of_constantCoeff_eq_zero
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not] at hf
      exact hf
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
      exact not_isUnit_zero
  rw [h]; infer_instance

theorem finite_quot_of_regular (g : MvPowerSeries (Fin (n + 1)) C)
    (hg : ∃ k, coeff (Finsupp.cons k 0) g ≠ 0) (I : Ideal (MvPowerSeries (Fin (n + 1)) C))
    (hgI : g ∈ I) :
    ((Ideal.Quotient.mk I).comp incl : MvPowerSeries (Fin n) C →+* _).Finite := by
  classical
  let e := MvPowerSeries.finSuccEquiv C n
  obtain ⟨k, hk⟩ := hg
  have hreg : (e g).map (IsLocalRing.residue (MvPowerSeries (Fin n) C)) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff k) h0
    rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff] at h1
    apply hk
    have h2 := MvPowerSeries.coeff_coeff_finSuccEquiv g (k := k) (x := 0)
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h2
    rw [← h2]
    by_contra hne
    exact h1 (isUnit_iff_ne_zero.mpr hne)
  letI : Algebra (MvPowerSeries (Fin n) C) (MvPowerSeries (Fin (n + 1)) C ⧸ I) :=
    ((Ideal.Quotient.mk I).comp incl).toAlgebra
  refine ⟨⟨(Finset.range ((e g).map (Ideal.Quotient.mk
    (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) C)))).order.toNat).image
      (fun i => Ideal.Quotient.mk I ((X 0 : MvPowerSeries (Fin (n + 1)) C) ^ i)), ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, r, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (e u) hreg
  set N' := ((e g).map (Ideal.Quotient.mk
    (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) C)))).order.toNat with hN'
  have hu : u = g * e.symm q + e.symm (r : PowerSeries (MvPowerSeries (Fin n) C)) := by
    apply e.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact hqr.eq_mul_add
  have hrsum : r = ∑ i ∈ Finset.range N', Polynomial.monomial i (r.coeff i) := by
    refine Polynomial.ext fun j => ?_
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hj : j < N'
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hqr.degree_lt (by exact_mod_cast not_lt.mp hj))
      · intro b hb
        have := Finset.mem_range.mp hb
        simp [show b ≠ j by omega]
  have hmk : Ideal.Quotient.mk I u = Ideal.Quotient.mk I
      (e.symm (r : PowerSeries (MvPowerSeries (Fin n) C))) := by
    have : Ideal.Quotient.mk I (g * e.symm q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right _ hgI)
    rw [hu, map_add, this, zero_add]
  have hX0 : e.symm (PowerSeries.X : PowerSeries (MvPowerSeries (Fin n) C)) = X 0 := by
    rw [AlgEquiv.symm_apply_eq]
    exact MvPowerSeries.finSuccEquiv_X_zero.symm
  have hexp : e.symm (r : PowerSeries (MvPowerSeries (Fin n) C)) =
      ∑ i ∈ Finset.range N', incl (r.coeff i) * (X 0 : MvPowerSeries (Fin (n + 1)) C) ^ i := by
    conv_lhs => rw [hrsum]
    rw [show ((∑ i ∈ Finset.range N', Polynomial.monomial i (r.coeff i) :
        Polynomial (MvPowerSeries (Fin n) C)) : PowerSeries (MvPowerSeries (Fin n) C)) =
        ∑ i ∈ Finset.range N', PowerSeries.C (r.coeff i) * PowerSeries.X ^ i from by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
        PowerSeries.monomial_eq_C_mul_X_pow]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hX0]
    rfl
  rw [hmk, hexp, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have : Ideal.Quotient.mk I (incl (r.coeff i) * (X 0 : MvPowerSeries (Fin (n + 1)) C) ^ i) =
      r.coeff i • Ideal.Quotient.mk I ((X 0 : MvPowerSeries (Fin (n + 1)) C) ^ i) := by
    rw [Algebra.smul_def, map_mul]; rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨i, Finset.mem_range.mp hi, rfl⟩))


end CarlitzAxSchanuel.Bridge.E19b
