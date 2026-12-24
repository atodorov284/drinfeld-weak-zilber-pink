module

public import DrinfeldWeakZilberPink.Foundations.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Sanity checks for the frozen definitions of `WeakZilberPink.Defs`

Statement audit `goals/weak-zilber-pink/reviews/statement-audit-1.md` (`opus-wzl-audit`,
2026-12-24). These lemmas check that the frozen definitions are not degenerate:

* the empty relation system `lieAll` encodes `L = Lie G^♮` (`subspace = ⊤`, `S_L = Lie G`);
* the full relation system `topRel` encodes `L = 0` (`subspace = ⊥`), and, when all `β_i ≠ 0`
  (true by `lem:separable`), `H_0 = {0}`, so `{0}` is special;
* `0 ∈ H_L` for every `L` (so `specialIdeal` is never the unit ideal);
* `relSysOf x` is the largest relation system satisfied by `x` (`L_x` is well defined);
* the first assertion of `thm:AL`, `Z ⊆ a + S_{L_Z}`, holds by definition of `relSysSet`.
-/

namespace WeakZilberPink

open DenisAxSchanuel

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

namespace ProdModule

theorem form_apply {A : Type*} [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    G.form A lam c v = ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) * v i.1 := by
  simp [form, LinearMap.sum_apply, Algebra.smul_def]

/-- The relations killing a fixed vector form an `E_λ`-subspace: a form in the span of forms
vanishing at `v` vanishes at `v`. -/
theorem form_eq_zero_of_mem_span {A : Type*} [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ)
    (v : Fin G.n → A) (s : Set (G.Idx lam → G.E lam)) (hs : ∀ c ∈ s, G.form A lam c v = 0)
    (c : G.Idx lam → G.E lam) (hc : c ∈ Submodule.span (G.E lam) s) : G.form A lam c v = 0 := by
  induction hc using Submodule.span_induction with
  | mem c hc => exact hs c hc
  | zero => simp [form_apply]
  | add c c' _ _ h h' =>
    rw [form_apply] at h h' ⊢
    simp only [Pi.add_apply, IntermediateField.coe_add, map_add, add_mul,
      Finset.sum_add_distrib, h, h', add_zero]
  | smul e c _ h =>
    rw [form_apply] at h ⊢
    simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul, map_mul, mul_assoc]
    rw [← Finset.mul_sum, h, mul_zero]

theorem mem_subspace_iff (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A]
    (v : Fin G.n → A) : v ∈ R.subspace A ↔ ∀ lam, ∀ c ∈ R.R lam, G.form A lam c v = 0 := by
  simp [RelSys.subspace, Submodule.mem_iInf]

/-! ### `L = Lie G^♮` -/

theorem lieAll_subspace (A : Type*) [CommRing A] [Algebra Kb A] :
    (RelSys.lieAll : G.RelSys).subspace A = ⊤ := by
  refine eq_top_iff.2 fun v _ => (G.mem_subspace_iff _ v).2 fun lam c hc => ?_
  have hc0 : c = 0 := by simpa [RelSys.lieAll] using hc
  subst hc0
  simp [form_apply]

theorem lieAll_lieSet (C : Type*) [Field C] [Algebra Kb C] :
    (RelSys.lieAll : G.RelSys).lieSet C = Set.univ := by
  ext x
  simp [RelSys.lieSet, RelSys.Sat, lieAll_subspace]

/-! ### `L = 0` -/

/-- The full relation system `R_λ = E_λ^{I_λ}`, encoding `L = 0`. -/
def topRel : G.RelSys := ⟨fun _ => ⊤⟩

theorem topRel_subspace (A : Type*) [CommRing A] [Algebra Kb A] :
    (G.topRel).subspace A = ⊥ := by
  classical
  refine eq_bot_iff.2 fun v hv => ?_
  rw [mem_subspace_iff] at hv
  funext i
  have h := hv (G.cd.cls i) (Pi.single (⟨i, rfl⟩ : G.Idx (G.cd.cls i)) 1) (by simp [topRel])
  rw [form_apply, Finset.sum_eq_single (⟨i, rfl⟩ : G.Idx (G.cd.cls i))] at h
  · simpa using h
  · intro j _ hj
    simp [hj]
  · simp

/-! ### `L_x` is well defined -/

theorem relSysOf_sat {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) :
    (G.relSysOf x).Sat x := by
  refine (G.mem_subspace_iff _ _).2 fun lam c hc => ?_
  exact G.form_eq_zero_of_mem_span lam _ _ (fun c hc => hc) c hc

theorem le_relSysOf {A : Type*} [CommRing A] [Algebra Kb A] (R : G.RelSys) (x : Fin G.n → A)
    (hx : R.Sat x) (lam : Fin G.cd.ℓ) : R.R lam ≤ (G.relSysOf x).R lam := fun c hc =>
  Submodule.subset_span ((G.mem_subspace_iff R _).1 hx lam c hc)

/-! ### The first assertion of `thm:AL` is definitional -/

theorem subset_transl_relSysSet {C : Type*} [Field C] [Algebra Kb C] (Z : Set (Fin G.n → C))
    (a : Fin G.n → C) : Z ⊆ transl a ((G.relSysSet Z a).lieSet C) := by
  intro u hu
  refine ⟨u - a, ?_, by simp⟩
  refine (G.mem_subspace_iff _ _).2 fun lam c hc => ?_
  exact G.form_eq_zero_of_mem_span lam _ _
    (fun c (hc : ∀ u ∈ Z, G.form C lam c (G.nu (u - a)) = 0) => hc u hu) c hc

/-! ### `0 ∈ H_L`, and `H_0 = {0}` -/

/-- `m_i ≥ 1`: this follows from the frozen `NormData` (`D^{∘ m} = φ'_T` and `φ'_T` has linear
coefficient `θ ≠ 1`), so `ν` is never degenerate. -/
theorem m_ne_zero (i : Fin G.n) : G.m i ≠ 0 := by
  intro h
  have := congrFun (G.N i).D_pow 0
  rw [show (G.N i).m = 0 from h] at this
  simp only [addCompPowG, addIdG, DrinfeldData.phiCoeffsG, theta] at this
  have h1 : algebraMap (RatFunc Fq) Kb RatFunc.X = algebraMap (RatFunc Fq) Kb 1 := by
    rw [map_one]; exact this.symm
  have h2 := (algebraMap (RatFunc Fq) Kb).injective h1
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap (Polynomial Fq) (RatFunc Fq))] at h2
  have h3 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective Fq h2)
  simp at h3

/-- The maximal ideal of `C⟦X⟧` (kernel of the constant coefficient) is prime. -/
theorem ker_constantCoeff_isPrime (C : Type*) [Field C] :
    (RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin G.n) (R := C))).IsPrime :=
  RingHom.ker_isPrime _

section Special

variable (C : Type*) [Field C] [Algebra Kb C]

theorem expSeries_constantCoeff (i : Fin G.n) :
    MvPowerSeries.constantCoeff (G.expSeries C i) = 0 := by
  classical
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change addX (G.φ i).Q0 (G.expCoeffC C i) i 0 = 0
  unfold addX
  rw [dite_eq_right_iff.2]
  intro h
  exfalso
  revert h
  rintro ⟨k, hk⟩
  have := congrArg (fun m : Fin G.n →₀ ℕ => m i) hk
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at this
  exact (pow_ne_zero k (by
    have : 0 < (G.φ i).Q0 := by
      unfold DrinfeldData.Q0; exact pow_pos Fintype.card_pos _
    omega)) this.symm

/-- `0 ∈ H_L` for every relation system. -/
theorem zero_mem_specialSet (R : G.RelSys) : (0 : Fin G.n → C) ∈ R.specialSet C := by
  classical
  intro f hf
  set 𝔪 := RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin G.n) (R := C))
  have : 𝔪.IsPrime := G.ker_constantCoeff_isPrime C
  have hX : ∀ i, G.xS C 𝔪 i = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.2 (by simp [𝔪, RingHom.mem_ker])
  have hE : ∀ i, G.eS C 𝔪 i = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.2 (by simp [𝔪, RingHom.mem_ker, expSeries_constantCoeff])
  have hsat : R.Sat (G.xS C 𝔪) := by
    have : G.xS C 𝔪 = 0 := funext hX
    rw [RelSys.Sat, this]
    have : G.nu (0 : Fin G.n → SS C G.n 𝔪) = 0 := by
      funext i
      simp only [nu, Pi.zero_apply]
      rw [zero_pow (G.m_ne_zero i), mul_zero]
    rw [this]; exact Submodule.zero_mem _
  have hmem := (Submodule.mem_iInf _).1 hf ⟨𝔪, inferInstance, hsat⟩
  rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom] at hmem
  have h0 : G.eS C 𝔪 = 0 := funext hE
  rw [h0] at hmem
  have : MvPolynomial.eval₂ (algebraMap C (SS C G.n 𝔪)) 0 f =
      algebraMap C (SS C G.n 𝔪) (MvPolynomial.aeval (0 : Fin G.n → C) f) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    congr 1
    funext; simp
  rw [this] at hmem
  exact (algebraMap C (SS C G.n 𝔪)).injective (by rw [hmem, map_zero])

theorem X_dvd_expSeries (i : Fin G.n) : MvPowerSeries.X i ∣ G.expSeries C i := by
  classical
  refine MvPowerSeries.X_dvd_iff.2 fun m hm => ?_
  change addX (G.φ i).Q0 (G.expCoeffC C i) i m = 0
  unfold addX
  rw [dite_eq_right_iff.2]
  intro h
  exfalso
  obtain ⟨k, hk⟩ := h
  rw [hk, Finsupp.single_eq_same] at hm
  exact pow_ne_zero k (by
    have : 0 < (G.φ i).Q0 := by
      unfold DrinfeldData.Q0; exact pow_pos Fintype.card_pos _
    omega) hm

/-- `H_0 = {0}` (the special subgroup of `L = 0`), provided every `β_i ≠ 0` (which follows from
`lem:separable`: nonzero morphisms have nonzero differential). -/
theorem topRel_specialSet (hβ : ∀ i, G.β i ≠ 0) : (G.topRel).specialSet C = {0} := by
  classical
  refine Set.Subset.antisymm (fun y hy => ?_) (Set.singleton_subset_iff.2 (G.zero_mem_specialSet C _))
  have hXi : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin G.n) C) ∈ (G.topRel).specialIdeal C := by
    intro i
    refine (Submodule.mem_iInf _).2 fun 𝔭 => ?_
    obtain ⟨𝔭, h𝔭, hsat⟩ := 𝔭
    rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    have hnu : G.nu (G.xS C 𝔭) = 0 := by
      have := hsat
      rwa [RelSys.Sat, topRel_subspace, Submodule.mem_bot] at this
    have hx : G.xS C 𝔭 i = 0 := by
      have h1 := congrFun hnu i
      simp only [nu, Pi.zero_apply] at h1
      have hβ' : algebraMap Kb (SS C G.n 𝔭) (G.β i) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap Kb (SS C G.n 𝔭)).injective).2 (hβ i)
      exact pow_eq_zero_iff (G.m_ne_zero i) |>.1 ((mul_eq_zero.1 h1).resolve_left hβ')
    have hXmem : MvPowerSeries.X i ∈ 𝔭 := Ideal.Quotient.eq_zero_iff_mem.1 hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_of_dvd _ (G.X_dvd_expSeries C i) hXmem)
  funext i
  have := (MvPolynomial.mem_zeroLocus_iff.1 hy) _ (hXi i)
  simpa using this

/-- `{0}` is a special subgroup (if all `β_i ≠ 0`). -/
theorem isSpecial_zero (hβ : ∀ i, G.β i ≠ 0) : G.IsSpecial C {0} :=
  ⟨G.topRel, (G.topRel_specialSet C hβ).symm⟩

end Special

end ProdModule

end

end WeakZilberPink
