module

public import DrinfeldWeakZilberPink.Proofs.SpecialGeneric

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:structure`(d), first part: `L ↦ H_L` is an inclusion preserving bijection (task S4)

Task S4 of `goals/weak-zilber-pink/STATEMENTS.md` §4 (`opus-wz-s35`). We prove
`specialSet_subset_iff_proof`, the frozen `specialSet_subset_iff`:
`H_L ⊆ H_{L'} ↔ L ⊆ L'`.

* `⇐`: `L ⊆ L'` over `k̄` gives `L ⊗ A ⊆ L' ⊗ A` for every `k̄`-algebra `A` (the relations of `L'`
  are `k̄`-combinations of those of `L`, by the double annihilator), so every formal family on `S_L`
  lies on `S_{L'}` and `I(H_{L'}) ⊆ I(H_L)`.
* `⇒`: `I(H_{L'}) ⊆ I(H_L) = ker (f ↦ f(e_G(x(t))))` (`SpecialGeneric.vanishingIdeal_specialSet`,
  `specialIdeal_eq_ker`), so the formal criterion (`formal_criterion_mp`) gives `ν(x(t)) ∈ L'`. Now
  `ν(x(t)) = ∑_j t_j^M b_j` with `b_j = (β_i a_{j,i}^M)_i`, so every `b_j ∈ L'`, and the `b_j` span `L`
  (`k̄` is perfect: `L = {(β_i u_i^M) | u ∈ V₀}`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace SpecialGeneric

open LieSetProof

variable {G : ProdModule Fq Kb}

/-! ## 1. Monotonicity of `L ⊗ A` -/

/-- The span of the functionals `ℓ · -` for the relation vectors of `L`. -/
def Wsub (R : G.RelSys) : Submodule Kb (Module.Dual Kb (Fin G.n → Kb)) :=
  Submodule.span Kb (dp '' relVecs R)

theorem pairing_eq_dp {A : Type*} [CommRing A] [Algebra Kb A] (v : Fin G.n → A)
    (ℓ : Fin G.n → Kb) :
    pairing v ℓ = ∑ i, algebraMap Kb A (dp ℓ (Pi.single i 1)) * v i := by
  simp only [dp_single]
  rfl

/-- `L ⊆ L'` over `k̄` implies `L ⊗ A ⊆ L' ⊗ A` for every `k̄`-algebra `A`. -/
theorem subspace_mono {R R' : G.RelSys} (h : R.subspace Kb ≤ R'.subspace Kb) (A : Type*)
    [CommRing A] [Algebra Kb A] : R.subspace A ≤ R'.subspace A := by
  intro v hv
  rw [mem_subspace_iff_relVecs] at hv ⊢
  intro ℓ' hℓ'
  have hmem : dp ℓ' ∈ Wsub R := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Wsub R),
      Submodule.mem_dualAnnihilator]
    intro u hu
    rw [Submodule.mem_dualCoannihilator] at hu
    have hu' : u ∈ R.subspace Kb := (mem_subspace_iff_relVecs R u).2 fun ℓ hℓ => by
      have := hu _ (Submodule.subset_span ⟨ℓ, hℓ, rfl⟩)
      change ∑ i, algebraMap Kb Kb (ℓ i) * u i = 0
      simpa [dp, dotProduct] using this
    have := (mem_subspace_iff_relVecs R' u).1 (h hu') ℓ' hℓ'
    change ∑ i, algebraMap Kb Kb (ℓ' i) * u i = 0 at this
    change ℓ' ⬝ᵥ u = 0
    simpa [dotProduct] using this
  rw [pairing_eq_dp]
  generalize dp ℓ' = φ at hmem
  induction hmem using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨ℓ, hℓ, rfl⟩ := hφ
    rw [← pairing_eq_dp]
    exact hv ℓ hℓ
  | zero => simp
  | add φ ψ _ _ h1 h2 =>
    simp only [LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  | smul t φ _ h1 =>
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, h1,
      mul_zero]

variable (C : Type*) [Field C] [Algebra Kb C]

/-- `L ⊆ L'` gives `I(H_{L'}) ⊆ I(H_L)`. -/
theorem specialIdeal_anti {R R' : G.RelSys} (h : R.subspace Kb ≤ R'.subspace Kb) :
    R'.specialIdeal C ≤ R.specialIdeal C := by
  intro f hf
  refine Submodule.mem_iInf _ |>.2 fun 𝔭 => ?_
  exact (Submodule.mem_iInf _).1 hf ⟨𝔭.1, 𝔭.2.1, subspace_mono h _ 𝔭.2.2⟩

theorem specialSet_mono {R R' : G.RelSys} (h : R.subspace Kb ≤ R'.subspace Kb) :
    R.specialSet C ⊆ R'.specialSet C :=
  MvPolynomial.zeroLocus_anti_mono (specialIdeal_anti C h)

/-! ## 2. The vectors `b_j` span `L` -/

/-- `b_j = (β_i a_{j,i}^M)_i ∈ L`. -/
def bvec (R : G.RelSys) (j : Fin R.dim) : Fin G.n → Kb := fun i => G.β i * avec R j i ^ Mexp G

theorem subspace_le_span (R : G.RelSys) :
    R.subspace Kb ≤ Submodule.span Kb (Set.range (bvec R)) := by
  have : CharP Kb (ringChar Fq) := charP_of_alg (Fq := Fq) (Kb := Kb) Kb
  intro w hw
  let u : Fin G.n → Kb := fun i => rootM (G := G) (w i / G.β i)
  have hwu : (fun i => algebraMap Kb Kb (G.β i) * u i ^ Mexp G) = w := by
    funext i
    simp only [u, rootM_pow, Algebra.algebraMap_self, RingHom.id_apply]
    exact mul_div_cancel₀ _ (beta_ne_zero G i)
  have hu : u ∈ V0 R := by
    change (fun i => algebraMap Kb Kb (G.β i) * u i ^ (ringChar Fq ^ Ktot G)) ∈ R.subspace Kb
    rw [show (fun i => algebraMap Kb Kb (G.β i) * u i ^ (ringChar Fq ^ Ktot G)) = w from hwu]
    exact hw
  have hsum := (bas R).sum_repr ⟨u, hu⟩
  have hu' : u = ∑ j, (bas R).repr ⟨u, hu⟩ j • avec R j := by
    have := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at this
    exact this.symm
  have hw' : w = ∑ j, ((bas R).repr ⟨u, hu⟩ j) ^ Mexp G • bvec R j := by
    rw [← hwu]
    funext i
    conv_lhs => rw [hu']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self,
      RingHom.id_apply, bvec, Mexp]
    rw [frob_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, avec]
    ring
  rw [hw']
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- If `x(t)` satisfies `L'`, then `L ⊆ L'`. -/
theorem le_of_sat_genX (R R' : G.RelSys) (h : R'.Sat (genX C R)) :
    R.subspace Kb ≤ R'.subspace Kb := by
  have hC : CharP C (ringChar Fq) := charP_of_alg (Fq := Fq) (Kb := Kb) C
  have := charP_mvPowerSeries (Fq := Fq) C (σ := Fin R.dim) hC
  have hb : ∀ j, bvec R j ∈ R'.subspace Kb := by
    intro j
    rw [FormalCriterion.mem_subspace_iff]
    intro lam c hc
    have h1 := (FormalCriterion.mem_subspace_iff G R' _).1 h lam c hc
    have hnu : G.nu (genX C R) = fun i => ∑ j', MvPowerSeries.C (algebraMap Kb C (bvec R j' i)) *
        MvPowerSeries.X j' ^ Mexp G := by
      funext i
      change algebraMap Kb _ (G.β i) * genX C R i ^ G.m i = _
      rw [genX, genLin, ← pow_mul, mul_comm (eexp G i), m_mul_eexp, frob_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [MvPowerSeries.algebraMap_apply]
      simp only [bvec, mul_pow, map_mul, map_pow]
      ring
    rw [FormalCriterion.form_apply, hnu] at h1
    have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single j (Mexp G))) h1
    rw [map_zero, map_sum] at h2
    have h3 : ∀ i : G.Idx lam, MvPowerSeries.coeff (Finsupp.single j (Mexp G))
        (algebraMap Kb (MvPowerSeries (Fin R.dim) C) (c i : Kb) *
          ∑ j', MvPowerSeries.C (algebraMap Kb C (bvec R j' i.1)) * MvPowerSeries.X j' ^ Mexp G) =
        algebraMap Kb C ((c i : Kb) * bvec R j i.1) := by
      intro i
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul, map_sum]
      simp only [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow,
        Finsupp.single_left_inj (Mexp_pos (G := G)).ne', mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [map_mul]
    simp only [h3, ← map_sum] at h2
    rw [FormalCriterion.form_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact (algebraMap Kb C).injective (h2.trans (map_zero _).symm)
  exact (subspace_le_span R).trans (Submodule.span_le.2 (Set.range_subset_iff.2 hb))

/-- **`lem:structure`(d), first part**, in the form used here. -/
theorem specialSet_subset_iff_aux [IsAlgClosed C] (R R' : G.RelSys) :
    R.specialSet C ⊆ R'.specialSet C ↔ R.subspace Kb ≤ R'.subspace Kb := by
  refine ⟨fun h => ?_, specialSet_mono C⟩
  have hI : R'.specialIdeal C ≤ RingHom.ker (genHom C R) := by
    have := MvPolynomial.vanishingIdeal_anti_mono (k := C) h
    rw [vanishingIdeal_specialSet, vanishingIdeal_specialSet] at this
    exact this.trans (specialIdeal_le_ker C R)
  have : (⊥ : Ideal (MvPowerSeries (Fin R.dim) C)).IsPrime := Ideal.isPrime_bot
  have hsat := formal_criterion_mp G R' (⊥ : Ideal (MvPowerSeries (Fin R.dim) C)) (genX C R)
    (genX_constantCoeff C R) (fun f hf => by
      rw [FormalCriterion.eval₂_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
      exact (RingHom.mem_ker).1 (hI hf))
  refine le_of_sat_genX C R R' ?_
  have h2 := sat_map R' (RingEquiv.quotientBot (MvPowerSeries (Fin R.dim) C)).toRingHom
    (fun k => ?_) hsat
  · simpa using h2
  · rw [← Ideal.Quotient.mk_algebraMap]
    rfl

end SpecialGeneric

/-- **`lem:structure`(d), first part**, the frozen `specialSet_subset_iff`. -/
theorem specialSet_subset_iff_proof (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (R R' : G.RelSys) :
    R.specialSet C ⊆ R'.specialSet C ↔ R.subspace Kb ≤ R'.subspace Kb :=
  SpecialGeneric.specialSet_subset_iff_aux C R R'

end

end WeakZilberPink
