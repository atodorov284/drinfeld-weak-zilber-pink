module

public import DrinfeldWeakZilberPink.Proofs.SpecialSubset
public import DrinfeldWeakZilberPink.Proofs.Intrinsic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Helpers for `lem:structure`(b), (d): `H_L + H_L ⊆ H_L`, `H_{Lie G} = G`, sums

Helpers of `Proofs/SpecialStructure.lean` (`opus-wz-sh1`), see
`goals/weak-zilber-pink/STATEMENTS.md` §4, tasks S3, S4.

* `add_mem_aux` (`specialSet_add_mem`): `H_L + H_L ⊆ H_L`. With `x(t)` the generic family of
  `SpecialGeneric` and `f ∈ I(H_L)`, the substitution `t ↦ t + t'` gives
  `f(e_G(x(t)) + e_G(x(t'))) = 0` in `C⟦t, t'⟧` (`x` and `e_G` are additive). Writing
  `f(Y + Y') = ∑_β c_β(Y) Y'^β` (`shiftPoly`), the coefficient of `t'^γ` shows that
  `P_γ = ∑_β coeff_γ(e_G(x)^β) c_β` lies in `I(H_L)`, so `P_γ(z) = 0` for `z ∈ H_L`. These are the
  coefficients of `f(z + e_G(x(t')))`, so `f(z + Y') ∈ I(H_L)` and `f(z + w) = 0` for `w ∈ H_L`.
* `lieAll_aux` (`specialSet_lieAll`): `I(H_{Lie G}) = 0`, because the family `C⟦X⟧` itself
  satisfies `L = Lie G^♮` and `f(e_G(X)) = 0` forces `f = 0` (initial forms,
  `Intrinsic.le_order_coe_of_le_order_aeval`).
* `image2_add_subset_sumL`: the inclusion `H_L + H_{L'} ⊆ H_{L + L'}`.
* `sumL_subset_image2`: the inclusion `H_{L + L'} ⊆ H_L + H_{L'}` by lying over
  (`exists_preimage_of_isIntegralElem`) for the addition map `H_L × H_{L''} → G`, where `L''` is an
  `E`-rational complement of `L ∩ L'` in `L'` (`exists_relSys_compl`) and the generic family of
  `L + L''` is the sum of those of `L` and `L''` (`comap_prodIdeal_le`), and the finiteness of
  this map, `isIntegralElem_prodIdeal` (`opus-wz-sh3`, following the plan in its docstring with the
  explicit additive `F` of `exists_relation_poly_add` and `g_i(T) = F₀(T e_i)`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

/-! ## Renaming and coefficients in two sets of variables -/

section Rename

variable {C : Type*} [Field C]

/-- Renaming along an embedding is the substitution `X_s ↦ X_{e(s)}`. -/
theorem rename_eq_subst {σ τ : Type*} [Finite σ] (e : σ ↪ τ) (p : MvPowerSeries σ C) :
    MvPowerSeries.rename e p =
      MvPowerSeries.subst (fun s => (MvPowerSeries.X (e s) : MvPowerSeries τ C)) p := by
  classical
  have ha : MvPowerSeries.HasSubst (fun s => (MvPowerSeries.X (e s) : MvPowerSeries τ C)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by simp)
  have hprod : ∀ d : σ →₀ ℕ,
      (d.prod fun s k => (MvPowerSeries.X (e s) : MvPowerSeries τ C) ^ k) =
        MvPowerSeries.monomial (Finsupp.embDomain e d) 1 := by
    intro d
    rw [Finsupp.embDomain_eq_mapDomain, ← MvPowerSeries.rename_monomial,
      MvPowerSeries.monomial_one_eq, map_finsuppProd]
    simp only [map_pow, MvPowerSeries.rename_X]
  ext μ
  rw [MvPowerSeries.coeff_subst ha]
  simp_rw [hprod, MvPowerSeries.coeff_monomial]
  by_cases h : μ ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d0, rfl⟩ := h
    rw [← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename,
      finsum_eq_single _ d0]
    · simp
    · intro d hd
      rw [if_neg, smul_zero]
      intro h'
      exact hd (Finsupp.embDomain_injective e h').symm
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ h]
    refine (finsum_eq_zero_of_forall_eq_zero fun d => ?_).symm
    rw [if_neg, smul_zero]
    rintro rfl
    exact h ⟨d, (Finsupp.embDomain_eq_mapDomain e d).symm⟩

/-- Coefficients of a product of series in disjoint sets of variables. -/
theorem coeff_rename_inl_mul_inr {σ : Type*} (a b : MvPowerSeries σ C) (δ γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) δ +
        Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) γ)
      (MvPowerSeries.rename (Function.Embedding.inl : σ ↪ σ ⊕ σ) a *
        MvPowerSeries.rename (Function.Embedding.inr : σ ↪ σ ⊕ σ) b) =
      MvPowerSeries.coeff δ a * MvPowerSeries.coeff γ b := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single
    (Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ) δ,
      Finsupp.embDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ) γ)]
  · simp only [MvPowerSeries.coeff_embDomain_rename]
  · rintro ⟨p1, p2⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p1 ∈ Set.range (Finsupp.mapDomain (Function.Embedding.inl : σ ↪ σ ⊕ σ))
    · by_cases h2 : p2 ∈ Set.range (Finsupp.mapDomain (Function.Embedding.inr : σ ↪ σ ⊕ σ))
      · exfalso
        obtain ⟨δ1, rfl⟩ := h1
        obtain ⟨γ2, rfl⟩ := h2
        apply hne
        rw [← Finsupp.embDomain_eq_mapDomain, ← Finsupp.embDomain_eq_mapDomain] at hp ⊢
        have hδ : δ1 = δ := by
          ext j
          have := congrArg (fun F => F (Sum.inl j)) hp
          simpa [Finsupp.embDomain_notin_range] using this
        have hγ : γ2 = γ := by
          ext j
          have := congrArg (fun F => F (Sum.inr j)) hp
          simpa [Finsupp.embDomain_notin_range] using this
        rw [hδ, hγ]
      · rw [MvPowerSeries.coeff_rename_eq_zero _ _ h2, mul_zero]
    · rw [MvPowerSeries.coeff_rename_eq_zero _ _ h1, zero_mul]
  · intro h
    exfalso
    exact h (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp only))

/-- `f(Y + Y')` as a polynomial in `Y'` with coefficients in `C[Y]`. -/
def shiftPoly {n : ℕ} (f : MvPolynomial (Fin n) C) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n) C) :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i) f

/-- `f(u + v) = ∑_β c_β(u) v^β`. -/
theorem aeval_add_eq_eval₂_shiftPoly {n : ℕ} {S : Type*} [CommRing S] [Algebra C S]
    (f : MvPolynomial (Fin n) C) (u v : Fin n → S) :
    MvPolynomial.aeval (u + v) f =
      MvPolynomial.eval₂ (MvPolynomial.aeval u).toRingHom v (shiftPoly f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [shiftPoly, MvPolynomial.algebraMap_eq]
  | add f g hf hg =>
    simp only [shiftPoly] at hf hg ⊢
    rw [map_add, map_add, MvPolynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    simp only [shiftPoly] at hf ⊢
    rw [map_mul, map_mul, MvPolynomial.eval₂_mul, hf]
    simp [MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C]

/-- **Lying over for a polynomial map.** Let `φ : C[κ] → C[ι]` be a `C`-algebra map (the map
`w ↦ (φ(X_k)(w))_k` on points) and `J ⊆ C[ι]` an ideal such that `C[ι] ⧸ J` is integral over
`C[κ]`. If `φ⁻¹(J) ⊆ I`, every point of `V(I)` is the image of a point of `V(J)`. -/
theorem exists_preimage_of_isIntegralElem {ι κ : Type*} [Finite ι] [Finite κ] [IsAlgClosed C]
    (φ : MvPolynomial κ C →ₐ[C] MvPolynomial ι C) (J : Ideal (MvPolynomial ι C))
    (I : Ideal (MvPolynomial κ C)) (hI : J.comap φ ≤ I)
    (hint : ∀ i : ι, ((Ideal.Quotient.mk J).comp φ.toRingHom).IsIntegralElem
      (Ideal.Quotient.mk J (MvPolynomial.X i)))
    {z : κ → C} (hz : z ∈ MvPolynomial.zeroLocus C I) :
    ∃ w ∈ MvPolynomial.zeroLocus C J, ∀ k, MvPolynomial.aeval w (φ (MvPolynomial.X k)) = z k := by
  classical
  let R := MvPolynomial κ C
  let S := MvPolynomial ι C ⧸ J
  let f : R →+* S := (Ideal.Quotient.mk J).comp φ.toRingHom
  letI : Algebra R S := f.toAlgebra
  have hfK : ∀ k : C, f (MvPolynomial.C k) = Ideal.Quotient.mk J (MvPolynomial.C k) := by
    intro k
    show Ideal.Quotient.mk J (φ (MvPolynomial.C k)) = _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  haveI : Algebra.IsIntegral R S := by
    constructor
    intro s
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [← hfK]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hint i)
  have hker : RingHom.ker (algebraMap R S) ≤ MvPolynomial.vanishingIdeal C {z} := by
    intro g hg
    rw [RingHom.mem_ker] at hg
    have hg' : g ∈ J.comap φ := by
      rw [Ideal.mem_comap]; exact Ideal.Quotient.eq_zero_iff_mem.mp hg
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hz g (hI hg')
  haveI : (MvPolynomial.vanishingIdeal C {z} : Ideal R).IsMaximal :=
    MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨z, rfl⟩
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
  haveI : (Q.comap (Ideal.Quotient.mk J)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨b, hb⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp this
  refine ⟨b, fun g hg => ?_, fun k => ?_⟩
  · have hgQ : g ∈ Q.comap (Ideal.Quotient.mk J) := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hg]; exact Q.zero_mem
    rw [hb, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hgQ
    exact hgQ
  · have hmem : (MvPolynomial.X k - MvPolynomial.C (z k) : R) ∈
        MvPolynomial.vanishingIdeal C {z} := by
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
    rw [← hQ] at hmem
    have h2 : φ (MvPolynomial.X k - MvPolynomial.C (z k)) ∈
        Q.comap (Ideal.Quotient.mk J) := hmem
    rw [hb, MvPolynomial.mem_vanishingIdeal_singleton_iff] at h2
    simpa [sub_eq_zero] using h2

end Rename

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace SpecialGeneric

open LieSetProof

variable {G : ProdModule Fq Kb}
variable (C : Type*) [Field C] [Algebra Kb C]

/-! ## Substitutions into the generic family -/

theorem subst_genX {τ : Type*} (R : G.RelSys) (a : Fin R.dim → MvPowerSeries τ C)
    (ha : ∀ j, MvPowerSeries.constantCoeff (a j) = 0) (i : Fin G.n) :
    MvPowerSeries.subst a (genX C R i) =
      (∑ j, MvPowerSeries.C (algebraMap Kb C (avec R j i)) * a j) ^ eexp G i := by
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  rw [← MvPowerSeries.coe_substAlgHom hs, genX, genLin, map_pow, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, MvPowerSeries.substAlgHom_X,
    ← MvPowerSeries.c_eq_algebraMap]

theorem subst_genE {τ : Type*} (R : G.RelSys) (a : Fin R.dim → MvPowerSeries τ C)
    (ha : ∀ j, MvPowerSeries.constantCoeff (a j) = 0) (i : Fin G.n) :
    MvPowerSeries.subst a (genE C R i) =
      G.expSubst C i (MvPowerSeries.subst a (genX C R i)) := by
  rw [genE, expSubst, expSubst]
  exact FormalCriterion.subst_addSubst _ (G.two_le_Q0 i) _ a ha (genX_constantCoeff C R i)

/-- The substitution `t ↦ t + t'`. -/
def addVars (R : G.RelSys) : Fin R.dim → MvPowerSeries (Fin R.dim ⊕ Fin R.dim) C :=
  fun j => MvPowerSeries.X (Sum.inl j) + MvPowerSeries.X (Sum.inr j)

theorem addVars_constantCoeff (R : G.RelSys) (j : Fin R.dim) :
    MvPowerSeries.constantCoeff (addVars C R j) = 0 := by
  simp [addVars]

/-- `e_G(x(t + t')) = e_G(x(t)) + e_G(x(t'))`. -/
theorem subst_addVars_genE (R : G.RelSys) (i : Fin G.n) :
    MvPowerSeries.subst (addVars C R) (genE C R i) =
      MvPowerSeries.rename (Function.Embedding.inl : Fin R.dim ↪ Fin R.dim ⊕ Fin R.dim)
          (genE C R i) +
        MvPowerSeries.rename (Function.Embedding.inr : Fin R.dim ↪ Fin R.dim ⊕ Fin R.dim)
          (genE C R i) := by
  have : Fact (ringChar Fq).Prime := ⟨prime_ringChar (Fq := Fq)⟩
  have : CharP C (ringChar Fq) := charP_of_alg (Fq := Fq) (Kb := Kb) C
  rw [rename_eq_subst, rename_eq_subst, subst_genE C R _ (addVars_constantCoeff C R),
    subst_genE C R _ (fun j => by simp), subst_genE C R _ (fun j => by simp),
    ← ProdModule.expSubst_add]
  congr 1
  rw [subst_genX C R _ (addVars_constantCoeff C R), subst_genX C R _ (fun j => by simp),
    subst_genX C R _ (fun j => by simp), eexp]
  simp only [addVars, mul_add, Finset.sum_add_distrib, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply]
  exact add_pow_char_pow_mvPowerSeries (ringChar Fq) _ _ _

/-! ## `H_L + H_L ⊆ H_L` -/

theorem add_mem_aux (R : G.RelSys) {z w : Fin G.n → C}
    (hz : z ∈ R.specialSet C) (hw : w ∈ R.specialSet C) : z + w ∈ R.specialSet C := by
  classical
  intro f hf
  rw [specialIdeal_eq_ker, RingHom.mem_ker] at hf
  set P := shiftPoly f with hPdef
  let E : (Fin G.n →₀ ℕ) → MvPowerSeries (Fin R.dim) C := fun β => ∏ i, genE C R i ^ β i
  let Ψ1 := MvPowerSeries.rename (R := C)
    (Function.Embedding.inl : Fin R.dim ↪ Fin R.dim ⊕ Fin R.dim)
  let Ψ2 := MvPowerSeries.rename (R := C)
    (Function.Embedding.inr : Fin R.dim ↪ Fin R.dim ⊕ Fin R.dim)
  have hcomp : ∀ {σ τ : Type} (φ : MvPowerSeries σ C →ₐ[C] MvPowerSeries τ C)
      (e : Fin G.n → MvPowerSeries σ C) (g : MvPolynomial (Fin G.n) C),
      φ (MvPolynomial.aeval e g) = MvPolynomial.aeval (fun i => φ (e i)) g := by
    intro σ τ φ e g
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  -- Step 1: `f(e_G(x(t)) + e_G(x(t'))) = 0`, coefficientwise.
  have hV : ∀ δ γ : Fin R.dim →₀ ℕ, ∑ β ∈ P.support,
      MvPowerSeries.coeff δ (genHom C R (P.coeff β)) * MvPowerSeries.coeff γ (E β) = 0 := by
    intro δ γ
    have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero (addVars_constantCoeff C R)
    have h0 := congrArg (MvPowerSeries.substAlgHom hs) hf
    rw [map_zero, genHom, hcomp] at h0
    simp only [MvPowerSeries.coe_substAlgHom, subst_addVars_genE] at h0
    rw [show (fun i => Ψ1 (genE C R i) + Ψ2 (genE C R i)) =
      (fun i => Ψ1 (genE C R i)) + (fun i => Ψ2 (genE C R i)) from rfl,
      aeval_add_eq_eval₂_shiftPoly, MvPolynomial.eval₂_eq'] at h0
    have h1 := congrArg (MvPowerSeries.coeff
      (Finsupp.embDomain (Function.Embedding.inl : Fin R.dim ↪ Fin R.dim ⊕ Fin R.dim) δ +
        Finsupp.embDomain (Function.Embedding.inr : Fin R.dim ↪ Fin R.dim ⊕ Fin R.dim) γ)) h0
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h2 : (MvPolynomial.aeval fun i => Ψ1 (genE C R i)).toRingHom (P.coeff β) =
        Ψ1 (genHom C R (P.coeff β)) := by
      rw [genHom, hcomp]; rfl
    have h3 : ∏ i, Ψ2 (genE C R i) ^ β i = Ψ2 (E β) := by
      simp only [E, map_prod, map_pow]
    rw [h2, h3, coeff_rename_inl_mul_inr]
  -- Step 2: `P_γ = ∑_β coeff_γ(E_β) c_β ∈ I(H_L)`.
  have hP : ∀ γ : Fin R.dim →₀ ℕ,
      (∑ β ∈ P.support, MvPowerSeries.coeff γ (E β) • P.coeff β) ∈ R.specialIdeal C := by
    intro γ
    rw [specialIdeal_eq_ker, RingHom.mem_ker]
    ext δ
    rw [map_sum, map_sum, map_zero, ← hV δ γ]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  -- Step 3: `f(z + Y') ∈ I(H_L)`.
  let h : MvPolynomial (Fin G.n) C :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (z i) + MvPolynomial.X i) f
  have hh : h ∈ R.specialIdeal C := by
    rw [specialIdeal_eq_ker, RingHom.mem_ker, genHom]
    have h1 : MvPolynomial.aeval (genE C R) h = MvPolynomial.aeval
        ((fun i => algebraMap C (MvPowerSeries (Fin R.dim) C) (z i)) + genE C R) f := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 2
      funext i
      simp
    rw [h1, aeval_add_eq_eval₂_shiftPoly, MvPolynomial.eval₂_eq']
    ext γ
    rw [map_sum, map_zero]
    have h2 := hz _ (hP γ)
    rw [map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h3 : (MvPolynomial.aeval fun i => algebraMap C (MvPowerSeries (Fin R.dim) C) (z i)).toRingHom
        (P.coeff β) = MvPowerSeries.C (MvPolynomial.aeval z (P.coeff β)) := by
      change MvPolynomial.aeval (algebraMap C (MvPowerSeries (Fin R.dim) C) ∘ z) (P.coeff β) = _
      rw [MvPolynomial.aeval_algebraMap_apply, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [h3, MvPowerSeries.coeff_C_mul, map_smul, smul_eq_mul, mul_comm]
  have h4 := hw h hh
  rw [← h4, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp [add_comm]

/-! ## `H_{Lie G} = G` -/

theorem lieAll_sat (A : Type*) [CommRing A] [Algebra Kb A] (x : Fin G.n → A) :
    (RelSys.lieAll : G.RelSys).Sat x := by
  rw [RelSys.Sat, FormalCriterion.mem_subspace_iff]
  intro lam c hc
  have hc0 : c = 0 := hc
  subst hc0
  simp [FormalCriterion.form_apply]

theorem lieAll_aux [IsAlgClosed C] :
    (RelSys.lieAll : G.RelSys).specialSet C = Set.univ := by
  have := isDomain_mvPowerSeries C (Fin G.n)
  refine Set.eq_univ_of_forall fun z f hf => ?_
  have hmem := (Submodule.mem_iInf _).1 hf ⟨⊥, Ideal.isPrime_bot, lieAll_sat _ _⟩
  rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, Intrinsic.eval_eS_eq,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at hmem
  have hk : ∀ k : ℕ, (k : ℕ∞) ≤ (f : MvPowerSeries (Fin G.n) C).order := fun k =>
    Intrinsic.le_order_coe_of_le_order_aeval (G.expSeries C)
      (Intrinsic.two_le_order_expSeries_sub G) f k (by rw [hmem, MvPowerSeries.order_zero]; exact le_top)
  have htop : (f : MvPowerSeries (Fin G.n) C).order = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun k => hk k
  rw [MvPowerSeries.order_eq_top_iff, MvPolynomial.coe_eq_zero_iff] at htop
  rw [htop, map_zero]

/-! ## `H_L + H_{L'} ⊆ H_{L + L'}` -/

theorem image2_add_subset_sumL (R R' : G.RelSys) :
    Set.image2 (· + ·) (R.specialSet C) (R'.specialSet C) ⊆ (R.sumL R').specialSet C := by
  rintro _ ⟨z, hz, w, hw, rfl⟩
  have h := subspace_interL_sumL_general R R'
  exact add_mem_aux C _ (specialSet_mono C (h.2 ▸ le_sup_left) hz)
    (specialSet_mono C (h.2 ▸ le_sup_right) hw)

/-! ## `H_{L + L'} ⊆ H_L + H_{L'}`: reduction to lying over -/

/-- The ideal of `H_L × H_{L'}` in `C[Y, Y']` (`Y = X ∘ inl`, `Y' = X ∘ inr`). -/
def prodIdeal (R R' : G.RelSys) : Ideal (MvPolynomial (Fin G.n ⊕ Fin G.n) C) :=
  (R.specialIdeal C).map (MvPolynomial.rename Sum.inl) ⊔
    (R'.specialIdeal C).map (MvPolynomial.rename Sum.inr)

/-- The addition map `Y ↦ Y + Y'` on coordinate rings. -/
def addMap (G : ProdModule Fq Kb) :
    MvPolynomial (Fin G.n) C →ₐ[C] MvPolynomial (Fin G.n ⊕ Fin G.n) C :=
  MvPolynomial.aeval fun k => MvPolynomial.X (Sum.inl k) + MvPolynomial.X (Sum.inr k)

/-- `V₀(L + L'') ⊆ V₀(L) + V₀(L'')`: the twist `u ↦ (β_i u_i^M)` is additive and bijective. -/
theorem V0_sumL_le (R R'' : G.RelSys) : V0 (R.sumL R'') ≤ V0 R ⊔ V0 R'' := by
  intro u hu
  have hv : (fun i => algebraMap Kb Kb (G.β i) * u i ^ (ringChar Fq ^ Ktot G)) ∈
      (R.sumL R'').subspace Kb := hu
  rw [(subspace_interL_sumL_general R R'').2, Submodule.mem_sup] at hv
  obtain ⟨v1, hv1, v2, hv2, hsum⟩ := hv
  let u1 : Fin G.n → Kb := fun i => rootM (G := G) (v1 i / G.β i)
  let u2 : Fin G.n → Kb := fun i => rootM (G := G) (v2 i / G.β i)
  have hr : ∀ (v : Fin G.n → Kb) (i : Fin G.n),
      algebraMap Kb Kb (G.β i) * rootM (G := G) (v i / G.β i) ^ (ringChar Fq ^ Ktot G) = v i := by
    intro v i
    rw [show ringChar Fq ^ Ktot G = Mexp G from rfl, rootM_pow, Algebra.algebraMap_self,
      RingHom.id_apply, mul_div_cancel₀ _ (beta_ne_zero G i)]
  have h1 : u1 ∈ V0 R := by
    change (fun i => algebraMap Kb Kb (G.β i) * u1 i ^ (ringChar Fq ^ Ktot G)) ∈ R.subspace Kb
    convert hv1 using 1
    funext i
    exact hr v1 i
  have h2 : u2 ∈ V0 R'' := by
    change (fun i => algebraMap Kb Kb (G.β i) * u2 i ^ (ringChar Fq ^ Ktot G)) ∈ R''.subspace Kb
    convert hv2 using 1
    funext i
    exact hr v2 i
  have hu12 : u = u1 + u2 := by
    funext i
    apply frob_injective (Fq := Fq) (Kb := Kb) (C := Kb) (Ktot G)
    apply mul_left_cancel₀ (beta_ne_zero G i)
    have := congrFun hsum i
    simp only [Pi.add_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
    simp only [Pi.add_apply, frob_add (Fq := Fq) (Kb := Kb), mul_add]
    have e1 := hr v1 i
    have e2 := hr v2 i
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at e1 e2
    rw [e1, e2, this]
  rw [hu12]
  exact Submodule.add_mem_sup h1 h2

/-- **Parametrization.** A polynomial `f` with `f(Y + Y') ∈ I(H_L × H_{L''})` vanishes on
`H_{L + L''}`: with `a_j(L + L'') = u_j + u'_j`, `u_j ∈ V₀(L)`, `u'_j ∈ V₀(L'')`, we get
`e_G(x_{L+L''}(t)) = e_G(x_L(s(t))) + e_G(x_{L''}(s'(t)))` for linear `s, s'`. -/
theorem comap_prodIdeal_le (R R'' : G.RelSys) :
    (prodIdeal C R R'').comap (addMap C G) ≤ (R.sumL R'').specialIdeal C := by
  classical
  have : Fact (ringChar Fq).Prime := ⟨prime_ringChar (Fq := Fq)⟩
  have : CharP C (ringChar Fq) := charP_of_alg (Fq := Fq) (Kb := Kb) C
  intro f hf
  rw [Ideal.mem_comap] at hf
  set S := R.sumL R'' with hSdef
  have hdec : ∀ j : Fin S.dim, ∃ b : Fin R.dim → Kb, ∃ b' : Fin R''.dim → Kb,
      avec S j = ∑ k, b k • avec R k + ∑ k, b' k • avec R'' k := by
    intro j
    obtain ⟨u1, hu1, u2, hu2, hsum⟩ := Submodule.mem_sup.1 (V0_sumL_le R R'' (avec_mem S j))
    refine ⟨(bas R).repr ⟨u1, hu1⟩, (bas R'').repr ⟨u2, hu2⟩, ?_⟩
    rw [← hsum]
    congr 1
    · have := congrArg Subtype.val ((bas R).sum_repr ⟨u1, hu1⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    · have := congrArg Subtype.val ((bas R'').sum_repr ⟨u2, hu2⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
  choose b b' hb using hdec
  let s : Fin R.dim → MvPowerSeries (Fin S.dim) C := fun k =>
    ∑ j, MvPowerSeries.C (algebraMap Kb C (b j k)) * MvPowerSeries.X j
  let s' : Fin R''.dim → MvPowerSeries (Fin S.dim) C := fun k =>
    ∑ j, MvPowerSeries.C (algebraMap Kb C (b' j k)) * MvPowerSeries.X j
  have hs : ∀ k, MvPowerSeries.constantCoeff (s k) = 0 := fun k => by simp [s]
  have hs' : ∀ k, MvPowerSeries.constantCoeff (s' k) = 0 := fun k => by simp [s']
  have hX : ∀ i, genX C S i =
      MvPowerSeries.subst s (genX C R i) + MvPowerSeries.subst s' (genX C R'' i) := by
    intro i
    rw [subst_genX C R s hs, subst_genX C R'' s' hs', genX, genLin, eexp,
      ← add_pow_char_pow_mvPowerSeries]
    congr 1
    simp only [hb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum,
      map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, s, s', Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hE : ∀ i, genE C S i =
      MvPowerSeries.subst s (genE C R i) + MvPowerSeries.subst s' (genE C R'' i) := by
    intro i
    rw [subst_genE C R s hs, subst_genE C R'' s' hs', ← ProdModule.expSubst_add, genE, hX]
  let Ev : MvPolynomial (Fin G.n ⊕ Fin G.n) C →ₐ[C] MvPowerSeries (Fin S.dim) C :=
    MvPolynomial.aeval (Sum.elim (fun k => MvPowerSeries.subst s (genE C R k))
      (fun k => MvPowerSeries.subst s' (genE C R'' k)))
  have hvan : ∀ (R₀ : G.RelSys) (a : Fin R₀.dim → MvPowerSeries (Fin S.dim) C)
      (ha : ∀ k, MvPowerSeries.constantCoeff (a k) = 0) (g : MvPolynomial (Fin G.n) C),
      g ∈ R₀.specialIdeal C →
        MvPolynomial.aeval (fun k => MvPowerSeries.subst a (genE C R₀ k)) g = 0 := by
    intro R₀ a ha g hg
    rw [specialIdeal_eq_ker, RingHom.mem_ker] at hg
    have h0 := congrArg (MvPowerSeries.substAlgHom
      (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)) hg
    rw [map_zero, genHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h0
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPowerSeries.coe_substAlgHom] using h0
  have hEv : prodIdeal C R R'' ≤ RingHom.ker Ev := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change Ev (MvPolynomial.rename Sum.inl g) = 0
      rw [MvPolynomial.aeval_rename]
      exact hvan R s hs g hg
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change Ev (MvPolynomial.rename Sum.inr g) = 0
      rw [MvPolynomial.aeval_rename]
      exact hvan R'' s' hs' g hg
  have h1 := hEv hf
  rw [RingHom.mem_ker, addMap, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h1
  rw [specialIdeal_eq_ker, RingHom.mem_ker, genHom, ← h1]
  congr 2
  funext i
  simp [Ev, hE]

/-- **Complement.** There is an `E`-rational `L'' ⊆ L'` with `L' ⊆ L + L''` and
`L ∩ L'' = 0` (blockwise complement of `L ∩ L'` in `L'`, in terms of relation systems). -/
theorem exists_relSys_compl (R R' : G.RelSys) :
    ∃ R'' : G.RelSys, R''.subspace Kb ≤ R'.subspace Kb ∧
      R'.subspace Kb ≤ R.subspace Kb ⊔ R''.subspace Kb ∧
      R.subspace Kb ⊓ R''.subspace Kb = ⊥ ∧ ∀ lam, R.R lam ⊔ R''.R lam = ⊤ := by
  classical
  choose W hW using fun lam => Submodule.exists_isCompl (R.R lam ⊔ R'.R lam)
  let R'' : G.RelSys := ⟨fun lam => R'.R lam ⊔ W lam⟩
  have htop : ∀ lam, R.R lam ⊔ R''.R lam = ⊤ := by
    intro lam
    change R.R lam ⊔ (R'.R lam ⊔ W lam) = ⊤
    rw [← sup_assoc]
    exact (hW lam).sup_eq_top
  refine ⟨R'', G.subspace_anti (fun lam => le_sup_left) Kb, ?_, ?_, htop⟩
  · rw [← (subspace_interL_sumL_general R R'').2]
    refine G.subspace_anti (fun lam => ?_) Kb
    intro x hx
    obtain ⟨hxR, hx⟩ := Submodule.mem_inf.1 hx
    obtain ⟨r', hr', w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    have hw' : w ∈ R.R lam ⊔ R'.R lam := by
      have : w = (r' + w) - r' := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxR) (Submodule.mem_sup_right hr')
    have hw0 : w = 0 := (Submodule.disjoint_def.1 (hW lam).disjoint) w hw' hw
    rw [hw0, add_zero]
    exact hr'
  · rw [← G.subspace_interL]
    have hcard : (R.interL R'').card = G.n := by
      rw [RelSys.card]
      refine Eq.trans (Finset.sum_congr rfl fun lam _ => ?_) G.sum_card_Idx
      rw [show (R.interL R'').R lam = ⊤ from htop lam, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hdim := (R.interL R'').dim_add_card
    rw [hcard] at hdim
    exact Submodule.finrank_eq_zero.1 (by rw [← RelSys.dim]; omega)

/-! ## Finiteness of the addition map (`opus-wz-sh3`) -/

/-- Additive polynomials `∑_j b_j z^{Q^j}` are additive in characteristic `p`, `Q = p^s`. -/
theorem apE_add_char {Kb' : Type*} [Field Kb'] (C' : Type*) [Field C'] [Algebra Kb' C']
    {S : Type*} [CommRing S] [Algebra C' S] (p : ℕ) [Fact p.Prime] [CharP S p] {Q : ℕ}
    (hQ : ∃ s, Q = p ^ s) (b : ℕ → Kb') (B : ℕ) (z w : S) :
    FormalCriterion.apE C' S Q b B (z + w) =
      FormalCriterion.apE C' S Q b B z + FormalCriterion.apE C' S Q b B w := by
  obtain ⟨s, rfl⟩ := hQ
  simp only [FormalCriterion.apE, ← pow_mul, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

/-- A monic relation from a nonconstant one-variable polynomial over the base field. -/
theorem isIntegralElem_of_aeval_eq {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Nontrivial A] (f : A →ₐ[K] B) {b : B} (g : Polynomial K)
    (hg : 0 < g.natDegree) (a : A) (h : Polynomial.aeval b g = f a) :
    f.toRingHom.IsIntegralElem b := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg0
  set g' := Polynomial.C g.leadingCoeff⁻¹ * g with hg'
  have hm : g'.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hdeg : g'.natDegree = g.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlc)
  refine ⟨g'.map (algebraMap K A) - Polynomial.C (algebraMap K A g.leadingCoeff⁻¹ * a), ?_, ?_⟩
  · refine (hm.map _).sub_of_left ?_
    rw [hm.degree_map]
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    exact Polynomial.natDegree_pos_iff_degree_pos.1 (hdeg ▸ hg)
  · have hc : f.toRingHom.comp (algebraMap K A) = algebraMap K B := by ext; simp
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_map, Polynomial.eval₂_C, hc,
      ← Polynomial.aeval_def, hg', map_mul, Polynomial.aeval_C, h, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, AlgHom.commutes, sub_self]

/-- `exists_relation_poly` with the additivity of the explicit polynomial `F`. -/
theorem exists_relation_poly_add (lam : Fin G.cd.ℓ) (c' : G.Idx lam → Kb)
    (hc' : ∀ i, c' i ∈ endDiffs (G.cd.ψ lam)) :
    ∃ F : MvPolynomial (Fin G.n) C, (∀ {N : ℕ} (y : Fin G.n → MvPowerSeries (Fin N) C),
      (∀ i, MvPowerSeries.constantCoeff (y i) = 0) →
      MvPolynomial.aeval (fun j => G.expSubst C j (y j)) F =
        DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.cd.ψ lam))
          (∑ i : G.Idx lam, MvPowerSeries.C (algebraMap Kb C (c' i * G.β i.1)) *
            y i.1 ^ G.m i.1)) ∧
      ∀ u v : Fin G.n → MvPolynomial (Fin G.n ⊕ Fin G.n) C,
        MvPolynomial.aeval (u + v) F = MvPolynomial.aeval u F + MvPolynomial.aeval v F := by
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  choose bb hbb hbb0 using hc'
  choose Bb hBb using fun i => (hbb i).2.2.1
  have hQm : ∀ i : G.Idx lam, IsMorphG (G.N i.1).φnat (G.cd.ψ lam) (G.cd.iso i.1) := by
    intro i
    have h := G.cd.iso_morph i.1
    rwa [i.2] at h
  choose BQ hBQ using fun i : G.Idx lam => (hQm i).2.2.1
  choose BP hBP using fun i : Fin G.n => (G.N i).P_morph.2.2.1
  choose km hkm using FormalCriterion.m_eq_pow G
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, hcard⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  let A := MvPolynomial (Fin G.n) C
  refine ⟨∑ i : G.Idx lam, FormalCriterion.apE C A (Fintype.card Fq) (bb i) (Bb i)
    (FormalCriterion.apE C A (Fintype.card Fq) (G.cd.iso i.1) (BQ i)
      ((FormalCriterion.apE C A (Fintype.card Fq) (G.N i.1).P (BP i.1) (MvPolynomial.X i.1)) ^
        G.m i.1)), ?_, ?_⟩
  · intro N y hy
    rw [map_sum, addSubst_sum_arg]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm0 : G.m i.1 ≠ 0 := by rw [hkm]; exact pow_ne_zero _ hp.ne_zero
    have hy0 : MvPowerSeries.constantCoeff (y i.1 ^ G.m i.1) = 0 := by
      rw [map_pow, hy, zero_pow hm0]
    have hy1 : MvPowerSeries.constantCoeff
        (MvPowerSeries.C (algebraMap Kb C (G.cd.iso i.1 0)) * y i.1 ^ G.m i.1) = 0 := by
      rw [map_mul, hy0, mul_zero]
    have hn : (DenisAxSchanuel.addSubst (Fintype.card Fq)
        (FormalCriterion.eC (C := C) (G.N i.1).φ') (y i.1)) ^ G.m i.1 =
        DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.N i.1).φnat)
          (y i.1 ^ G.m i.1) := FormalCriterion.addSubst_nat (G.N i.1) (hkm i.1) (hy i.1)
    rw [FormalCriterion.apE_map, FormalCriterion.apE_map, map_pow, FormalCriterion.apE_map,
      MvPolynomial.aeval_X, FormalCriterion.expSubst_eq,
      FormalCriterion.apE_addSubst_morph (G.N i.1).P_morph (hBP i.1) (hy i.1), (G.N i.1).P_zero,
      map_one, map_one, one_mul, hn,
      FormalCriterion.apE_addSubst_morph (hQm i) (hBQ i) hy0,
      FormalCriterion.apE_addSubst_morph (hbb i) (hBb i) hy1, hbb0,
      ← mul_assoc, ← map_mul, ← map_mul]
    rfl
  · intro u v
    have : Fact (ringChar Fq).Prime := ⟨hp⟩
    have : CharP C (ringChar Fq) := LieSetProof.charP_of_alg (Fq := Fq) (Kb := Kb) C
    have hq : ∃ s, Fintype.card Fq = ringChar Fq ^ s := ⟨n', hcard⟩
    rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev : ∀ w : Fin G.n → MvPolynomial (Fin G.n ⊕ Fin G.n) C,
        MvPolynomial.aeval w (FormalCriterion.apE C A (Fintype.card Fq) (bb i) (Bb i)
          (FormalCriterion.apE C A (Fintype.card Fq) (G.cd.iso i.1) (BQ i)
            ((FormalCriterion.apE C A (Fintype.card Fq) (G.N i.1).P (BP i.1)
              (MvPolynomial.X i.1)) ^ G.m i.1))) =
        FormalCriterion.apE C _ (Fintype.card Fq) (bb i) (Bb i)
          (FormalCriterion.apE C _ (Fintype.card Fq) (G.cd.iso i.1) (BQ i)
            ((FormalCriterion.apE C _ (Fintype.card Fq) (G.N i.1).P (BP i.1) (w i.1)) ^
              G.m i.1)) := by
      intro w
      rw [FormalCriterion.apE_map, FormalCriterion.apE_map, map_pow, FormalCriterion.apE_map,
        MvPolynomial.aeval_X]
    rw [hev, hev, hev, Pi.add_apply, apE_add_char C (ringChar Fq) hq, hkm, add_pow_char_pow,
      ← hkm, apE_add_char C (ringChar Fq) hq, apE_add_char C (ringChar Fq) hq]

/-- A polynomial vanishing at `e_G(X)` lies in every `I(H_L)`. -/
theorem mem_specialIdeal_of_aeval_eq_zero (R : G.RelSys) (f : MvPolynomial (Fin G.n) C)
    (hf : MvPolynomial.aeval (G.expSeries C) f = 0) : f ∈ R.specialIdeal C := by
  refine Submodule.mem_iInf _ |>.2 fun 𝔭' => ?_
  rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
    show G.eS C 𝔭'.1 = fun j => Ideal.Quotient.mk 𝔭'.1 (G.expSeries C j) from rfl,
    FormalCriterion.eval₂_mk, hf, map_zero]

/-- A polynomial `f` with `f(e_G(X)) = e_{ψ_λ}(ℓ_c(X))` for a relation `c ∈ R_λ` lies in
`I(H_L)` (as `F ∈ specialIdeal` in `formal_criterion_mp`). -/
theorem mem_specialIdeal_of_aeval_eq (R : G.RelSys) (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) (hc : c ∈ R.R lam) (f : MvPolynomial (Fin G.n) C)
    (hf : MvPolynomial.aeval (G.expSeries C) f =
      DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.cd.ψ lam))
        (∑ i : G.Idx lam, MvPowerSeries.C (algebraMap Kb C ((c i : Kb) * G.β i.1)) *
          MvPowerSeries.X i.1 ^ G.m i.1)) :
    f ∈ R.specialIdeal C := by
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  refine Submodule.mem_iInf _ |>.2 fun 𝔭' => ?_
  obtain ⟨𝔭', h𝔭', hsat'⟩ := 𝔭'
  rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
    show G.eS C 𝔭' = fun j => Ideal.Quotient.mk 𝔭' (G.expSeries C j) from rfl,
    FormalCriterion.eval₂_mk, hf, Ideal.Quotient.eq_zero_iff_mem]
  refine FormalCriterion.addSubst_mem_of_mem _ hQ _ ?_ _ ?_
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X,
        zero_pow (FormalCriterion.m_ne_zero' G i.1), mul_zero]
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hm := FormalCriterion.mk_ell G C 𝔭' lam c (fun j => MvPowerSeries.X j)
    exact hm.trans ((FormalCriterion.mem_subspace_iff G R _).1 hsat' lam c hc)

/-- The case `X (inl k)` of `isIntegralElem_prodIdeal`. -/
theorem isIntegralElem_prodIdeal_inl (R R'' : G.RelSys)
    (h : ∀ lam, R.R lam ⊔ R''.R lam = ⊤) (k : Fin G.n) :
    ((Ideal.Quotient.mkₐ C (prodIdeal C R R'')).comp (addMap C G)).toRingHom.IsIntegralElem
      (Ideal.Quotient.mk (prodIdeal C R R'') (MvPolynomial.X (Sum.inl k))) := by
  classical
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  set lam := G.cd.cls k with hlam
  let k' : G.Idx lam := ⟨k, rfl⟩
  let ek : G.Idx lam → G.E lam := Pi.single k' 1
  have hek_mem : ek ∈ R.R lam ⊔ R''.R lam := by rw [h lam]; exact Submodule.mem_top
  obtain ⟨r, hr, r'', hr'', hsum⟩ := Submodule.mem_sup.1 hek_mem
  obtain ⟨B, hB, hB0, hBc⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam) r''
  let Bm : G.E lam := ⟨B, IntermediateField.subset_adjoin _ _ hB⟩
  have h1 : (1 : Kb) ∈ endDiffs (G.cd.ψ lam) :=
    ⟨addIdG, (isMorphG_id _ (G.cd.ψ_s lam)).1, by simp [addIdG]⟩
  have h0 : (0 : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    simpa using endDiffs_add h1 (endDiffs_neg_one (G.cd.ψ_s lam))
  have hekv : ∀ i, ((ek i : G.E lam) : Kb) = if i = k' then 1 else 0 := by
    intro i
    by_cases hi : i = k' <;> simp [ek, hi]
  have hek : ∀ i, B * ((ek i : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    intro i
    rw [hekv]
    split_ifs
    · simpa using hB
    · simpa using h0
  obtain ⟨F, hF, hFadd⟩ := exists_relation_poly_add C lam (fun i => B * (r'' i : Kb)) hBc
  obtain ⟨F₀, hF₀⟩ := FormalCriterion.exists_relation_poly G C lam
    (fun i => B * (ek i : Kb)) hek
  -- the relation `c₀ = B e_k` only sees the coordinate `k`
  have hsum0 : ∀ {N : ℕ} (y : Fin G.n → MvPowerSeries (Fin N) C),
      ∑ i : G.Idx lam, MvPowerSeries.C (algebraMap Kb C (B * (ek i : Kb) * G.β i.1)) *
        y i.1 ^ G.m i.1 = MvPowerSeries.C (algebraMap Kb C (B * G.β k)) * y k ^ G.m k := by
    intro N y
    rw [Finset.sum_eq_single k']
    · simp only [hekv, ↓reduceIte, mul_one]
      rfl
    · intro i _ hi
      simp [hekv, hi]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  let g : Polynomial C := MvPolynomial.aeval (fun j => if j = k then Polynomial.X else 0) F₀
  have hgE : ∀ {N : ℕ} (y : MvPowerSeries (Fin N) C), MvPowerSeries.constantCoeff y = 0 →
      Polynomial.aeval (G.expSubst C k y) g =
        DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.cd.ψ lam))
          (MvPowerSeries.C (algebraMap Kb C (B * G.β k)) * y ^ G.m k) := by
    intro N y hy
    have h2 := hF₀ (fun j => if j = k then y else 0) (fun j => by split_ifs <;> simp [hy])
    have h4 := hsum0 (fun j => if j = k then y else 0)
    simp only [↓reduceIte] at h4
    rw [h4] at h2
    rw [← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp only [hj, ite_false, map_zero]
      exact (expSubst_zero G C j).symm
  -- (a) `g` is not constant
  have hgdeg : 0 < g.natDegree := by
    by_contra hd
    push Not at hd
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hd)
    have h3 := hgE (MvPowerSeries.X k : MvPowerSeries (Fin G.n) C) (by simp)
    rw [hc, Polynomial.aeval_C] at h3
    have hw0 : MvPowerSeries.constantCoeff
        (MvPowerSeries.C (algebraMap Kb C (B * G.β k)) *
          (MvPowerSeries.X k : MvPowerSeries (Fin G.n) C) ^ G.m k) = 0 := by
      rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X,
        zero_pow (FormalCriterion.m_ne_zero' G k), mul_zero]
    obtain ⟨u, hu0, hu⟩ := FormalCriterion.addSubst_eq_mul _ hQ
      (FormalCriterion.eC (C := C) (G.cd.ψ lam)) hw0
    rw [hu] at h3
    have hcc := congrArg MvPowerSeries.constantCoeff h3
    rw [map_mul, hw0, zero_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, MvPowerSeries.constantCoeff_C] at hcc
    rw [hcc, map_zero] at h3
    have hunit : IsUnit u := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, hu0]
      exact isUnit_iff_ne_zero.2 (by simp [FormalCriterion.eC, DrinfeldData.expCoeff])
    have hw := (hunit.mul_left_eq_zero).1 h3.symm
    have hcoef := congrArg (MvPowerSeries.coeff (Finsupp.single k (G.m k))) hw
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow] at hcoef
    simp only [↓reduceIte, mul_one, map_zero] at hcoef
    exact mul_ne_zero hB0 (LieSetProof.beta_ne_zero G k)
      ((algebraMap Kb C).injective (by rw [hcoef, map_zero]))
  have hE : (fun j => G.expSubst C j (MvPowerSeries.X j)) = G.expSeries C :=
    funext fun j => FormalCriterion.expSubst_X G C j
  -- (b) `F₀(Y) - g(Y_k)` vanishes at `e_G(X)`
  have hF0g : F₀ - Polynomial.aeval (MvPolynomial.X k) g ∈ R.specialIdeal C := by
    refine mem_specialIdeal_of_aeval_eq_zero C R _ ?_
    have h5 := hF₀ (MvPowerSeries.X : Fin G.n → MvPowerSeries (Fin G.n) C) (fun i => by simp)
    rw [hsum0, hE] at h5
    rw [map_sub, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
      ← FormalCriterion.expSubst_X G C k, hgE _ (by simp), h5, sub_self]
  -- (c) `F - F₀ ∈ I(H_L)`: `c' - c₀ = -B r ∈ R_λ`
  have hFF0 : F - F₀ ∈ R.specialIdeal C := by
    have hc : Bm • r'' - Bm • ek = -(Bm • r) := by rw [← hsum, smul_add]; abel
    refine mem_specialIdeal_of_aeval_eq C R lam (Bm • r'' - Bm • ek)
      (by rw [hc]; exact neg_mem (Submodule.smul_mem _ _ hr)) _ ?_
    rw [map_sub, ← hE, hF _ (fun i => by simp), hF₀ _ (fun i => by simp),
      ← addSubst_sub_arg (Fq := Fq), ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, ← map_sub, ← map_sub]
    congr 3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [show ((Bm * r'' i - Bm * ek i : G.E lam) : Kb) = B * (r'' i : Kb) - B * (ek i : Kb)
      from rfl]
    ring
  -- (d) `F ∈ I(H_{L''})`
  have hFR : F ∈ R''.specialIdeal C :=
    mem_specialIdeal_of_aeval_eq C R'' lam (Bm • r'') (Submodule.smul_mem _ _ hr'') F
      (by rw [← hE, hF _ (fun i => by simp)]; rfl)
  -- conclusion: `g(Y_k) ≡ F(Y + Y')` modulo `I(H_L × H_{L''})`
  refine isIntegralElem_of_aeval_eq _ g hgdeg F ?_
  have h6 : Polynomial.aeval (Ideal.Quotient.mk (prodIdeal C R R'') (MvPolynomial.X (Sum.inl k))) g =
      Ideal.Quotient.mk (prodIdeal C R R'') (Polynomial.aeval (MvPolynomial.X (Sum.inl k)) g) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk C, Polynomial.aeval_algHom_apply]
  have hren : Polynomial.aeval (MvPolynomial.X (Sum.inl k) : MvPolynomial (Fin G.n ⊕ Fin G.n) C) g =
      MvPolynomial.rename Sum.inl (Polynomial.aeval (MvPolynomial.X k) g) := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
  have hadd : addMap C G F = MvPolynomial.rename Sum.inl F + MvPolynomial.rename Sum.inr F := by
    rw [MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval, ← hFadd]
    rfl
  rw [h6, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, hren, hadd]
  have h7 : MvPolynomial.rename Sum.inl (Polynomial.aeval (MvPolynomial.X k) g) -
      (MvPolynomial.rename Sum.inl F + MvPolynomial.rename Sum.inr F) =
      -(MvPolynomial.rename Sum.inl (F - F₀) +
        MvPolynomial.rename Sum.inl (F₀ - Polynomial.aeval (MvPolynomial.X k) g) +
        MvPolynomial.rename (R := C) (Sum.inr : Fin G.n → Fin G.n ⊕ Fin G.n) F) := by
    rw [map_sub, map_sub]; ring
  rw [h7]
  refine neg_mem (add_mem (add_mem ?_ ?_) ?_)
  · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hFF0)
  · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hF0g)
  · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hFR)

/-- **Finiteness** (proved, `opus-wz-sh3`). If `R_λ + R''_λ = E_λ^{I_λ}` for every class (that is,
`L ∩ L'' = 0`), the addition map `H_L × H_{L''} → G` is finite:
`C[Y, Y'] ⧸ I(H_L × H_{L''})` is integral over `C[Y]` via `Y ↦ Y + Y'`.

Proof plan (`opus-wz-sh1`). It suffices to treat `X (inl i)`, `i ∈ I_λ` (then
`Y'_i = (Y + Y')_i - Y_i`). Write `e_i = r + r''` with `r ∈ R_λ`, `r'' ∈ R''_λ`, and pick
`b ∈ End(ψ_λ)` nonzero with `c' = b r''` in `endDiffs ψ_λ`.
1. `FormalCriterion.exists_relation_poly` for `c'` gives `F` with
   `F(e_G(y)) = e_{ψ_λ}(∑_j c'_j β_j y_j^{m_j})`. `F` is additive as a polynomial
   (`F(Y + Y') = F(Y) + F(Y')`): both sides agree at `(e_G(X), e_G(X'))` in `2n` variables by
   additivity of `ν` and `e_ψ`, and the `e_G(X)_i, e_G(X')_i` are algebraically independent
   (as in `lieAll_aux`, `Intrinsic.le_order_coe_of_le_order_aeval` with `σ = Fin n ⊕ Fin n`).
   Alternatively expose the explicit additive `F` of the proof of `exists_relation_poly`.
2. `F(Y') ∈ I(H_{L''})`, since `ℓ_{c'}` vanishes on `L''` (`c' ∈ R''_λ`, `sat_genX`).
3. On `L`, `ℓ_{c'}(v) = b v_i` (`c' - b e_i = -b r ∈ R_λ`), so `F(Y) - g_i(Y_i) ∈ I(H_L)` for the
   one-variable additive polynomial `g_i = Q_i ∘ φ^♮_b ∘ Frob^{m_i} ∘ P_i` (the polynomial of
   `exists_relation_poly` for `c' = b e_i`), whose leading coefficient is nonzero and degree is
   positive.
4. Mod `prodIdeal`: `g_i(Y_i) ≡ F(Y) = F(Y + Y') - F(Y') ≡ addMap F`, so `Y_i` is a root of the
   monic `lc(g_i)⁻¹ (g_i(T) - addMap F)`. -/
theorem isIntegralElem_prodIdeal (R R'' : G.RelSys)
    (h : ∀ lam, R.R lam ⊔ R''.R lam = ⊤) (i : Fin G.n ⊕ Fin G.n) :
    ((Ideal.Quotient.mk (prodIdeal C R R'')).comp (addMap C G).toRingHom).IsIntegralElem
      (Ideal.Quotient.mk (prodIdeal C R R'') (MvPolynomial.X i)) := by
  rcases i with k | k
  · exact isIntegralElem_prodIdeal_inl C R R'' h k
  · have h2 : Ideal.Quotient.mk (prodIdeal C R R'') (MvPolynomial.X (Sum.inr k)) =
        ((Ideal.Quotient.mk (prodIdeal C R R'')).comp (addMap C G).toRingHom) (MvPolynomial.X k) -
          Ideal.Quotient.mk (prodIdeal C R R'') (MvPolynomial.X (Sum.inl k)) := by
      simp [addMap]
    rw [h2]
    exact (RingHom.isIntegralElem_map _).sub _ (isIntegralElem_prodIdeal_inl C R R'' h k)

/-- `H_{L + L'} ⊆ H_L + H_{L'}`, from the helpers above and lying over. -/
theorem sumL_subset_image2 [IsAlgClosed C] (R R' : G.RelSys) :
    (R.sumL R').specialSet C ⊆ Set.image2 (· + ·) (R.specialSet C) (R'.specialSet C) := by
  intro z hz
  obtain ⟨R'', h1, h2, -, h3⟩ := exists_relSys_compl R R'
  have hs := subspace_interL_sumL_general R R'
  have hs'' := subspace_interL_sumL_general R R''
  have hz' : z ∈ (R.sumL R'').specialSet C :=
    specialSet_mono C (by rw [hs.2, hs''.2]; exact sup_le le_sup_left h2) hz
  obtain ⟨w, hw, hwz⟩ := exists_preimage_of_isIntegralElem (addMap C G) (prodIdeal C R R'')
    _ (comap_prodIdeal_le C R R'') (isIntegralElem_prodIdeal C R R'' h3) hz'
  refine ⟨w ∘ Sum.inl, fun g hg => ?_, w ∘ Sum.inr, specialSet_mono C h1 fun g hg => ?_,
    funext fun k => ?_⟩
  · rw [← MvPolynomial.aeval_rename]
    exact hw _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
  · rw [← MvPolynomial.aeval_rename]
    exact hw _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hg))
  · rw [← hwz k]
    simp [addMap]

end SpecialGeneric

end

end WeakZilberPink
