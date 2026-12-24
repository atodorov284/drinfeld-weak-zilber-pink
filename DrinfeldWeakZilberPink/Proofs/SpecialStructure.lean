module

public import DrinfeldWeakZilberPink.Proofs.SpecialSubset
public import DrinfeldWeakZilberPink.Proofs.SpecialStructureAux
public import DrinfeldWeakZilberPink.Infra.RelSys
public import DrinfeldWeakZilberPink.Proofs.SpecialStructureAux2

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:structure`(b), (d) and `cor:closure` from the generic family (tasks S3, S4, S5)

Tasks S3 (`special_isConnAlgSubgroup`), S4 (`specialSet_inter_add`) and S5 (`special_closure`) of
`goals/weak-zilber-pink/STATEMENTS.md` §4 (`opus-wz-s35`). Statement-first split: the frozen
theorems are assembled here from the proved results of `SpecialGeneric`/`SpecialSubset` and the
following helpers.

Proved:
* `specialSet_isZarClosed`, `zero_mem` (audit), `specialSet_neg_mem` (substitution `t ↦ -t` in the
  generic family), irreducibility (`vanishingIdeal_specialSet`, `specialIdeal_isPrime`).
* `specialSet_add_mem`, `specialSet_lieAll` and the inclusion `H_L + H_{L'} ⊆ H_{L+L'}`
  (`SpecialStructureAux`, `opus-wz-sh1`).

Open helpers (exact statements, `sorry`):
* `varDim_specialSet`: `dim H_L = dim L`. Proof plan: for an `E`-rational basis `b_j` of `L`
  (supported on one block `λ(j)`) put `w_j = e_{ψ_λ(j)}(t_j^M)`; with `π_i = Q_i ∘ Frob^{m_i} ∘ P_i` and
  common denominators `D` in `End(ψ_λ)`, `D π_i(z_i) ∈ C[w]` and `D' D w_j ∈ C[z]` (z = e_G(x(t)))
  (`FormalCriterion.exists_relation_poly`, `apE_addSubst_morph`), so `C[z, w]` is integral over
  both `C[z]` and `C[w]`, and the `w_j` (series in separate variables) are algebraically
  independent; then `TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul` as in `LieSet`.
* `subset_specialSet_interL`: an irreducible `Y ∋ 0` inside `H_L ∩ H_{L'}` lies in `H_{L ∩ L'}`
  (`L_Y ⊆ L ∩ L'` by the formal criterion on a formal branch of `Y` at `0`, plus "a polynomial
  vanishing on a formal branch of an irreducible variety vanishes on it", Step 4 of the proof of
  `thm:invariant`).
* `specialSet_sumL_subset`: `H_{L + L'} ⊆ H_L + H_{L'}`, reduced by lying over
  (`SpecialStructureAux.sumL_subset_image2`; parametrization `comap_prodIdeal_le` and complement
  `exists_relSys_compl` proved) and the finiteness of `H_L × H_{L''} → G` for `L ∩ L'' = 0`
  (`isIntegralElem_prodIdeal`, proved by `opus-wz-sh3`). Sorry-free.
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
variable (C : Type*) [Field C] [Algebra Kb C]

theorem specialSet_isZarClosed (R : G.RelSys) : IsZarClosed (R.specialSet C) :=
  ⟨R.specialIdeal C, rfl⟩

/-- `x(-t) = -x(t)` (`e_i` is a power of `p`). -/
theorem subst_neg_genX (R : G.RelSys) (i : Fin G.n)
    (ha : MvPowerSeries.HasSubst
      (fun j : Fin R.dim => (-MvPowerSeries.X j : MvPowerSeries (Fin R.dim) C))) :
    MvPowerSeries.substAlgHom ha (genX C R i) = -genX C R i := by
  have hC : CharP C (ringChar Fq) := charP_of_alg (Fq := Fq) (Kb := Kb) C
  have := charP_mvPowerSeries (Fq := Fq) C (σ := Fin R.dim) hC
  have : ExpChar (MvPowerSeries (Fin R.dim) C) (ringChar Fq) :=
    ExpChar.prime (prime_ringChar (Fq := Fq))
  rw [genX, genLin, map_pow, map_sum]
  have h : ∑ j, MvPowerSeries.substAlgHom ha (MvPowerSeries.C (algebraMap Kb C (avec R j i)) *
      MvPowerSeries.X j) = -∑ j, MvPowerSeries.C (algebraMap Kb C (avec R j i)) *
        (MvPowerSeries.X j : MvPowerSeries (Fin R.dim) C) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, MvPowerSeries.substAlgHom_X,
      mul_neg]
  rw [h, eexp]
  have := map_neg (iterateFrobenius (MvPowerSeries (Fin R.dim) C) (ringChar Fq)
    (Ktot G - kexp G i)) (∑ j, MvPowerSeries.C (algebraMap Kb C (avec R j i)) *
      (MvPowerSeries.X j : MvPowerSeries (Fin R.dim) C))
  simpa only [iterateFrobenius_def] using this

theorem specialSet_neg_mem (R : G.RelSys) {z : Fin G.n → C} (hz : z ∈ R.specialSet C) :
    -z ∈ R.specialSet C := by
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  intro f hf
  let f' : MvPolynomial (Fin G.n) C := MvPolynomial.aeval (fun i => -MvPolynomial.X i) f
  have hev : MvPolynomial.aeval (-z) f = MvPolynomial.aeval z f' := by
    rw [show MvPolynomial.aeval z f' = ((MvPolynomial.aeval z).comp
      (MvPolynomial.aeval fun i => -MvPolynomial.X i)) f from rfl, MvPolynomial.comp_aeval]
    congr 2
    funext i
    simp
  rw [hev]
  refine hz f' ?_
  rw [specialIdeal_eq_ker] at hf ⊢
  rw [RingHom.mem_ker] at hf ⊢
  have hn : ∀ j : Fin R.dim,
      MvPowerSeries.constantCoeff (-MvPowerSeries.X j : MvPowerSeries (Fin R.dim) C) = 0 :=
    fun j => by simp
  let Φ : MvPowerSeries (Fin R.dim) C →ₐ[C] MvPowerSeries (Fin R.dim) C :=
    MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hn)
  have hΦ : ∀ i, Φ (genE C R i) = -genE C R i := by
    intro i
    rw [genE, ← ProdModule.expSubst_neg G C, FormalCriterion.expSubst_eq,
      FormalCriterion.expSubst_eq, MvPowerSeries.coe_substAlgHom,
      FormalCriterion.subst_addSubst _ hQ _ _ hn (genX_constantCoeff C R i),
      ← MvPowerSeries.coe_substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hn),
      subst_neg_genX C R i (MvPowerSeries.hasSubst_of_constantCoeff_zero hn)]
  have h1 := congrArg Φ hf
  rw [map_zero, genHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h1
  rw [genHom, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [hΦ] at h1
  rw [← h1]
  congr 2
  funext i
  simp

/-- **Open helper.** `H_L` is closed under addition. -/
theorem specialSet_add_mem [IsAlgClosed C] (R : G.RelSys) {z w : Fin G.n → C}
    (hz : z ∈ R.specialSet C) (hw : w ∈ R.specialSet C) : z + w ∈ R.specialSet C :=
  add_mem_aux C R hz hw

/-- **Open helper.** `dim H_L = dim L`. -/
theorem varDim_specialSet [IsAlgClosed C] (R : G.RelSys) :
    varDim (R.specialSet C) = (R.dim : WithBot ℕ∞) :=
  varDim_specialSet_aux C R

/-- **Open helper** (audit P4). `H_{Lie G} = G`. -/
theorem specialSet_lieAll [IsAlgClosed C] :
    (RelSys.lieAll : G.RelSys).specialSet C = Set.univ :=
  lieAll_aux C

/-- **Open helper.** An irreducible `Y ∋ 0` inside `H_L ∩ H_{L'}` lies in `H_{L ∩ L'}`. -/
theorem subset_specialSet_interL [IsAlgClosed C] (R R' : G.RelSys) (Y : Set (Fin G.n → C))
    (hY : (MvPolynomial.vanishingIdeal C Y).IsPrime) (h0 : (0 : Fin G.n → C) ∈ Y)
    (h : Y ⊆ R.specialSet C ∩ R'.specialSet C) : Y ⊆ (R.interL R').specialSet C :=
  subset_specialSet_interL_aux C R R' Y hY h0 h

/-- `H_{L + L'} ⊆ H_L + H_{L'}` (lying over, `SpecialStructureAux`). -/
theorem specialSet_sumL_subset [IsAlgClosed C] (R R' : G.RelSys) :
    (R.sumL R').specialSet C ⊆ Set.image2 (· + ·) (R.specialSet C) (R'.specialSet C) :=
  sumL_subset_image2 C R R'

/-- `H_{L + L'} = H_L + H_{L'}`. -/
theorem specialSet_sumL [IsAlgClosed C] (R R' : G.RelSys) :
    (R.sumL R').specialSet C = Set.image2 (· + ·) (R.specialSet C) (R'.specialSet C) :=
  Set.Subset.antisymm (specialSet_sumL_subset C R R') (image2_add_subset_sumL C R R')

theorem special_isConnAlgSubgroup_aux [IsAlgClosed C] (R : G.RelSys) :
    IsConnAlgSubgroup (R.specialSet C) ∧ varDim (R.specialSet C) = (R.dim : WithBot ℕ∞) := by
  refine ⟨⟨⟨specialSet_isZarClosed C R, G.zero_mem_specialSet C R,
    fun x hx y hy => specialSet_add_mem C R hx hy, fun x hx => specialSet_neg_mem C R hx⟩, ?_⟩,
    varDim_specialSet C R⟩
  rw [vanishingIdeal_specialSet]
  exact specialIdeal_isPrime C R

theorem specialSet_inter_add_aux [IsAlgClosed C] (R R' : G.RelSys) :
    IsComponentOf ((R.interL R').specialSet C) (R.specialSet C ∩ R'.specialSet C) ∧
      (R.sumL R').specialSet C = Set.image2 (· + ·) (R.specialSet C) (R'.specialSet C) := by
  refine ⟨⟨⟨specialSet_isZarClosed C _, ?_⟩, ?_, ?_⟩, specialSet_sumL C R R'⟩
  · rw [vanishingIdeal_specialSet]
    exact specialIdeal_isPrime C _
  · have h := subspace_interL_sumL_general R R'
    exact Set.subset_inter (specialSet_mono C (h.1 ▸ inf_le_left))
      (specialSet_mono C (h.1 ▸ inf_le_right))
  · intro X' hX' hsub hX'2
    exact Set.Subset.antisymm (subset_specialSet_interL C R R' X' hX'.2
      (hsub (G.zero_mem_specialSet C _)) hX'2) hsub

end SpecialGeneric

/-- **`lem:structure`(b), algebraic part**, the frozen `special_isConnAlgSubgroup`. -/
theorem special_isConnAlgSubgroup_proof (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys) :
    IsConnAlgSubgroup (R.specialSet C) ∧ varDim (R.specialSet C) = (R.dim : WithBot ℕ∞) :=
  SpecialGeneric.special_isConnAlgSubgroup_aux C R

/-- **`lem:structure`(d), second part**, the frozen `specialSet_inter_add`. -/
theorem specialSet_inter_add_proof (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (R R' : G.RelSys) :
    IsComponentOf ((R.interL R').specialSet C) (R.specialSet C ∩ R'.specialSet C) ∧
      (R.sumL R').specialSet C = Set.image2 (· + ·) (R.specialSet C) (R'.specialSet C) :=
  SpecialGeneric.specialSet_inter_add_aux C R R'

end

end WeakZilberPink
