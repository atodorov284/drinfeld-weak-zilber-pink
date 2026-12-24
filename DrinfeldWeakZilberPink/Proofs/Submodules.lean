module

public import DrinfeldWeakZilberPink.Proofs.Intrinsic
public import DrinfeldWeakZilberPink.Proofs.SubmoduleLinear
public import DrinfeldWeakZilberPink.Unified.Consequences.ConsequencesBasic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:submodules` (tasks C6, C7)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Proposition
`prop:submodules`. Frozen statements: `WeakZilberPink.submodule_special` (a) and
`WeakZilberPink.special_eq_submodule_iff` (c) (`Statement.lean`).

(a) Let `a ∈ A ∖ 𝔽_q` and `H` a connected algebraic subgroup with `Φ_a(H) ⊆ H`. Since
`log_G ∘ Φ_a = a(θ) log_G`, the logarithmic germ `X̂ = log_G(Ĥ_0)` is stable under multiplication by
`α = a(θ)`, which is not a root of unity, so `X̂` is the germ of the linear space `T_H = Lie H`
(`germ_linear`, proved in `SubmoduleLinear.lean`). Then `Φ_T(Ĥ_0) = e_G(θ X̂) ⊆ Ĥ_0`
(`phiT_stable`, proved in `SubmoduleLinear.lean`), and the point
`x = log_G(z)` lies on `T_H`, so `trdeg C(x, z) ≤ dim T_H + dim H = 2d` and `H` is special by
`prop:intrinsic` (`submodule_special_of`, proved from the two helpers).

(c) First equivalence: `special_eq_submodule_iff_first_of` (proved, from (a) and from (b) =
`submodule_iff_blocks`, task S7, passed as a hypothesis); second: `m_const_iff_rank_const`
(proved, `r_i = m_i · rank ψ_λ`); third: `m_eq_of_isogenous` and `isogenous_of_m_eq` proved (`SubmoduleLinear.lean`).
Assembly in the frozen form: `special_eq_submodule_iff_of`.

Inputs from other leaves are explicit hypotheses (S1 dimension part, S3, S7); open helpers
none in this file; the two open helpers of `Intrinsic.lean` remain (`germ_linear` and `phiT_stable`
use `germIdeal_isPrime`).
-/

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

universe u v

namespace Submodules

open Intrinsic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- A nonempty subset of `C^n` has finite dimension. -/
theorem exists_varDim_eq_nat {σ : Type*} [Finite σ] (X : Set (σ → C)) (hX : X.Nonempty) :
    ∃ d : ℕ, varDim X = (d : WithBot ℕ∞) := by
  obtain ⟨x, hx⟩ := hX
  have hne : MvPolynomial.vanishingIdeal C X ≠ ⊤ := by
    intro h
    have : (1 : MvPolynomial σ C) ∈ MvPolynomial.vanishingIdeal C X := h ▸ Submodule.mem_top
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 this) x hx
    simp at this
  have : Nontrivial (MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C X) :=
    Ideal.Quotient.nontrivial_iff.2 hne
  have hnn : 0 ≤ varDim X := ringKrullDim_nonneg_of_nontrivial
  have hle : varDim X ≤ (Nat.card σ : WithBot ℕ∞) := by
    have h1 := _root_.ringKrullDim_le_of_surjective
      (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal C X)) Ideal.Quotient.mk_surjective
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add] at h1
    exact h1
  have hbot : varDim X ≠ ⊥ := (lt_of_lt_of_le (WithBot.bot_lt_coe 0) hnn).ne'
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 hbot
  have hytop : y ≠ ⊤ := by
    rintro rfl
    rw [← hy] at hle
    exact (not_le.2 (by exact_mod_cast ENat.natCast_lt_top _)) hle
  obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.1 hytop
  exact ⟨e, hy.symm⟩

/-! ### Open helpers (the linearization argument of `prop:submodules`(a)) -/

/-- **Linearization.** If `Φ_a(H) ⊆ H` with `a ∉ 𝔽_q`, the logarithmic germ of `H` is the germ of
the linear space `T_H = Lie H`: the generic point `x` of `log_G(Ĥ_0)` lies on a subvariety (the
linear space `T_H`) of dimension `≤ d`. -/
theorem germ_linear (a : Polynomial Fq) (ha : 0 < a.natDegree) (H : Set (Fin G.n → C))
    (hH : IsConnAlgSubgroup H) (hinv : ∀ y ∈ H, G.Phi C a y ∈ H) (d : ℕ)
    (hd : varDim H = (d : WithBot ℕ∞)) :
    ∃ J : Ideal (MvPolynomial (Fin G.n) C), varDim (MvPolynomial.zeroLocus C J) ≤ d ∧
      ∀ f ∈ J, MvPolynomial.aeval (G.xS C (G.germIdeal C H)) f = 0 :=
  SubmoduleLinear.germ_linear_proof G a ha H hH hinv d hd

/-- **`Φ_T`-stability.** If `Φ_a(H) ⊆ H` with `a ∉ 𝔽_q`, then `Φ_T(H) ⊆ H`. -/
theorem phiT_stable (a : Polynomial Fq) (ha : 0 < a.natDegree) (H : Set (Fin G.n → C))
    (hH : IsConnAlgSubgroup H) (hinv : ∀ y ∈ H, G.Phi C a y ∈ H) :
    ∀ y ∈ H, G.Phi C Polynomial.X y ∈ H :=
  SubmoduleLinear.phiT_stable_proof G a ha H hH hinv

/-! ### Assembly of (a) -/

/-- **`prop:submodules`(a)**, with the inputs `lieSet_isConnAlgSubgroup` (S1, dimension part) and
`special_isConnAlgSubgroup` (S3) as hypotheses. The conclusion is that of the frozen
`submodule_special`. -/
theorem submodule_special_of
    (hS1 : ∀ R : G.RelSys, varDim (R.lieSet C) = (R.dim : WithBot ℕ∞))
    (hS3 : ∀ R : G.RelSys,
      IsConnAlgSubgroup (R.specialSet C) ∧ varDim (R.specialSet C) = (R.dim : WithBot ℕ∞))
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (a : Polynomial Fq)
    (ha : 0 < a.natDegree) (H : Set (Fin G.n → C)) (hH : IsConnAlgSubgroup H)
    (hinv : ∀ y ∈ H, G.Phi C a y ∈ H) :
    G.IsSubModule C H ∧ G.IsSpecial C H := by
  refine ⟨⟨hH, phiT_stable G a ha H hH hinv⟩, ?_⟩
  obtain ⟨d, hd⟩ := exists_varDim_eq_nat H ⟨0, hH.1.zero_mem⟩
  have hint := intrinsic_of G hS1 hS3 hP hT H hH d hd
  haveI : (G.germIdeal C H).IsPrime := germIdeal_isPrime G H hH
  obtain ⟨J, hJd, hJ⟩ := germ_linear G a ha H hH hinv d hd
  have hup : G.locusTrdeg C (G.germIdeal C H) ≤ (d : Cardinal) + d := by
    refine le_trans (trdeg_adjoin_sum_le _ _) (add_le_add ?_ ?_)
    · exact trdeg_adjoin_le_of_zeroLocus _ J hJ d hJd
    · refine trdeg_adjoin_le_of_zeroLocus _ (MvPolynomial.vanishingIdeal C H) ?_ d ?_
      · intro f hf; rw [MvPolynomial.aeval_def]; exact eval_eS_germ_of_mem G H f hf
      · rw [varDim_zeroLocus_eq_ringKrullDim]; exact hd.le
  refine hint.2.1 (le_antisymm ?_ hint.1)
  simpa [two_mul] using hup


/-! ### (c), first equivalence -/

/-- The condition of `prop:submodules`(b) (frozen `submodule_iff_blocks`): `L` is stable under the
projections onto the `m`-blocks. -/
def Blocks (R : G.RelSys) : Prop :=
  ∀ v ∈ R.subspace Kb, ∀ μ : ℕ, (fun i => if G.m i = μ then v i else 0) ∈ R.subspace Kb

theorem blocks_of_m_const (hm : ∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) (R : G.RelSys) :
    Blocks G R := by
  intro v hv μ
  rw [FormalCriterion.mem_subspace_iff] at hv ⊢
  intro lam c hc
  have h := hv lam c hc
  rw [FormalCriterion.form_apply] at h ⊢
  by_cases hex : ∃ i₀ : G.Idx lam, G.m i₀.1 = μ
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ite_eq_left ((hm i.1 i₀.1 (i.2.trans i₀.2.symm)).trans hi₀)]
  · push Not at hex
    exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (hex i), mul_zero]

/-- If two indices of one class have different `m`, some `L` does not split along the blocks. -/
theorem exists_not_blocks {i j : Fin G.n} (hcls : G.cd.cls i = G.cd.cls j) (hm : G.m i ≠ G.m j) :
    ∃ R : G.RelSys, ¬ Blocks G R := by
  classical
  have hij : i ≠ j := fun h => hm (h ▸ rfl)
  -- `w` = indicator of `{i, j}`, `R` = its annihilator.
  let w : Fin G.n → Kb := fun k => if k = i ∨ k = j then 1 else 0
  let fl : ∀ lam : Fin G.cd.ℓ, (G.Idx lam → G.E lam) →ₗ[G.E lam] G.E lam := fun lam =>
    ∑ k : G.Idx lam, (if k.1 = i ∨ k.1 = j then (1 : G.E lam) else 0) •
      LinearMap.proj (R := G.E lam) (φ := fun _ => G.E lam) k
  have hfl : ∀ lam c, fl lam c = ∑ k : G.Idx lam, (if k.1 = i ∨ k.1 = j then (1 : G.E lam) else 0) *
      c k := by
    intro lam c
    simp only [fl, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  let R : G.RelSys := ⟨fun lam => LinearMap.ker (fl lam)⟩
  refine ⟨R, fun hb => ?_⟩
  have hw : w ∈ R.subspace Kb := by
    rw [FormalCriterion.mem_subspace_iff]
    intro lam c hc
    have hc' : fl lam c = 0 := hc
    rw [hfl] at hc'
    rw [FormalCriterion.form_apply]
    have := congrArg (fun e : G.E lam => (e : Kb)) hc'
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [w, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp [mul_comm]
  have hp := hb w hw (G.m i)
  rw [FormalCriterion.mem_subspace_iff] at hp
  let lam := G.cd.cls i
  let ii : G.Idx lam := ⟨i, rfl⟩
  let jj : G.Idx lam := ⟨j, hcls.symm⟩
  let c : G.Idx lam → G.E lam := fun k => if k = ii then 1 else if k = jj then -1 else 0
  have hiijj : ii ≠ jj := fun h => hij (congrArg Subtype.val h)
  have hc : c ∈ R.R lam := by
    show fl lam c = 0
    rw [hfl, Finset.sum_eq_add (s := Finset.univ) ii jj hiijj]
    · simp [c, ii, jj, hiijj.symm]
    · intro k _ hk
      have h1 : k.1 ≠ i := fun h => hk.1 (Subtype.ext h)
      have h2 : k.1 ≠ j := fun h => hk.2 (Subtype.ext h)
      simp [h1, h2]
    · simp
    · simp
  have := hp lam c hc
  rw [FormalCriterion.form_apply, Finset.sum_eq_single ii] at this
  · simp [c, w] at this
    exact (this rfl).1 rfl
  · intro k _ hk
    by_cases hkj : k = jj
    · subst hkj; simp [w, c, hiijj.symm]
      exact fun h => (hm.symm h).elim
    · simp [c, hk, hkj]
  · simp

/-- **`prop:submodules`(c), first equivalence**, from (a) (`submodule_special_of`, with its
inputs) and (b) (`submodule_iff_blocks`, task S7, passed as the hypothesis `hblocks`). -/
theorem special_eq_submodule_iff_first_of
    (hS1 : ∀ R : G.RelSys, varDim (R.lieSet Kb) = (R.dim : WithBot ℕ∞))
    (hS3 : ∀ R : G.RelSys,
      IsConnAlgSubgroup (R.specialSet Kb) ∧ varDim (R.specialSet Kb) = (R.dim : WithBot ℕ∞))
    (hblocks : ∀ R : G.RelSys, G.IsSubModule Kb (R.specialSet Kb) ↔ Blocks G R)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) :
    (∀ H : Set (Fin G.n → Kb), G.IsSpecial Kb H ↔ G.IsSubModule Kb H) ↔
      ∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j := by
  have hsub : ∀ H : Set (Fin G.n → Kb), G.IsSubModule Kb H → G.IsSpecial Kb H := fun H hH =>
    (submodule_special_of G hS1 hS3 hP hT Polynomial.X (by simp) H hH.1 hH.2).2
  constructor
  · intro h i j hcls
    by_contra hm
    obtain ⟨R, hR⟩ := exists_not_blocks G hcls hm
    exact hR ((hblocks R).1 ((h _).1 ⟨R, rfl⟩))
  · intro hm H
    refine ⟨fun ⟨R, hR⟩ => ?_, hsub H⟩
    rw [hR]
    exact (hblocks R).2 (blocks_of_m_const G hm R)

/-! ### (c), second and third equivalences -/

/-- `r_i = m_i n_λ`: the `m_i` are constant on the classes iff the ranks are. -/
theorem m_const_iff_rank_const :
    (∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
      ∀ i j, G.cd.cls i = G.cd.cls j → (G.φ i).r = (G.φ j).r := by
  have hr : ∀ i, (G.φ i).r = G.m i * (G.cd.ψ (G.cd.cls i)).r := by
    intro i
    have hP : (G.N i).P ≠ 0 := fun h => by
      have := (G.N i).P_zero; rw [h] at this; exact zero_ne_one this
    rw [isMorphG_rank_eq (G.N i).P_morph hP,
      (G.N i).rank_eq (Nat.pos_of_ne_zero (FormalCriterion.m_ne_zero' G i)),
      isMorphG_rank_eq (G.cd.iso_morph i) (G.cd.iso_ne i)]
    rfl
  constructor
  · intro hm i j hij
    rw [hr i, hr j, hm i j hij, hij]
  · intro hrk i j hij
    have h := hrk i j hij
    rw [hr i, hr j, hij] at h
    exact Nat.eq_of_mul_eq_mul_right (G.cd.ψ (G.cd.cls j)).r_pos h

/-- Equal `m` and isogenous normalizations give isogenous modules (manuscript: taking
`m`-th roots in `eq:midentity`, `c Λ_{φ_i^♮} ⊆ Λ_{φ_j^♮}` gives `c^{1/m} Λ_{φ_i^*} ⊆ Λ_{φ_j^*}`). -/
theorem isogenous_of_m_eq {i j : Fin G.n} (hcls : G.cd.cls i = G.cd.cls j) (hm : G.m i = G.m j) :
    ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b :=
  SubmoduleLinear.isogenous_of_m_eq_proof G hcls hm

/-- Isogenous modules have the same `m` (same endomorphism field). -/
theorem m_eq_of_isogenous {i j : Fin G.n} {b : ℕ → Kb} (hb0 : b ≠ 0)
    (hb : IsMorphG (G.φ i) (G.φ j) b) : G.m i = G.m j := by
  have hE := endField_eq_of_isog hb hb0
  show (G.N i).m = (G.N j).m
  rw [(G.N i).m_eq, (G.N j).m_eq]
  exact congrArg (fun E : IntermediateField (RatFunc Fq) Kb =>
    Field.finInsepDegree (RatFunc Fq) E) hE

/-- Isogenous modules have the same `m`; conversely equal `m` and isogenous normalizations give
isogenous modules. -/
theorem m_const_iff_isogenous :
    (∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
      ∀ i j, G.cd.cls i = G.cd.cls j → ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b := by
  constructor
  · intro hm i j hij
    exact isogenous_of_m_eq G hij (hm i j hij)
  · intro hiso i j hij
    obtain ⟨b, hb0, hb⟩ := hiso i j hij
    exact m_eq_of_isogenous G hb0 hb

/-- **`prop:submodules`(c)** in the frozen form of `special_eq_submodule_iff`, with S1, S3 and S7
(`submodule_iff_blocks`) as hypotheses. -/
theorem special_eq_submodule_iff_of
    (hS1 : ∀ R : G.RelSys, varDim (R.lieSet Kb) = (R.dim : WithBot ℕ∞))
    (hS3 : ∀ R : G.RelSys,
      IsConnAlgSubgroup (R.specialSet Kb) ∧ varDim (R.specialSet Kb) = (R.dim : WithBot ℕ∞))
    (hblocks : ∀ R : G.RelSys, G.IsSubModule Kb (R.specialSet Kb) ↔
      ∀ v ∈ R.subspace Kb, ∀ μ : ℕ, (fun i => if G.m i = μ then v i else 0) ∈ R.subspace Kb)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) :
    ((∀ H : Set (Fin G.n → Kb), G.IsSpecial Kb H ↔ G.IsSubModule Kb H) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → (G.φ i).r = (G.φ j).r) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b) :=
  ⟨special_eq_submodule_iff_first_of G hS1 hS3 hblocks hP hT, m_const_iff_rank_const G,
    m_const_iff_isogenous G⟩

end Submodules

end

end WeakZilberPink
