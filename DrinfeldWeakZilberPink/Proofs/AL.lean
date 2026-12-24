module

public import DrinfeldWeakZilberPink.Proofs.ALAux
public import DrinfeldWeakZilberPink.Proofs.AnalyticAS
public import DrinfeldWeakZilberPink.Proofs.SpecialStructure
public import DrinfeldWeakZilberPink.Proofs.LieSet
public import TauCeti.RingTheory.Affinoid.Basic
public import TauCeti.RingTheory.Affinoid.MaximalSpectrum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.GroupWithZero.Irreducible
public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import TauCeti.Algebra.Module.Torsion.Finite
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Normed.Group.NullFamily
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.Jacobson.Ring
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.NormCoeff
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Rescale
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Jacobson
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Nullstellensatz
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Subst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.PowerSeries.CoeffProd
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import TauCeti.RingTheory.PowerSeries.GaussNorm.Estimates
public import TauCeti.RingTheory.PowerSeries.GaussNorm.NearOne
public import TauCeti.RingTheory.PowerSeries.MulDistinguished
public import TauCeti.RingTheory.PowerSeries.Restricted
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Basis
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DivMod
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Division
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Quotient
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `thm:AL` (Ax-Lindemann for products) (task C4)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 2, task C4.
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:AL`.

Frozen statements: `WeakZilberPink.AL` and `WeakZilberPink.AL_maximal` (`Statement.lean`).

* `AL_proof` has the exact type of `AL` and uses no hypothesis beyond the frozen ones.
* `AL_maximal_of` has the type of `AL_maximal` plus the hypothesis `hS6` (the frozen
  `special_exp_image`, `e_G(S_L) = H_L` over `C_∞`, task S6, not yet proved). The maximal clause
  needs it in both directions: `e_G(a + S_L) ⊆ V` (to apply maximality) and
  `e_G(a + S_L) = e_G(a) + H_L`.

## Route for the second clause of `AL` (`e_G(a) + H_L ⊆ V`)

The manuscript applies `thm:analyticAS` to `W = Z × V'`. We use the formal theorem directly, at
regular points, which avoids the dimension theory of affinoid restrictions of singular varieties.

1. **At a regular point** `a' ∈ Z ∩ 𝔹` (`regular_point_core`). Translate `a'` to `0`. Since the
   local ring of `Z` at `a'` is regular of dimension `dim Z` (`ALAux`), the formal germ
   `S = K⟦X⟧ ⧸ I(Z - a') K⟦X⟧` is a domain of dimension `≥ dim Z`, and `x = X mod 𝔭` satisfies
   `L = L_Z` and no more (`Intrinsic.mem_of_aeval_mem_span`, injectivity of `𝒪 → 𝒪̂`). The
   series `f(e_G(a') + e_G(X))`, `f ∈ I(V)`, vanish at all points of `(Z - a') ∩ 𝔹`, hence lie in
   `𝔭` by the affinoid Nullstellensatz (`pow_mem_span_of_vanish`: the polydisc algebra is Jacobson
   and its maximal ideals are points). So `e_G(x)` lies on
   `V'' = (V - e_G(a')) ∩ H_L`, and `thm:formalAS` gives `dim Z + dim L ≤ dim Z + dim V''`. Since
   `H_L` is irreducible of dimension `dim L` (`special_isConnAlgSubgroup_proof`), `V'' = H_L`.
2. **Density** (`dens`). The smooth locus contains `Z ∩ D(g)` with `g ∉ I(Z)`. For `y ∈ H_L` and
   `f ∈ I(V)` the entire series `F(X) = f(y + e_G(a) + e_G(X))` vanishes at the points of
   `(Z - a) ∩ 𝔹` where `g ≠ 0` (step 1, `L_Z` does not depend on the base point and `e_G` is
   additive). So `F · g(a + X)` lies in the radical of `I(Z - a) K⟦X⟧`. If `F(0) ≠ 0` then `F` is a
   unit and `g(a + X)` lies in the radical, so `g ∈ I(Z)` by injectivity of `𝒪 → 𝒪̂`, a
   contradiction. Hence `f(y + e_G(a)) = F(0) = 0`.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

namespace ALProof

open MvPolynomial GermRegular

/-! ### Generalities on power series and polydiscs -/

section Generic

theorem constantCoeff_aeval {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}
    (v : ι → MvPowerSeries (Fin n) K) (P : MvPolynomial ι K) :
    MvPowerSeries.constantCoeff (MvPolynomial.aeval v P) =
      MvPolynomial.aeval (fun j => MvPowerSeries.constantCoeff (v j)) P := by
  induction P using MvPolynomial.induction_on with
  | C b => simp [← mvPowerSeries_C_eq_algebraMap]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {n : ℕ}

/-- The polydisc algebra `K⟨U/ρ⟩` (radii in `|K^×|`) is a Jacobson ring. -/
theorem isJacobsonRing_polydisc (ρ : Fin n → ℝ)
    (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i) : IsJacobsonRing (polydiscRing K ρ) := by
  choose c hc0 hcn using hρ
  let U : Fin n → Kˣ := fun i => Units.mk0 (c i) (hc0 i)
  let E : polydiscRing K ρ ≃ₐ[K]
      MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => (1 : ℝ)) :=
    TauCeti.MvPowerSeries.restrictedRescaleEquiv U
      (fun i => (TauCeti.isNormMulUnit_iff_isUnit _).mpr (U i).isUnit) (fun i => by simp [U, hcn i])
  have : IsJacobsonRing (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => (1 : ℝ))) :=
    TauCeti.IsAffinoidAlgebra.isJacobsonRing (TauCeti.isAffinoidAlgebra_tate (K := K) (σ := Fin n))
  exact (isJacobsonRing_iso E.toRingEquiv).2 this

/-- Every maximal ideal of `K⟨U/ρ⟩` is the ideal of a point of the polydisc. -/
theorem polydisc_point (ρ : Fin n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (𝔪 : Ideal (polydiscRing K ρ)) [𝔪.IsMaximal] :
    ∃ a : Fin n → K, (∀ i, ‖a i‖ ≤ ρ i) ∧ ∀ f : polydiscRing K ρ, f ∈ 𝔪 ↔
      MvPowerSeries.constantCoeff (shiftSeries a (f : MvPowerSeries (Fin n) K)) = 0 := by
  haveI : ∀ i, Fact (0 < ρ i) := fun i => ⟨by
    obtain ⟨c, hc, hcn⟩ := hρ i
    rw [← hcn]
    exact norm_pos_iff.mpr hc⟩
  obtain ⟨𝔪', a, h𝔪', hle, ha, hiff, -⟩ := i2_maximal_point hρ 𝔪
  have heq : 𝔪 = 𝔪' := (inferInstance : 𝔪.IsMaximal).eq_of_le h𝔪'.ne_top hle
  subst heq
  exact ⟨a, ha, hiff⟩

/-- Polynomials as elements of `K⟨U/ρ⟩`. -/
def polyToPD (ρ : Fin n → ℝ) : MvPolynomial (Fin n) K →ₐ[K] polydiscRing K ρ :=
  MvPolynomial.aeval fun i => (⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X ρ i⟩ :
    polydiscRing K ρ)

theorem coe_polyToPD (ρ : Fin n → ℝ) (p : MvPolynomial (Fin n) K) :
    ((polyToPD ρ p : polydiscRing K ρ) : MvPowerSeries (Fin n) K) =
      MvPolynomial.aeval MvPowerSeries.X p := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    simp only [polyToPD, MvPolynomial.aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Subring.coe_mul, hp, map_mul, MvPolynomial.aeval_X]
    simp [polyToPD]

/-- **Affinoid Nullstellensatz, formal form.** If a restricted series `F` vanishes at every point
of the polydisc where all `p ∈ P` vanish, then a power of `F` lies in `P · K⟦X⟧`. Points are
written through the Taylor expansion: `F(y)` is the constant coefficient of `shiftSeries y F`. -/
theorem pow_mem_span_of_vanish (ρ : Fin n → ℝ)
    (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i) (P : Ideal (MvPolynomial (Fin n) K))
    (F : MvPowerSeries (Fin n) K) (hF : MvPowerSeries.IsRestricted ρ F)
    (hvan : ∀ y : Fin n → K, (∀ i, ‖y i‖ ≤ ρ i) →
      (∀ p ∈ P, MvPowerSeries.constantCoeff
        (shiftSeries y (MvPolynomial.aeval MvPowerSeries.X p)) = 0) →
      MvPowerSeries.constantCoeff (shiftSeries y F) = 0) :
    ∃ k : ℕ, F ^ k ∈ Ideal.span ((MvPolynomial.aeval MvPowerSeries.X :
      MvPolynomial (Fin n) K →ₐ[K] MvPowerSeries (Fin n) K) '' P) := by
  haveI := isJacobsonRing_polydisc ρ hρ
  set J : Ideal (polydiscRing K ρ) := P.map (polyToPD ρ)
  let f : polydiscRing K ρ := ⟨F, hF⟩
  have hf : f ∈ J.radical := by
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
    rintro 𝔪 ⟨hJ𝔪, h𝔪⟩
    haveI := h𝔪
    obtain ⟨a, ha, hiff⟩ := polydisc_point ρ hρ 𝔪
    rw [hiff]
    refine hvan a ha fun p hp => ?_
    have := (hiff _).1 (hJ𝔪 (Ideal.mem_map_of_mem _ hp))
    rwa [coe_polyToPD] at this
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.1 hf
  refine ⟨k, ?_⟩
  have h1 : ((f ^ k : polydiscRing K ρ) : MvPowerSeries (Fin n) K) ∈
      J.map (MvPowerSeries.IsRestricted.subring (R := K) ρ).subtype := Ideal.mem_map_of_mem _ hk
  have h2 : J.map (MvPowerSeries.IsRestricted.subring (R := K) ρ).subtype ≤ Ideal.span ((MvPolynomial.aeval MvPowerSeries.X :
      MvPolynomial (Fin n) K →ₐ[K] MvPowerSeries (Fin n) K) '' P) := by
    rw [show J = P.map (polyToPD ρ) from rfl, Ideal.map_le_iff_le_comap,
      Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, Ideal.mem_comap]
    exact Ideal.subset_span ⟨p, hp, (coe_polyToPD ρ p).symm⟩
  simpa [f] using h2 h1

end Generic

/-! ### The analytic setting -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- `e_G` is additive on points. -/
theorem expPt_add (u w : Fin G.n → K) : G.expPt K (u + w) = G.expPt K u + G.expPt K w := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI := charP_K (Fq := Fq) (K := K)
  funext i
  simp only [ProdModule.expPt, Pi.add_apply]
  exact DrinfeldData.addConst_add (Fq := Fq) (Q0_eq_pow G i) (summable_expCoeffC G i _)
    (summable_expCoeffC G i _)

theorem expPt_zero : G.expPt K 0 = 0 := by
  have h := expPt_add G (K := K) 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

/-- Value at `y` of `P(U, e_G(U))`, through the Taylor expansion. -/
theorem cc_shift_graphEval (y : Fin G.n → K) (P : MvPolynomial (Fin G.n ⊕ Fin G.n) K) :
    MvPowerSeries.constantCoeff (shiftSeries y (G.graphEval K P)) =
      MvPolynomial.aeval (Sum.elim y (G.expPt K y)) P := by
  rw [shiftSeries_graphEval G y P, constantCoeff_aeval]
  refine congrArg (fun v => MvPolynomial.aeval v P) (funext fun j => ?_)
  rcases j with i | i
  · simp [ProdModule.graphSer, ← mvPowerSeries_C_eq_algebraMap]
  · simp [ProdModule.graphSer, ← mvPowerSeries_C_eq_algebraMap, G.expSeries_constantCoeff K i]

theorem graphEval_rename_inl (p : MvPolynomial (Fin G.n) K) :
    G.graphEval K (MvPolynomial.rename Sum.inl p) = MvPolynomial.aeval MvPowerSeries.X p := by
  rw [ProdModule.graphEval, MvPolynomial.aeval_rename]
  rfl

theorem cc_shift_poly (y : Fin G.n → K) (p : MvPolynomial (Fin G.n) K) :
    MvPowerSeries.constantCoeff (shiftSeries y (MvPolynomial.aeval MvPowerSeries.X p)) =
      MvPolynomial.aeval y p := by
  rw [← graphEval_rename_inl, cc_shift_graphEval, MvPolynomial.aeval_rename]
  rfl

theorem isRestricted_graphEval (ρ : Fin G.n → ℝ) (P : MvPolynomial (Fin G.n ⊕ Fin G.n) K) :
    MvPowerSeries.IsRestricted ρ (G.graphEval K P) :=
  isEntireSer_aeval (G.graphSer K) (by
    rintro (i | i)
    · exact isEntireSer_X G i
    · exact isEntireSer_expSeries G i) P ρ

/-- `L_Z` does not depend on the base point in `Z`. -/
theorem relSysSet_base (Z : Set (Fin G.n → K)) (a a' : Fin G.n → K) (ha : a ∈ Z) (ha' : a' ∈ Z) :
    G.relSysSet Z a' = G.relSysSet Z a := by
  have key : ∀ (b b' : Fin G.n → K), b ∈ Z → ∀ lam c,
      (∀ u ∈ Z, G.form K lam c (G.nu (u - b')) = 0) →
        (∀ u ∈ Z, G.form K lam c (G.nu (u - b)) = 0) := by
    intro b b' hb lam c h u hu
    have hsplit : G.nu (u - b) = G.nu (u - b') - G.nu (b - b') := by
      rw [← G.nu_sub]; congr 1; abel
    rw [hsplit, map_sub, h u hu, h b hb, sub_zero]
  simp only [ProdModule.relSysSet]
  congr 1
  funext lam
  congr 1
  ext c
  exact ⟨key a a' ha lam c, key a' a ha' lam c⟩

/-! ### Step 1: regular points -/

theorem exists_nat_of_lt {x : WithBot ℕ∞} {k : ℕ} (h0 : 0 ≤ x) (hx : x < k) :
    ∃ e : ℕ, x ≤ e ∧ e < k := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact absurd hx (not_lt.2 (by exact_mod_cast le_top))
    | coe m => exact ⟨m, le_rfl, by exact_mod_cast hx⟩

/-- **`thm:AL` at a regular point.** -/
theorem regular_point_core (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V Z : Set (Fin G.n → K))
    (hV : IsZarClosed V) (hZ : IsIrred Z) (a : Fin G.n → K)
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (hZV : ∀ u ∈ Z, (∀ i, ‖u i - a i‖ ≤ ρ i) → G.expPt K u ∈ V)
    (a' : Fin G.n → K) (ha'Z : a' ∈ Z) (ha'near : ∀ i, ‖a' i - a i‖ ≤ ρ i)
    (hreg : IsRegularLocalRing (LocQuot Z a')) :
    transl (G.expPt K a') ((G.relSysSet Z a').specialSet K) ⊆ V := by
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  set Z' := transl (-a') Z with hZ'def
  have hZ' : IsIrred Z' := isIrred_transl (-a') hZ
  haveI hPprime := hZ'.2
  have hmemZ' : ∀ y, y ∈ Z' ↔ a' + y ∈ Z := fun y => by
    rw [mem_transl_iff, sub_neg_eq_add, add_comm]
  have h0Z' : (0 : Fin G.n → K) ∈ Z' := by rw [hmemZ']; simpa using ha'Z
  have hreg' : IsRegularLocalRing (LocQuot Z' 0) :=
    .of_ringEquiv (R := LocQuot Z a') (translateEquiv' Z a').symm
  obtain ⟨d, hd⟩ := exists_varDim_eq Z hZ.2
  have hdZ' : varDim Z' = d := by rw [hZ'def, varDim_transl]; exact hd
  have hdim0 : (d : WithBot ℕ∞) ≤ ringKrullDim (LocQuot Z' 0) := by
    rw [ringKrullDim_locQuot Z' hZ'.2 0 h0Z', hdZ']
  obtain ⟨h𝔭prime, h𝔭dim⟩ := germ_isPrime_of_regular Z' hreg' (fun i => MvPowerSeries.X i)
    (fun i => by simp) d hdim0
  set 𝔭 := Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap K (MvPowerSeries (Fin G.n) K))
    (fun i => MvPowerSeries.X i) f) '' (vanishingIdeal K Z' : Set (MvPolynomial (Fin G.n) K)))
    with h𝔭def
  haveI := h𝔭prime
  have h𝔭span : 𝔭 = Ideal.span ((MvPolynomial.aeval MvPowerSeries.X :
      MvPolynomial (Fin G.n) K →ₐ[K] MvPowerSeries (Fin G.n) K) '' vanishingIdeal K Z') := rfl
  have hI0 : vanishingIdeal K Z' ≤ MvPolynomial.idealOfVars (Fin G.n) K := by
    intro p hp
    have hp0 := (mem_vanishingIdeal_iff.1 hp) 0 h0Z'
    rw [← pow_one (MvPolynomial.idealOfVars (Fin G.n) K), MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    have : d = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]; omega
    subst this
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    exact hp0
  have hx : ∀ p, MvPolynomial.aeval (R := K) (G.xS K 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.aeval MvPowerSeries.X p) := by
    intro p
    have : G.xS K 𝔭 = fun i => Ideal.Quotient.mkₐ K 𝔭 (MvPowerSeries.X i) := rfl
    rw [this, ← MvPolynomial.comp_aeval_apply]
    rfl
  have hxZ' : ∀ p ∈ vanishingIdeal K Z', MvPolynomial.aeval (R := K) (G.xS K 𝔭) p = 0 := fun p hp => by
    rw [hx, Ideal.Quotient.eq_zero_iff_mem, h𝔭span]
    exact Ideal.subset_span ⟨p, hp, rfl⟩
  have hcontr : ∀ p, MvPolynomial.aeval (R := K) (G.xS K 𝔭) p = 0 → p ∈ vanishingIdeal K Z' := by
    intro p hp
    rw [hx, Ideal.Quotient.eq_zero_iff_mem, h𝔭span] at hp
    exact Intrinsic.mem_of_aeval_mem_span (fun i => MvPowerSeries.X i) (fun i => by simp) _ hI0 p hp
  set L := G.relSysSet Z a' with hLdef
  have hlie : ∀ lam c, c ∈ L.R lam ↔
      Intrinsic.lieForm G (C := K) lam c ∈ vanishingIdeal K Z' := by
    intro lam c
    rw [G.mem_relSysSet_iff, mem_vanishingIdeal_iff]
    constructor
    · intro h y hy
      rw [Intrinsic.aeval_lieForm]
      have := h (a' + y) ((hmemZ' y).1 hy)
      simpa using this
    · intro h u hu
      have := h (u - a') (by rw [hmemZ']; simpa using hu)
      rwa [Intrinsic.aeval_lieForm] at this
  have hformx : ∀ lam c, G.form (SS K G.n 𝔭) lam c (G.nu (G.xS K 𝔭)) =
      MvPolynomial.aeval (R := K) (G.xS K 𝔭) (Intrinsic.lieForm G (C := K) lam c) :=
    fun lam c => (Intrinsic.aeval_lieForm G (C := K) (A := SS K G.n 𝔭) lam c _).symm
  have hsat : L.Sat (G.xS K 𝔭) := (G.mem_subspace_iff _ _).2 fun lam c hc => by
    rw [hformx]; exact hxZ' _ ((hlie lam c).1 hc)
  have hRx : ∀ lam, (G.relSysOf (G.xS K 𝔭)).R lam ≤ L.R lam := fun lam c hc => by
    rw [G.mem_relSysOf_iff, hformx] at hc
    exact (hlie lam c).2 (hcontr _ hc)
  have hdimL : L.dim ≤ (G.relSysOf (G.xS K 𝔭)).dim :=
    Submodule.finrank_mono (G.subspace_anti hRx Kb)
  obtain ⟨hHconn, hHdim⟩ := special_isConnAlgSubgroup_proof G (C := K) L
  set e' := G.expPt K a' with he'def
  have he'V : e' ∈ V := hZV a' ha'Z ha'near
  set J : Ideal (MvPolynomial (Fin G.n) K) :=
    (vanishingIdeal K V).map ((shift e').symm : MvPolynomial (Fin G.n) K →+* _) ⊔
      L.specialIdeal K with hJdef
  -- the series `f(e_G(a') + e_G(X))` lie in `𝔭`
  have hF1 : ∀ f ∈ vanishingIdeal K V,
      MvPolynomial.aeval (R := K) (G.eS K 𝔭) ((shift e').symm f) = 0 := by
    intro f hf
    set Qf : MvPolynomial (Fin G.n ⊕ Fin G.n) K :=
      MvPolynomial.aeval (fun i => MvPolynomial.C (e' i) + MvPolynomial.X (Sum.inr i)) f
    have hQf : ∀ v : Fin G.n ⊕ Fin G.n → K,
        MvPolynomial.aeval v Qf = MvPolynomial.aeval (fun i => e' i + v (Sum.inr i)) f := by
      intro v
      simp only [Qf]
      rw [MvPolynomial.comp_aeval_apply]
      simp
    have hser : MvPolynomial.aeval (G.expSeries K) ((shift e').symm f) = G.graphEval K Qf := by
      have h1 : (MvPolynomial.aeval (G.expSeries K)).comp
          ((shift e').symm : MvPolynomial (Fin G.n) K →ₐ[K] MvPolynomial (Fin G.n) K) =
          (MvPolynomial.aeval (G.graphSer K)).comp
            (MvPolynomial.aeval (fun i => MvPolynomial.C (e' i) + MvPolynomial.X (Sum.inr i))) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [shift, ProdModule.graphSer, add_comm, ← mvPowerSeries_C_eq_algebraMap]
      exact AlgHom.congr_fun h1 f
    obtain ⟨k, hk⟩ := pow_mem_span_of_vanish ρ hρ (vanishingIdeal K Z') (G.graphEval K Qf)
      (isRestricted_graphEval G ρ _) (by
        intro y hy hPy
        have hyZ' : y ∈ Z' := by
          rw [← zeroLocus_vanishingIdeal_of_closed' hZ'.1, mem_zeroLocus_iff]
          intro p hp
          rw [← cc_shift_poly G y p]
          exact hPy p hp
        rw [cc_shift_graphEval, hQf]
        simp only [Sum.elim_inr]
        have hnear : ∀ i, ‖(a' + y) i - a i‖ ≤ ρ i := by
          intro i
          calc ‖(a' + y) i - a i‖ = ‖(a' i - a i) + y i‖ := by
                congr 1; simp only [Pi.add_apply]; ring
            _ ≤ max ‖a' i - a i‖ ‖y i‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ ρ i := max_le (ha'near i) (hy i)
        have hmem := hZV (a' + y) ((hmemZ' y).1 hyZ') hnear
        rw [← zeroLocus_vanishingIdeal_of_closed' hV, mem_zeroLocus_iff] at hmem
        have := hmem f hf
        rw [expPt_add] at this
        exact this)
    have hmem𝔭 : MvPolynomial.aeval (G.expSeries K) ((shift e').symm f) ∈ 𝔭 := by
      rw [hser]
      exact h𝔭prime.mem_of_pow_mem k (h𝔭span ▸ hk)
    rw [MvPolynomial.aeval_def, Intrinsic.eval_eS_eq G 𝔭]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmem𝔭
  have hJ : ∀ f ∈ J, MvPolynomial.aeval (R := K) (G.eS K 𝔭) f = 0 := by
    have : J ≤ RingHom.ker (MvPolynomial.aeval (R := K) (G.eS K 𝔭) :
        MvPolynomial (Fin G.n) K →ₐ[K] SS K G.n 𝔭).toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro f hf
        rw [Ideal.mem_comap, RingHom.mem_ker]
        exact hF1 f hf
      · intro f hf
        rw [RingHom.mem_ker]
        have := (Ideal.mem_iInf.1 hf) ⟨𝔭, h𝔭prime, hsat⟩
        rw [RingHom.mem_ker] at this
        simpa [MvPolynomial.aeval_def] using this
    exact fun f hf => RingHom.mem_ker.1 (this hf)
  set V'' := zeroLocus K J with hV''def
  have hV''sub : V'' ⊆ L.specialSet K := zeroLocus_anti_mono le_sup_right
  have h0V'' : (0 : Fin G.n → K) ∈ V'' := by
    rw [mem_zeroLocus_iff]
    have : J ≤ RingHom.ker (MvPolynomial.aeval (0 : Fin G.n → K) :
        MvPolynomial (Fin G.n) K →ₐ[K] K).toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro f hf
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change MvPolynomial.aeval 0 ((shift e').symm f) = 0
        rw [aeval_shift_symm, zero_add]
        exact (mem_vanishingIdeal_iff.1 hf) e' he'V
      · intro f hf
        rw [RingHom.mem_ker]
        exact (mem_zeroLocus_iff.1 hHconn.1.zero_mem) f hf
    exact fun f hf => RingHom.mem_ker.1 (this hf)
  have hVeq : V'' = L.specialSet K := by
    by_contra hne
    have hlt : ¬ ((L.dim : WithBot ℕ∞) ≤ varDim V'') := fun hle =>
      hne (eq_of_subset_of_le_varDim ⟨J, rfl⟩ ⟨hHconn.1.closed, hHconn.2⟩ hV''sub L.dim hHdim hle)
    have hnn : (0 : WithBot ℕ∞) ≤ varDim V'' := by
      have : Nontrivial (MvPolynomial (Fin G.n) K ⧸ vanishingIdeal K V'') := by
        refine Ideal.Quotient.nontrivial_iff.2 fun htop => ?_
        have h1 : (1 : MvPolynomial (Fin G.n) K) ∈ vanishingIdeal K V'' := htop ▸ Submodule.mem_top
        have := (mem_vanishingIdeal_iff.1 h1) 0 h0V''
        simp at this
      exact ringKrullDim_nonneg_of_nontrivial
    obtain ⟨e, he, heL⟩ := exists_nat_of_lt hnn (lt_of_not_ge hlt)
    obtain ⟨s, hs, hind⟩ := formalAS_proof G hP hT 𝔭 d h𝔭dim
    have hcard := Intrinsic.card_le_locusTrdeg G 𝔭 s hind
    have hT1 : Algebra.trdeg K (Algebra.adjoin K (Set.range (G.xS K 𝔭))) ≤ d :=
      Intrinsic.trdeg_adjoin_le_of_zeroLocus _ (vanishingIdeal K Z') hxZ' d (by
        rw [zeroLocus_vanishingIdeal_of_closed' hZ'.1, hdZ'])
    have hT2 : Algebra.trdeg K (Algebra.adjoin K (Set.range (G.eS K 𝔭))) ≤ e :=
      Intrinsic.trdeg_adjoin_le_of_zeroLocus _ J hJ e he
    have hsum := Intrinsic.trdeg_adjoin_sum_le (C := K) (G.xS K 𝔭) (G.eS K 𝔭)
    have hle : ((d + (G.relSysOf (G.xS K 𝔭)).dim : ℕ) : Cardinal) ≤ ((d + e : ℕ) : Cardinal) := by
      rw [← hs]
      refine hcard.trans (hsum.trans ?_)
      push_cast
      exact add_le_add hT1 hT2
    have := Nat.cast_le.1 hle
    omega
  rintro _ ⟨y, hy, rfl⟩
  rw [← hVeq] at hy
  rw [← zeroLocus_vanishingIdeal_of_closed' hV, mem_zeroLocus_iff]
  intro f hf
  have := (mem_zeroLocus_iff.1 hy) _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
  change MvPolynomial.aeval y ((shift e').symm f) = 0 at this
  rwa [aeval_shift_symm, add_comm] at this

/-! ### Step 2: density -/

/-- **Density of the regular locus near `a`, analytically.** -/
theorem dens (Z : Set (Fin G.n → K)) (hZ : IsIrred Z) (a : Fin G.n → K) (ha : a ∈ Z)
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (g : MvPolynomial (Fin G.n) K) (hg : g ∉ vanishingIdeal K Z)
    (Q : MvPolynomial (Fin G.n ⊕ Fin G.n) K)
    (hQ : ∀ y : Fin G.n → K, (∀ i, ‖y i‖ ≤ ρ i) → a + y ∈ Z → aeval (a + y) g ≠ 0 →
      aeval (Sum.elim y (G.expPt K y)) Q = 0) :
    aeval (fun _ => (0 : K)) Q = 0 := by
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  set Z' := transl (-a) Z with hZ'def
  have hZ' : IsIrred Z' := isIrred_transl (-a) hZ
  haveI hPprime := hZ'.2
  set P := vanishingIdeal K Z' with hPdef
  have hmemZ' : ∀ y, y ∈ Z' ↔ a + y ∈ Z := fun y => by
    rw [mem_transl_iff, sub_neg_eq_add, add_comm]
  have h0Z' : (0 : Fin G.n → K) ∈ Z' := by rw [hmemZ']; simpa using ha
  set gt := (shift a).symm g with hgtdef
  have hgt : ∀ y, aeval y gt = aeval (a + y) g := fun y => by rw [aeval_shift_symm, add_comm]
  set H := G.graphEval K (Q * rename Sum.inl gt) with hHdef
  have hH : ∃ k : ℕ, H ^ k ∈ Ideal.span ((MvPolynomial.aeval MvPowerSeries.X :
      MvPolynomial (Fin G.n) K →ₐ[K] MvPowerSeries (Fin G.n) K) '' P) := by
    refine pow_mem_span_of_vanish ρ hρ P H (isRestricted_graphEval G ρ _) ?_
    intro y hy hPy
    have hyZ' : y ∈ Z' := by
      rw [← zeroLocus_vanishingIdeal_of_closed' hZ'.1, mem_zeroLocus_iff]
      intro p hp
      rw [← cc_shift_poly G y p]
      exact hPy p hp
    rw [cc_shift_graphEval, map_mul, aeval_rename]
    by_cases hg0 : aeval (a + y) g = 0
    · have : aeval (Sum.elim y (G.expPt K y) ∘ Sum.inl) gt = 0 := by
        rw [show Sum.elim y (G.expPt K y) ∘ Sum.inl = y from rfl, hgt]
        exact hg0
      rw [this, mul_zero]
    · rw [hQ y hy ((hmemZ' y).1 hyZ') hg0, zero_mul]
  by_contra hne
  obtain ⟨k, hk⟩ := hH
  have hcc : MvPowerSeries.constantCoeff (G.graphEval K Q) = aeval (fun _ => (0 : K)) Q := by
    rw [ProdModule.graphEval, constantCoeff_aeval]
    refine congrArg (fun v => MvPolynomial.aeval v Q) (funext fun j => ?_)
    rcases j with i | i
    · simp [ProdModule.graphSer]
    · simp [ProdModule.graphSer, G.expSeries_constantCoeff K i]
  have hunit : IsUnit (G.graphEval K Q) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hcc]
    exact isUnit_iff_ne_zero.2 hne
  have hHeq : H = G.graphEval K Q * MvPolynomial.aeval MvPowerSeries.X gt := by
    rw [hHdef, ← graphEval_rename_inl, ProdModule.graphEval, ProdModule.graphEval,
      ProdModule.graphEval, map_mul]
  obtain ⟨w, hw⟩ := hunit
  have hgk : MvPolynomial.aeval MvPowerSeries.X (gt ^ k) ∈ Ideal.span
      ((MvPolynomial.aeval MvPowerSeries.X :
        MvPolynomial (Fin G.n) K →ₐ[K] MvPowerSeries (Fin G.n) K) '' P) := by
    have : MvPolynomial.aeval MvPowerSeries.X (gt ^ k) =
        ((w⁻¹ : (MvPowerSeries (Fin G.n) K)ˣ) : MvPowerSeries (Fin G.n) K) ^ k * H ^ k := by
      rw [hHeq, mul_pow, ← hw, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, map_pow]
    rw [this]
    exact Ideal.mul_mem_left _ _ hk
  have hI0 : P ≤ MvPolynomial.idealOfVars (Fin G.n) K := by
    intro p hp
    have hp0 := (mem_vanishingIdeal_iff.1 hp) 0 h0Z'
    rw [← pow_one (MvPolynomial.idealOfVars (Fin G.n) K), MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    have : d = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]; omega
    subst this
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    exact hp0
  have hgtP : gt ^ k ∈ P := Intrinsic.mem_of_aeval_mem_span (fun i => MvPowerSeries.X i)
    (fun i => by simp) P hI0 _ hgk
  have hgtP' : gt ∈ P := hPprime.mem_of_pow_mem k hgtP
  apply hg
  rw [mem_vanishingIdeal_iff]
  intro z hz
  have := (mem_vanishingIdeal_iff.1 hgtP') (z - a) (by rw [hmemZ']; simpa using hz)
  rwa [hgt, add_sub_cancel] at this

/-! ### The frozen statements -/

/-- **`thm:AL` (Ax-Lindemann), first assertion, frozen form** (`WeakZilberPink.AL`, same type). -/
theorem AL_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V Z : Set (Fin G.n → K))
    (hV : IsZarClosed V) (hZ : IsIrred Z) (a : Fin G.n → K) (ha : a ∈ Z)
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (hZV : ∀ u ∈ Z, (∀ i, ‖u i - a i‖ ≤ ρ i) → G.expPt K u ∈ V) :
    Z ⊆ transl a ((G.relSysSet Z a).lieSet K) ∧
      transl (G.expPt K a) ((G.relSysSet Z a).specialSet K) ⊆ V := by
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  refine ⟨fun u hu => ⟨u - a, (G.mem_subspace_iff _ _).2 fun lam c hc =>
    (G.mem_relSysSet_iff Z a lam c).1 hc u hu, by simp⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← zeroLocus_vanishingIdeal_of_closed' hV, mem_zeroLocus_iff]
  intro f hf
  obtain ⟨g, hg, hreg⟩ := exists_regular_open Z hZ.2
  let Q : MvPolynomial (Fin G.n ⊕ Fin G.n) K :=
    aeval (fun i => MvPolynomial.C (G.expPt K a i + y i) + MvPolynomial.X (Sum.inr i)) f
  have hQv : ∀ v : Fin G.n ⊕ Fin G.n → K,
      aeval v Q = aeval (fun i => G.expPt K a i + y i + v (Sum.inr i)) f := by
    intro v
    simp only [Q]
    rw [MvPolynomial.comp_aeval_apply]
    simp
  have hQ0 := dens G Z hZ a ha ρ hρ g hg Q (fun y' hy' hZy' hgy' => by
    have hr := hreg (a + y') hZy' hgy'
    have hnear : ∀ i, ‖(a + y') i - a i‖ ≤ ρ i := fun i => by simpa using hy' i
    have hsub := regular_point_core G hP hT V Z hV hZ a ρ hρ hZV (a + y') hZy' hnear hr
    rw [relSysSet_base G Z a (a + y') ha hZy'] at hsub
    have hmem := hsub ⟨y, hy, rfl⟩
    rw [← zeroLocus_vanishingIdeal_of_closed' hV, mem_zeroLocus_iff] at hmem
    have := hmem f hf
    have hfun : (fun i => G.expPt K a i + y i + Sum.elim y' (G.expPt K y') (Sum.inr i)) =
        G.expPt K (a + y') + y := by
      funext i
      simp only [Sum.elim_inr, expPt_add, Pi.add_apply]
      ring
    rw [hQv, hfun]
    exact this)
  rw [hQv] at hQ0
  have hfun : (fun i => G.expPt K a i + y i + 0) = G.expPt K a + y := by
    funext i
    simp
  rw [hfun] at hQ0
  exact hQ0

/-- **`thm:AL`, maximal case**, with the frozen `special_exp_image` (task S6) as the hypothesis
`hS6`. Otherwise the type of the frozen `WeakZilberPink.AL_maximal`. -/
theorem AL_maximal_of
    (hS6 : ∀ R : G.RelSys, G.expPt K '' R.lieSet K = R.specialSet K)
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V Z : Set (Fin G.n → K))
    (hV : IsZarClosed V) (hZ : IsIrred Z) (a : Fin G.n → K) (ha : a ∈ Z)
    (hZV : ∀ u ∈ Z, G.expPt K u ∈ V)
    (hmax : ∀ Z' : Set (Fin G.n → K), IsIrred Z' → Z ⊆ Z' → (∀ u ∈ Z', G.expPt K u ∈ V) →
      Z' = Z) :
    Z = transl a ((G.relSysSet Z a).lieSet K) ∧
      G.expPt K '' Z = transl (G.expPt K a) ((G.relSysSet Z a).specialSet K) := by
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hρ1 : ∀ i : Fin G.n, ∃ c : K, c ≠ 0 ∧ ‖c‖ = (fun _ => (1 : ℝ)) i :=
    fun _ => ⟨1, one_ne_zero, norm_one⟩
  obtain ⟨h1, h2⟩ := AL_proof G hP hT V Z hV hZ a ha (fun _ => 1) hρ1 (fun u hu _ => hZV u hu)
  set L := G.relSysSet Z a
  obtain ⟨hLconn, -⟩ := lieSet_isConnAlgSubgroup_proof G (C := K) L
  have hZ1 : IsIrred (transl a (L.lieSet K)) := isIrred_transl a ⟨hLconn.1.closed, hLconn.2⟩
  have hexp : ∀ s ∈ L.lieSet K, G.expPt K s ∈ L.specialSet K := fun s hs => by
    rw [← hS6 L]; exact ⟨s, hs, rfl⟩
  have hZ1V : ∀ u ∈ transl a (L.lieSet K), G.expPt K u ∈ V := by
    rintro _ ⟨s, hs, rfl⟩
    rw [expPt_add]
    exact h2 ⟨_, hexp s hs, rfl⟩
  have heq := hmax _ hZ1 h1 hZ1V
  refine ⟨heq.symm, ?_⟩
  calc G.expPt K '' Z = G.expPt K '' transl a (L.lieSet K) := by rw [heq]
    _ = transl (G.expPt K a) (L.specialSet K) := by
      ext w
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨_, hexp s hs, (expPt_add G a s).symm⟩
      · rintro ⟨h, hh, rfl⟩
        rw [← hS6 L] at hh
        obtain ⟨s, hs, rfl⟩ := hh
        exact ⟨a + s, ⟨s, hs, rfl⟩, expPt_add G a s⟩

end ALProof

end

end WeakZilberPink
