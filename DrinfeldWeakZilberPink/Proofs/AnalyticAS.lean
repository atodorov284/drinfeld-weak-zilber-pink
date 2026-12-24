module

public import DrinfeldWeakZilberPink.Proofs.FormalASVariety
public import DrinfeldWeakZilberPink.Infra.RelSys
public import DrinfeldWeakZilberPink.Unified.Consequences.Intersections
public import DrinfeldWeakZilberPink.Unified.SupportingV2
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Order.Filter.Cofinite.Lift
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RingTheory.Huber.Bounded
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `thm:analyticAS` (analytic Ax-Schanuel) (task C3)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 2, task C3.
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:analyticAS`.

Route (as in the proof of `DenisAxSchanuel.analytic_graph_dim_general`): for the prime `𝔓` of
`𝒯 = K⟨U/ρ⟩` the affinoid completion `exists_formal_point` gives a point `a` of the polydisc and a
prime `𝔭` of `K⟦X⟧` with `dim 𝒯/𝔓 ≤ dim K⟦X⟧/𝔭` and `f ∈ 𝔓 ↔ f(a + X) ∈ 𝔭`. The Taylor map
`f ↦ f(a + X)` (`shiftSeries a`) is a ring homomorphism on entire series (`shiftSeries_aeval`), it
sends `U_i` to `a_i + X_i` and `e_{φ_i}(U_i)` to `e_{φ_i}(a_i) + e_{φ_i}(X_i)`
(`DenisAxSchanuel.shiftSeries_addX`). Hence the formal family `(S, x)`, `S = K⟦X⟧/𝔭`, has
`(a + x, e_G(a) + e_G(x)) ∈ W`, and

* `dim 𝒯/𝔓 + dim L_x ≤ dim W` by `formalAS_proof` and `card_le_varDim_of_point` (translation by
  constants preserves algebraic independence, `algebraicIndependent_add_algebraMap`);
* `L_Y ⊇ L_x`, i.e. every relation of `x` is a relation of `Y` (`relSysOf_le_relSysAnalytic`), so
  `dim L_Y ≤ dim L_x`;
* if `dim W < dim Y + n` then `dim L_x < n`, and `e_G(U) - e_G(a)` lies on `H_{L_x}` along `Y`,
  because `e_G(x)` lies on `H_{L_x}` (`eS_mem_special_relSysOf`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

/-! ### Generalities -/

/-- Translating an algebraically independent family by constants keeps it independent. -/
theorem algebraicIndependent_add_algebraMap {ι R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {x : ι → A} (hx : AlgebraicIndependent R x) (c : ι → R) :
    AlgebraicIndependent R (fun j => algebraMap R A (c j) + x j) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  have hcomp : (MvPolynomial.aeval fun j => algebraMap R A (c j) + x j) =
      (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval fun j => MvPolynomial.C (c j) + MvPolynomial.X j) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  have hinv : (MvPolynomial.aeval fun j => MvPolynomial.X j - MvPolynomial.C (c j)).comp
      (MvPolynomial.aeval fun j => MvPolynomial.C (c j) + MvPolynomial.X j) =
        AlgHom.id R (MvPolynomial ι R) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  have hinj : Function.Injective
      (MvPolynomial.aeval (R := R) fun j => (MvPolynomial.C (c j) + MvPolynomial.X j :
        MvPolynomial ι R)) := by
    intro p q hpq
    have := congrArg (MvPolynomial.aeval (R := R) fun j => MvPolynomial.X j - MvPolynomial.C (c j))
      hpq
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hinv, AlgHom.id_apply, AlgHom.id_apply] at this
  rw [hcomp, AlgHom.coe_comp]
  exact hx.comp hinj

/-- `WithBot ℕ∞` bookkeeping: `Y + a ≤ W < Y + n` forces `a < n`. -/
theorem lt_of_add_le_of_lt_add {Y W : WithBot ℕ∞} {a n : ℕ} (h1 : Y + a ≤ W) (h2 : W < Y + n) :
    a < n := by
  induction Y using WithBot.recBotCoe with
  | bot => simp at h2
  | coe Y =>
    induction Y using ENat.recTopCoe with
    | top =>
      exfalso
      have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) + (a : WithBot ℕ∞) = ⊤ := rfl
      have h4 : ((⊤ : ℕ∞) : WithBot ℕ∞) + (n : WithBot ℕ∞) = ⊤ := rfl
      rw [h3] at h1
      rw [h4] at h2
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    | coe Y =>
      have h := lt_of_le_of_lt h1 h2
      have h' : ((Y + a : ℕ) : WithBot ℕ∞) < ((Y + n : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast h
      have h'' : Y + a < Y + n := by exact_mod_cast h'
      omega

/-! ### The Taylor map on entire series -/

theorem mvPowerSeries_C_eq_algebraMap {σ R : Type*} [CommRing R] (b : R) :
    (MvPowerSeries.C b : MvPowerSeries σ R) = algebraMap R (MvPowerSeries σ R) b := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

section Taylor

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {n : ℕ}

/-- A power series is entire: restricted for every radius vector. -/
def IsEntireSer (f : MvPowerSeries (Fin n) K) : Prop := ∀ r : Fin n → ℝ, MvPowerSeries.IsRestricted r f

omit [CompleteSpace K] in
theorem isEntireSer_aeval {ι : Type*} (y : ι → MvPowerSeries (Fin n) K) (hy : ∀ j, IsEntireSer (y j))
    (P : MvPolynomial ι K) : IsEntireSer (MvPolynomial.aeval y P) := by
  intro r
  induction P using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.aeval_C]
    exact MvPowerSeries.isRestricted_C r _
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hy j r)

/-- **The Taylor map is a ring homomorphism on entire series**: `P(y)(a + X) = P(y(a + X))`. -/
theorem shiftSeries_aeval {ι : Type*} (a : Fin n → K) (y : ι → MvPowerSeries (Fin n) K)
    (hy : ∀ j, IsEntireSer (y j)) (P : MvPolynomial ι K) :
    shiftSeries a (MvPolynomial.aeval y P) =
      MvPolynomial.aeval (fun j => shiftSeries a (y j)) P := by
  classical
  set R0 : ℝ := 1 + ∑ i, ‖a i‖ with hR0
  haveI : Fact (0 < R0) := ⟨by positivity⟩
  have hc : ∀ i, ‖a i‖ ≤ R0 := fun i => by
    have := Finset.single_le_sum (f := fun j => ‖a j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  let sub := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => R0)
  let Γ : MvPolynomial ι K →+* sub :=
    MvPolynomial.eval₂Hom (algebraMap K sub) (fun j => ⟨y j, hy j _⟩)
  have hΓ : ∀ Q, ((Γ Q : sub) : MvPowerSeries (Fin n) K) = MvPolynomial.aeval y Q := by
    intro Q
    have : sub.subtype.comp Γ = (MvPolynomial.aeval y).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro b; simp [Γ]; rfl
      · intro x; simp [Γ]
    exact RingHom.congr_fun this Q
  let T := TauCeti.MvPowerSeries.restrictedTranslate (r := fun _ : Fin n => R0) a hc
  let Φ : MvPolynomial ι K →+* MvPowerSeries (Fin n) K := sub.subtype.comp (T.toRingHom.comp Γ)
  have hΦ : ∀ Q, Φ Q = shiftSeries a (MvPolynomial.aeval y Q) := by
    intro Q
    simp only [Φ, RingHom.comp_apply, Subring.subtype_apply]
    rw [← hΓ Q]
    exact coe_translate_eq_shiftSeries a hc (Γ Q)
  have hext : Φ = (MvPolynomial.aeval (fun j => shiftSeries a (y j))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro b
      rw [hΦ]
      simp only [MvPolynomial.aeval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h0 := coe_translate_eq_shiftSeries a hc (algebraMap K sub b)
      rw [AlgHom.commutes] at h0
      exact h0.symm
    · intro j
      rw [hΦ]
      simp only [MvPolynomial.aeval_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← hΦ, hext]
  rfl

end Taylor

/-! ### The analytic setting -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

include Fq in
/-- `K` has characteristic `p = char 𝔽_q`, and `Q₀ = q` is a power of `p` with `Q₀ ≥ 2`. -/
theorem charP_K : CharP K (ringChar Fq) := by
  have hch : CharP (RatFunc Fq) (ringChar Fq) :=
    (RingHom.charP_iff_charP (algebraMap Fq (RatFunc Fq)) (ringChar Fq)).mp inferInstance
  exact (RingHom.charP_iff_charP (algebraMap (RatFunc Fq) K) (ringChar Fq)).mp hch

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem Q0_eq_pow (i : Fin G.n) : ∃ m, (G.φ i).Q0 = ringChar Fq ^ m := by
  obtain ⟨f, _, hf⟩ := FiniteField.card Fq (ringChar Fq)
  exact ⟨(f : ℕ) * (G.φ i).s, by rw [DrinfeldData.Q0, hf, ← pow_mul]⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist K] in
/-- `e_{φ_i}` converges everywhere on `K` (coefficients pushed from `Kb`). -/
theorem summable_expCoeffC (i : Fin G.n) (z : K) :
    Summable fun m => G.expCoeffC K i m * z ^ ((G.φ i).Q0 ^ m) := by
  have := summable_expCoeff ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)) z
  simp only [DrinfeldData.expCoeff_mapAlgHom, DrinfeldData.mapAlgHom_Q0] at this
  exact this

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `e_{φ_i}(U_i)` is entire. -/
theorem isEntireSer_expSeries (i : Fin G.n) : IsEntireSer (G.expSeries K i) := by
  intro r
  have h1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt |r i| h1
  refine addX_isRestricted_of_summable _ (two_le_Q0 (G.φ i)) _ i r (theta Fq K ^ N) ?_
    (summable_expCoeffC G i _)
  rw [norm_pow, CinfField.norm_theta (Fq := Fq)]
  exact hN.le

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [IsScalarTower (RatFunc Fq) Kb K] in
theorem isEntireSer_X (i : Fin G.n) : IsEntireSer (MvPowerSeries.X i : MvPowerSeries (Fin G.n) K) :=
  fun r => MvPowerSeries.isRestricted_X r i

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem shiftSeries_expSeries (a : Fin G.n → K) (i : Fin G.n) :
    shiftSeries a (G.expSeries K i) =
      MvPowerSeries.C (G.expPt K a i) + G.expSeries K i := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI := charP_K (Fq := Fq) (K := K)
  exact shiftSeries_addX (ringChar Fq) _ (two_le_Q0 (G.φ i)) (Q0_eq_pow G i) _ a i

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem shiftSeries_X (a : Fin G.n → K) (i : Fin G.n) :
    shiftSeries a (MvPowerSeries.X i : MvPowerSeries (Fin G.n) K) =
      MvPowerSeries.C (a i) + MvPowerSeries.X i := by
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI := charP_K (Fq := Fq) (K := K)
  conv_lhs => rw [← addX_inputCoeff (G.φ i).Q0 i]
  rw [shiftSeries_addX (ringChar Fq) _ (two_le_Q0 (G.φ i)) (Q0_eq_pow G i), addConst_inputCoeff,
    addX_inputCoeff]

/-! ### Linear forms as polynomials -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem ProdModule.form_algHom {A B : Type*} [CommRing A] [Algebra Kb A] [CommRing B] [Algebra Kb B]
    (ψ : A →ₐ[Kb] B) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    G.form B lam c (fun i => ψ (v i)) = ψ (G.form A lam c v) := by
  simp [form, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes]

/-- The polynomial `ℓ_c(ν(U)) = ∑_{i ∈ I_λ} c_i β_i U_i^{m_i}` over `K`. -/
def ProdModule.Pform (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) : MvPolynomial (Fin G.n) K :=
  G.form (MvPolynomial (Fin G.n) K) lam c (G.nu MvPolynomial.X)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem aeval_Pform {A : Type*} [CommRing A] [Algebra K A] [Algebra Kb A] [IsScalarTower Kb K A]
    (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    MvPolynomial.aeval v (G.Pform (K := K) lam c) = G.form A lam c (G.nu v) := by
  have := G.form_algHom ((MvPolynomial.aeval v).restrictScalars Kb) lam c
    (G.nu (MvPolynomial.X : Fin G.n → MvPolynomial (Fin G.n) K))
  rw [← G.nu_map] at this
  simp only [AlgHom.restrictScalars_apply, MvPolynomial.aeval_X] at this
  rw [Pform, ← this]

/-! ### The formal family at a point of maximal height -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The Taylor expansion of `P(U, e_G(U))` at `a` is `P(a + X, e_G(a) + e_G(X))`. -/
theorem shiftSeries_graphEval (a : Fin G.n → K) (P : MvPolynomial (Fin G.n ⊕ Fin G.n) K) :
    shiftSeries a (G.graphEval K P) = MvPolynomial.aeval (fun j =>
      algebraMap K (MvPowerSeries (Fin G.n) K) (Sum.elim a (G.expPt K a) j) + G.graphSer K j) P := by
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  have hent : ∀ j, IsEntireSer (G.graphSer K j) := by
    rintro (i | i)
    · exact isEntireSer_X G i
    · exact isEntireSer_expSeries G i
  unfold ProdModule.graphEval
  rw [shiftSeries_aeval a _ hent P]
  refine congrArg (fun y => MvPolynomial.aeval y P) (funext fun j => ?_)
  rcases j with i | i
  · simp [graphSer, shiftSeries_X, mvPowerSeries_C_eq_algebraMap]
  · simp [graphSer, shiftSeries_expSeries, mvPowerSeries_C_eq_algebraMap]

/-- **Core of `thm:analyticAS`.** The formal family `(S, x)` at a point `a` of maximal height on
`Y = V(𝔓)` satisfies `dim Y + dim L_x ≤ dim W`. -/
theorem analytic_core (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (I : Ideal (MvPolynomial (Fin G.n ⊕ Fin G.n) K))
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (𝔓 : Ideal (polydiscRing K ρ)) [𝔓.IsPrime]
    (hI : ∀ P ∈ I, OnPrime 𝔓 (G.graphEval K P)) :
    ∃ (a : Fin G.n → K) (𝔭 : Ideal (MvPowerSeries (Fin G.n) K)) (_ : 𝔭.IsPrime),
      (∀ f : polydiscRing K ρ, f ∈ 𝔓 ↔ shiftSeries a (f : MvPowerSeries (Fin G.n) K) ∈ 𝔭) ∧
      ringKrullDim (polydiscRing K ρ ⧸ 𝔓) + ((G.relSysOf (G.xS K 𝔭)).dim : WithBot ℕ∞) ≤
        varDim (MvPolynomial.zeroLocus K I) := by
  obtain ⟨a, 𝔭, h𝔭, _, hdim, hiff⟩ := exists_formal_point (Fq := Fq) ρ hρ 𝔓
  haveI := h𝔭
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  refine ⟨a, 𝔭, h𝔭, hiff, ?_⟩
  refine withBot_add_le_of_forall_nat fun h hh => ?_
  obtain ⟨s, hs, hind⟩ := formalAS_proof G hP hT 𝔭 h (hh.trans hdim)
  let w : Fin G.n ⊕ Fin G.n → K := Sum.elim a (G.expPt K a)
  let zL : Fin G.n ⊕ Fin G.n → LL K G.n 𝔭 := fun j => algebraMap K (LL K G.n 𝔭) (w j) + G.graphL K 𝔭 j
  have hind' : AlgebraicIndependent K (fun j : s => zL j) :=
    algebraicIndependent_add_algebraMap hind (fun j => w j)
  let ψ : MvPowerSeries (Fin G.n) K →ₐ[K] LL K G.n 𝔭 :=
    (IsScalarTower.toAlgHom K (SS K G.n 𝔭) (LL K G.n 𝔭)).comp (Ideal.Quotient.mkₐ K 𝔭)
  have hψ : ∀ j, ψ (algebraMap K _ (w j) + G.graphSer K j) = zL j := by
    intro j
    rw [map_add, AlgHom.commutes]
    rcases j with i | i <;> rfl
  have hz : ∀ P ∈ I, MvPolynomial.aeval zL P = 0 := by
    intro P hP
    have hent : IsEntireSer (G.graphEval K P) := isEntireSer_aeval (G.graphSer K) (by
      rintro (i | i)
      · exact isEntireSer_X G i
      · exact isEntireSer_expSeries G i) P
    have hmem := hI P hP ⟨_, hent ρ⟩ rfl
    rw [hiff] at hmem
    change shiftSeries a (G.graphEval K P) ∈ 𝔭 at hmem
    rw [shiftSeries_graphEval] at hmem
    have h0 : ψ (MvPolynomial.aeval (fun j =>
        algebraMap K (MvPowerSeries (Fin G.n) K) (w j) + G.graphSer K j) P) = 0 := by
      have hmem' : MvPolynomial.aeval (fun j =>
          algebraMap K (MvPowerSeries (Fin G.n) K) (w j) + G.graphSer K j) P ∈ 𝔭 := hmem
      simp only [ψ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.2 hmem', map_zero]
    rw [MvPolynomial.comp_aeval_apply] at h0
    simpa only [hψ] using h0
  have := card_le_varDim_of_point I zL hz s hind'
  rw [hs] at this
  exact_mod_cast this

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Every relation of the formal family `x` at `a` is a relation of `Y`: `L_Y ⊆ L_x`. -/
theorem relSysOf_le_relSysAnalytic {ρ : Fin G.n → ℝ} (𝔓 : Ideal (polydiscRing K ρ))
    (a : Fin G.n → K) (𝔭 : Ideal (MvPowerSeries (Fin G.n) K))
    (hiff : ∀ f : polydiscRing K ρ, f ∈ 𝔓 ↔ shiftSeries a (f : MvPowerSeries (Fin G.n) K) ∈ 𝔭)
    (lam : Fin G.cd.ℓ) : (G.relSysOf (G.xS K 𝔭)).R lam ≤ (G.relSysAnalytic 𝔓).R lam := by
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  intro c hc
  rw [mem_relSysOf_iff] at hc
  apply Submodule.subset_span
  refine ⟨G.form K lam c (G.nu a), fun g hg => ?_⟩
  rw [hiff, hg]
  set κ := G.form K lam c (G.nu a)
  have hF : G.form (MvPowerSeries (Fin G.n) K) lam c (G.nu MvPowerSeries.X) -
      algebraMap K _ κ = MvPolynomial.aeval MvPowerSeries.X (G.Pform lam c - MvPolynomial.C κ) := by
    rw [map_sub, aeval_Pform, MvPolynomial.aeval_C]
  rw [hF, shiftSeries_aeval a _ (fun i => isEntireSer_X G i)]
  simp only [shiftSeries_X]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, MvPolynomial.comp_aeval_apply,
    map_sub, aeval_Pform, MvPolynomial.aeval_C]
  have hsplit : (fun i => Ideal.Quotient.mkₐ K 𝔭 (MvPowerSeries.C (a i) + MvPowerSeries.X i)) =
      (fun i => algebraMap K (SS K G.n 𝔭) (a i)) + G.xS K 𝔭 := by
    funext i
    simp only [map_add, Pi.add_apply]
    rw [mvPowerSeries_C_eq_algebraMap, AlgHom.commutes]
    rfl
  rw [hsplit, G.nu_add, map_add]
  change _ + G.form (SS K G.n 𝔭) lam c (G.nu (G.xS K 𝔭)) - _ = 0
  rw [hc, add_zero, ← aeval_Pform (K := K)]
  have := MvPolynomial.comp_aeval_apply (R := K) a (Algebra.ofId K (SS K G.n 𝔭)) (G.Pform lam c)
  simp only [Algebra.ofId_apply] at this
  rw [← this, aeval_Pform, sub_self]

/-- **`thm:analyticAS` (analytic Ax-Schanuel), frozen form** (`WeakZilberPink.analyticAS` of
`Statement.lean`, same type). -/
theorem analyticAS_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (I : Ideal (MvPolynomial (Fin G.n ⊕ Fin G.n) K))
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (𝔓 : Ideal (polydiscRing K ρ)) [𝔓.IsPrime]
    (hI : ∀ P ∈ I, OnPrime 𝔓 (G.graphEval K P)) :
    ringKrullDim (polydiscRing K ρ ⧸ 𝔓) + ((G.relSysAnalytic 𝔓).dim : WithBot ℕ∞) ≤
        varDim (MvPolynomial.zeroLocus K I) ∧
      (varDim (MvPolynomial.zeroLocus K I) <
          ringKrullDim (polydiscRing K ρ ⧸ 𝔓) + (G.n : WithBot ℕ∞) →
        ∃ (R : G.RelSys) (γ : Fin G.n → K), R.dim < G.n ∧
          ∀ f ∈ R.specialIdeal K, OnPrime 𝔓
            (MvPolynomial.aeval (fun i => G.expSeries K i -
              algebraMap K (MvPowerSeries (Fin G.n) K) (γ i)) f)) := by
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  obtain ⟨a, 𝔭, h𝔭, hiff, hcore⟩ := analytic_core G hP hT I ρ hρ 𝔓 hI
  haveI := h𝔭
  have hdimle : (G.relSysAnalytic 𝔓).dim ≤ (G.relSysOf (G.xS K 𝔭)).dim :=
    Submodule.finrank_mono
      (G.subspace_anti (relSysOf_le_relSysAnalytic G 𝔓 a 𝔭 hiff) Kb)
  refine ⟨le_trans (add_le_add le_rfl (by exact_mod_cast hdimle)) hcore, fun hlt =>
    ⟨G.relSysOf (G.xS K 𝔭), G.expPt K a, lt_of_add_le_of_lt_add hcore hlt, fun f hf g hg => ?_⟩⟩
  rw [hiff, hg]
  have h0 := eS_mem_special_relSysOf G 𝔭 f hf
  have hent : ∀ i, IsEntireSer (G.expSeries K i -
      algebraMap K (MvPowerSeries (Fin G.n) K) (G.expPt K a i)) := fun i r =>
    (isEntireSer_expSeries G i r).sub (by
      rw [← mvPowerSeries_C_eq_algebraMap]
      exact MvPowerSeries.isRestricted_C r _)
  have hshi : ∀ i, shiftSeries a (G.expSeries K i -
      algebraMap K (MvPowerSeries (Fin G.n) K) (G.expPt K a i)) = G.expSeries K i := by
    intro i
    have := shiftSeries_aeval a (fun _ : Unit => G.expSeries K i)
      (fun _ => isEntireSer_expSeries G i) (MvPolynomial.X () - MvPolynomial.C (G.expPt K a i))
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at this
    rw [this, shiftSeries_expSeries, mvPowerSeries_C_eq_algebraMap]
    simp
  rw [shiftSeries_aeval a _ hent f]
  simp only [hshi]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, MvPolynomial.comp_aeval_apply]
  exact h0

end

end WeakZilberPink
