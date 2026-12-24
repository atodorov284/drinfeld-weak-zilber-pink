module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

set_option autoImplicit false

/-!
# Taylor maps at the generic point (helpers for `InvariantCurves.lean`)

General field theory and power series lemmas used for the leaves `exists_taylor` and
`taylor_unique` of `WeakZilberPink/InvariantCurves.lean` (`thm:invariant`, step 2 of the formal
route, `goals/weak-zilber-pink/INVARIANT.md`).

* `ringHom_eq_on_adjoin`: ring maps out of a field agreeing on `K` and `t` agree on `K⟮t⟯`.
* `taylor_unique_aux`: lifts `L → L⟦Z⟧` of the same residue map agreeing on `K⟮t⟯` coincide when
  `L / K(t)` is separable (simple roots lift uniquely).
* `exists_taylor_aux`: for `t` transcendental over `K` with `L / K(t)` finite separable, the map
  `g(t) ↦ g(t + τ)` on `K(t)` extends to a `K`-algebra map `L → L⟦Z⟧` lifting the identity (Hensel's
  lemma in the `Z`-adically complete ring `L⟦Z⟧` applied to the minimal polynomial of a primitive
  element).
-/

namespace WeakZilberPink.Invariant.Aux2

open Polynomial
open scoped IntermediateField

noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Ring maps out of a field that agree on `K` and on `t` agree on `K⟮t⟯`. -/
theorem ringHom_eq_on_adjoin {R : Type*} [CommRing R] (t : L) (D₁ D₂ : L →+* R)
    (hK : ∀ k : K, D₁ (algebraMap K L k) = D₂ (algebraMap K L k)) (ht : D₁ t = D₂ t) :
    ∀ x ∈ K⟮t⟯, D₁ x = D₂ x := by
  let S : IntermediateField K L :=
    { carrier := {x | D₁ x = D₂ x}
      mul_mem' := fun {a b} (ha : D₁ a = D₂ a) (hb : D₁ b = D₂ b) => by
        show D₁ (a * b) = D₂ (a * b)
        rw [map_mul, map_mul, ha, hb]
      add_mem' := fun {a b} (ha : D₁ a = D₂ a) (hb : D₁ b = D₂ b) => by
        show D₁ (a + b) = D₂ (a + b)
        rw [map_add, map_add, ha, hb]
      algebraMap_mem' := hK
      inv_mem' := fun x (hx : D₁ x = D₂ x) => by
        show D₁ x⁻¹ = D₂ x⁻¹
        by_cases h0 : x = 0
        · simp [h0]
        have h1 : D₁ x⁻¹ * D₁ x = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
        have h2 : D₂ x * D₂ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
        calc D₁ x⁻¹ = D₁ x⁻¹ * (D₂ x * D₂ x⁻¹) := by rw [h2, mul_one]
          _ = (D₁ x⁻¹ * D₁ x) * D₂ x⁻¹ := by rw [hx, mul_assoc]
          _ = D₂ x⁻¹ := by rw [h1, one_mul] }
  have hle : K⟮t⟯ ≤ S := IntermediateField.adjoin_simple_le_iff.mpr ht
  exact fun x hx => hle hx

/-- **Uniqueness of lifts.** Two ring maps `L → L⟦Z⟧` that agree on `K`, on `t` and modulo `Z`
coincide when `L / K(t)` is separable algebraic. -/
theorem taylor_unique_aux (t : L) [Algebra.IsSeparable K⟮t⟯ L] (D₁ D₂ : L →+* PowerSeries L)
    (hK : ∀ k : K, D₁ (algebraMap K L k) = D₂ (algebraMap K L k)) (ht : D₁ t = D₂ t)
    (h0 : ∀ g, PowerSeries.constantCoeff (D₁ g) = PowerSeries.constantCoeff (D₂ g)) :
    D₁ = D₂ := by
  have hF := ringHom_eq_on_adjoin t D₁ D₂ hK ht
  refine RingHom.ext fun g => ?_
  set F := K⟮t⟯
  let ι : F →+* L := algebraMap F L
  have hsep : (minpoly F g).Separable := Algebra.IsSeparable.isSeparable F g
  have hι : D₁.comp ι = D₂.comp ι := RingHom.ext fun x => hF x x.2
  have hr : ∀ D : L →+* PowerSeries L,
      ((minpoly F g).map (D.comp ι)).eval (D g) = 0 := fun D => by
    rw [eval_map, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  set P := (minpoly F g).map (D₂.comp ι) with hP
  have hr1 : P.eval (D₁ g) = 0 := by rw [hP, ← hι]; exact hr D₁
  have hr2 : P.eval (D₂ g) = 0 := hr D₂
  by_contra hne
  set δ := D₁ g - D₂ g with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P (D₂ g) δ
  rw [add_sub_cancel, hr1, hr2, zero_add] at hk
  have hk' : δ * (P.derivative.eval (D₂ g) + k * δ) = 0 := by
    linear_combination -hk
  have hk'' := (mul_eq_zero.mp hk').resolve_left hδ0
  have hc := congrArg PowerSeries.constantCoeff hk''
  have hcδ : PowerSeries.constantCoeff δ = 0 := by
    rw [hδ, map_sub, h0, sub_self]
  rw [map_add, map_mul, hcδ, mul_zero, add_zero, map_zero, hP, derivative_map, eval_map,
    hom_eval₂] at hc
  set ρ : L →+* L := PowerSeries.constantCoeff.comp D₂
  have hρ : (PowerSeries.constantCoeff.comp (D₂.comp ι)) = ρ.comp ι := rfl
  rw [hρ, show PowerSeries.constantCoeff (D₂ g) = ρ g from rfl, ← hom_eval₂, ← aeval_def] at hc
  exact hsep.aeval_derivative_ne_zero (minpoly.aeval F g) (ρ.injective (hc.trans (map_zero ρ).symm))

/-- The constant coefficient as a `K`-algebra map `L⟦Z⟧ → L`. -/
def ccAlg : PowerSeries L →ₐ[K] L :=
  { (PowerSeries.constantCoeff : PowerSeries L →+* L) with
    commutes' := fun r => by
      simp [PowerSeries.algebraMap_apply] }

theorem ccAlg_apply (f : PowerSeries L) :
    (ccAlg (K := K) f) = PowerSeries.constantCoeff f := rfl

/-- **Existence of the Taylor map** for a transcendental `t`. -/
theorem exists_taylor_aux (t : L) (htr : Transcendental K t)
    [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L] (τ : PowerSeries L)
    (hτ : PowerSeries.constantCoeff τ = 0) :
    ∃ D : L →ₐ[K] PowerSeries L, (∀ g, PowerSeries.constantCoeff (D g) = g) ∧
      D t = PowerSeries.C t + τ := by
  classical
  set F := K⟮t⟯
  set u : PowerSeries L := PowerSeries.C t + τ with hu
  let ψp : K[X] →ₐ[K] PowerSeries L := aeval u
  have hcc : ∀ p : K[X], PowerSeries.constantCoeff (ψp p) = aeval t p := by
    intro p
    show PowerSeries.constantCoeff (aeval u p) = _
    rw [← ccAlg_apply (K := K), ← Polynomial.aeval_algHom_apply, ccAlg_apply, hu, map_add,
      PowerSeries.constantCoeff_C, hτ, add_zero]
  have hunit : ∀ y : nonZeroDivisors K[X], IsUnit (ψp.toRingHom y) := by
    intro y
    rw [PowerSeries.isUnit_iff_constantCoeff]
    show IsUnit (PowerSeries.constantCoeff (ψp y))
    rw [hcc]
    refine Ne.isUnit fun h => htr ⟨y, nonZeroDivisors.coe_ne_zero y, h⟩
  let ψ₁ : RatFunc K →+* PowerSeries L :=
    IsLocalization.lift (M := nonZeroDivisors K[X]) (g := ψp.toRingHom) hunit
  have hψ₁ : ∀ p : K[X], ψ₁ (algebraMap K[X] (RatFunc K) p) = ψp p := fun p =>
    IsLocalization.lift_eq (M := nonZeroDivisors K[X]) hunit p
  let e : RatFunc K ≃ₐ[K] F := RatFunc.algEquivOfTranscendental t htr
  let ψ : F →+* PowerSeries L := ψ₁.comp e.symm.toRingEquiv.toRingHom
  have hψK : ∀ k : K, ψ (algebraMap K F k) = algebraMap K (PowerSeries L) k := by
    intro k
    show ψ₁ (e.symm (algebraMap K F k)) = _
    rw [AlgEquiv.commutes, ← ψp.commutes, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), hψ₁]
  have hψt : ψ (IntermediateField.AdjoinSimple.gen K t) = u := by
    show ψ₁ (e.symm _) = _
    rw [RatFunc.algEquivOfTranscendental_symm_gen, ← RatFunc.algebraMap_X, hψ₁]
    simp only [ψp, aeval_X]
  have hψcc : ∀ x : F, PowerSeries.constantCoeff (ψ x) = algebraMap F L x := by
    have hext : (PowerSeries.constantCoeff.comp ψ₁ : RatFunc K →+* L) =
        (algebraMap F L).comp e.toRingEquiv.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hψ₁, hcc]
      show _ = algebraMap F L (e (algebraMap K[X] (RatFunc K) p))
      rw [RatFunc.algEquivOfTranscendental_algebraMap]
      rw [← Polynomial.aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
    intro x
    have := congrArg (fun f => f (e.symm x)) hext
    simpa [ψ] using this
  -- primitive element and Hensel
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element F L
  have hint : IsIntegral F β := Algebra.IsIntegral.isIntegral β
  set m := minpoly F β with hm
  have hsep : m.Separable := Algebra.IsSeparable.isSeparable F β
  set P := m.map ψ with hP
  have hmon : P.Monic := (minpoly.monic hint).map ψ
  set a₀ : PowerSeries L := PowerSeries.C β
  have hccP : ∀ (p : F[X]) (h : PowerSeries L), PowerSeries.constantCoeff ((p.map ψ).eval h) =
      aeval (PowerSeries.constantCoeff h) p := by
    intro p h
    rw [eval_map, hom_eval₂, aeval_def]
    congr 1
    exact RingHom.ext hψcc
  have h1 : P.eval a₀ ∈ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries L)) := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hP, hccP, PowerSeries.constantCoeff_C]
    exact minpoly.aeval F β
  have h2 : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) (P.derivative.eval a₀)) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, hP, derivative_map, hccP,
      PowerSeries.constantCoeff_C]
    exact Ne.isUnit (hsep.aeval_derivative_ne_zero (minpoly.aeval F β))
  obtain ⟨h, hroot, hh⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) P hmon a₀
    h1 h2
  have hhcc : PowerSeries.constantCoeff h = β := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at hh
    rw [hh, PowerSeries.constantCoeff_C]
  have hroot' : m.eval₂ ψ h = 0 := by rw [← eval_map]; exact hroot
  let Φ : AdjoinRoot m →+* PowerSeries L := AdjoinRoot.lift ψ h hroot'
  let E : AdjoinRoot m ≃ₐ[F] L :=
    ((IntermediateField.adjoinRootEquivAdjoin F hint).trans
      (IntermediateField.equivOfEq hβ)).trans IntermediateField.topEquiv
  have hEroot : E (AdjoinRoot.root m) = β := by
    simp only [E, AlgEquiv.trans_apply]
    rw [show (IntermediateField.adjoinRootEquivAdjoin F hint) (AdjoinRoot.root m) =
      IntermediateField.AdjoinSimple.gen F β from
      IntermediateField.adjoinRootEquivAdjoin_apply_root F hint]
    rfl
  have hEΦ : ∀ y : AdjoinRoot m, PowerSeries.constantCoeff (Φ y) = E y := by
    intro y
    induction y using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.lift_mk, ← eval_map, hccP, hhcc, ← AdjoinRoot.aeval_eq, ← hEroot]
      exact Polynomial.aeval_algHom_apply E.toAlgHom (AdjoinRoot.root m) p
  let D₀ : L →+* PowerSeries L := Φ.comp E.symm.toRingEquiv.toRingHom
  have hD₀F : ∀ x : F, D₀ (algebraMap F L x) = ψ x := by
    intro x
    show Φ (E.symm (algebraMap F L x)) = ψ x
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  refine ⟨{ D₀ with commutes' := fun k => ?_ }, fun g => ?_, ?_⟩
  · show D₀ (algebraMap K L k) = _
    rw [IsScalarTower.algebraMap_apply K F L, hD₀F, hψK]
  · show PowerSeries.constantCoeff (Φ (E.symm g)) = g
    rw [hEΦ, AlgEquiv.apply_symm_apply]
  · show D₀ t = u
    rw [← IntermediateField.AdjoinSimple.algebraMap_gen K t, hD₀F, hψt]

end

end WeakZilberPink.Invariant.Aux2
