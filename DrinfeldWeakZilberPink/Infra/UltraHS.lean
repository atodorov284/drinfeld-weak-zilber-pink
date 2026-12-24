module

public import DrinfeldWeakZilberPink.Infra.Ultraproduct
set_option warningAsError false

/-!
# Ultraproducts of Hasse-Schmidt fields

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section 5.4. Given
Hasse-Schmidt structures `D_i` of rank `σ` on fields `K_i` over `k₀`, the coefficientwise
ultraproduct `D*([f_i]) = ∑_α [D_i^{(α)} f_i] t^α` is a Hasse-Schmidt structure on
`K* = ∏ K_i / U` with values in `K*⟦t⟧` (not in an ultraproduct of power series rings, so no
countable completeness is needed).

* `Ultraproduct.hsStructure`: the structure `D*`; `coeff_hsStructure_mk` is its defining formula.
* `Ultraproduct.mk_mem_constField`: classes of `U`-almost-everywhere constants are constants.
* `Ultraproduct.isExpPair_mk` (manuscript `lem:ultra`(a), first half): exponential pairs with
  coefficients from `k₀` pass to the ultraproduct.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WeakZilberPink

open Filter MvPowerSeries

/-- Additive substitution commutes with ring homomorphisms applied coefficientwise. -/
theorem map_addSubst {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (Q : ℕ)
    (c : ℕ → R) (w : MvPowerSeries σ R) :
    MvPowerSeries.map φ (addSubst Q c w) = addSubst Q (fun j => φ (c j)) (MvPowerSeries.map φ w) := by
  refine MvPowerSeries.ext fun α => ?_
  rw [coeff_map, coeff_addSubst, coeff_addSubst, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← map_pow, coeff_map]

namespace Ultraproduct

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*} [∀ i, Field (K i)]
variable {k₀ σ : Type*} [CommRing k₀] [∀ i, Algebra k₀ (K i)]
variable (D : ∀ i, HSStructure k₀ (K i) σ)

/-- The coefficientwise product of the `D_i`, as a function `∏ K_i → (∏ K_i)⟦t⟧`. -/
def piHSFun (f : ∀ i, K i) : MvPowerSeries σ (∀ i, K i) := fun α i => coeff α (D i (f i))

theorem coeff_piHSFun (f : ∀ i, K i) (α : σ →₀ ℕ) :
    coeff α (piHSFun D f) = fun i => coeff α (D i (f i)) := rfl

/-- The product of the `D_i`, as a ring homomorphism `∏ K_i → (∏ K_i)⟦t⟧`. -/
def piHS : (∀ i, K i) →+* MvPowerSeries σ (∀ i, K i) where
  toFun := piHSFun D
  map_one' := by
    classical
    refine MvPowerSeries.ext fun α => ?_
    rw [coeff_piHSFun, coeff_one]
    funext i
    rw [Pi.one_apply, map_one, coeff_one]
    split_ifs <;> rfl
  map_mul' f g := by
    classical
    refine MvPowerSeries.ext fun α => ?_
    rw [coeff_piHSFun, coeff_mul]
    funext i
    rw [Finset.sum_apply, Pi.mul_apply, map_mul, coeff_mul]
    simp only [Pi.mul_apply, coeff_piHSFun]
  map_zero' := by
    refine MvPowerSeries.ext fun α => ?_
    rw [coeff_piHSFun, map_zero]
    funext i
    rw [Pi.zero_apply, map_zero, map_zero]
  map_add' f g := by
    refine MvPowerSeries.ext fun α => ?_
    rw [coeff_piHSFun, map_add, coeff_piHSFun, coeff_piHSFun]
    funext i
    rw [Pi.add_apply, map_add, map_add, Pi.add_apply]

theorem coeff_piHS_apply (f : ∀ i, K i) (α : σ →₀ ℕ) (i : ι) :
    coeff α (piHS D f) i = coeff α (D i (f i)) := rfl

/-- Evaluating `piHS` at the coordinate `i` gives `D_i`. -/
theorem map_eval_piHS (i : ι) (f : ∀ i, K i) :
    MvPowerSeries.map (Pi.evalRingHom K i) (piHS D f) = D i (f i) := by
  refine MvPowerSeries.ext fun α => ?_
  rw [coeff_map, Pi.evalRingHom_apply]; rfl

theorem coeff_map_eval {F : MvPowerSeries σ (∀ i, K i)} (α : σ →₀ ℕ) (i : ι) :
    coeff α F i = coeff α (MvPowerSeries.map (Pi.evalRingHom K i) F) := by
  rw [coeff_map, Pi.evalRingHom_apply]

variable (U) in
/-- The ultraproduct structure `D*`, as a ring homomorphism. -/
def hsRingHom : Ultraproduct U K →+* MvPowerSeries σ (Ultraproduct U K) :=
  Ideal.Quotient.lift (eventuallyZeroIdeal U K)
    ((MvPowerSeries.map (mk U K)).comp (piHS D)) (by
      intro f hf
      refine MvPowerSeries.ext fun α => ?_
      rw [RingHom.comp_apply, coeff_map, map_zero, mk_eq_zero_iff]
      filter_upwards [hf] with i hi
      rw [coeff_piHS_apply, hi, map_zero, map_zero])

theorem hsRingHom_mk (f : ∀ i, K i) :
    hsRingHom U D (mk U K f) = MvPowerSeries.map (mk U K) (piHS D f) := rfl

theorem coeff_hsRingHom_mk (f : ∀ i, K i) (α : σ →₀ ℕ) :
    coeff α (hsRingHom U D (mk U K f)) = mk U K (fun i => coeff α (D i (f i))) := by
  rw [hsRingHom_mk, coeff_map]; rfl

theorem coeff_C_mk (f : ∀ i, K i) (α : σ →₀ ℕ) :
    coeff α (C (mk U K f) : MvPowerSeries σ (Ultraproduct U K)) =
      mk U K (fun i => coeff α (C (f i) : MvPowerSeries σ (K i))) := by
  classical
  by_cases h : α = 0
  · simp [coeff_C, h]
  · simp only [coeff_C, h, ite_false]
    exact (map_zero (mk U K)).symm

/-- If `f_i` is a constant of `D_i` for `U`-almost all `i`, then `D*[f] = [f]`. -/
theorem C_mk_eq (f : ∀ i, K i) (hf : ∀ᶠ i in (U : Filter ι), f i ∈ (D i).constField) :
    hsRingHom U D (mk U K f) = C (mk U K f) := by
  refine MvPowerSeries.ext fun α => ?_
  rw [coeff_hsRingHom_mk, coeff_C_mk, mk_eq_mk_iff]
  filter_upwards [hf] with i hi
  rw [(HSStructure.mem_constField _).1 hi]

variable (U) in
/-- **The ultraproduct of Hasse-Schmidt fields** (manuscript Section 5.4): `D*` is a
Hasse-Schmidt structure of rank `σ` on `K*` over `k₀`. -/
def hsStructure : HSStructure k₀ (Ultraproduct U K) σ where
  toRingHom := hsRingHom U D
  constantCoeff_apply' x := by
    obtain ⟨f, rfl⟩ := mk_surjective x
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_hsRingHom_mk]
    congr 1; funext i; exact (D i).coeff_zero_apply (f i)
  map_algebraMap' c := by
    rw [algebraMap_eq]
    exact C_mk_eq D (fun i => algebraMap k₀ (K i) c)
      (Eventually.of_forall fun i => (D i).algebraMap_mem_constField c)

/-- Defining formula of `D*`: `D*^{(α)}([f_i]) = [D_i^{(α)} f_i]`. -/
theorem coeff_hsStructure_mk (f : ∀ i, K i) (α : σ →₀ ℕ) :
    coeff α (hsStructure U D (mk U K f)) = mk U K (fun i => coeff α (D i (f i))) :=
  coeff_hsRingHom_mk D f α

/-- Classes of `U`-almost-everywhere constants are constants of `D*`. -/
theorem mk_mem_constField {f : ∀ i, K i} (hf : ∀ᶠ i in (U : Filter ι), f i ∈ (D i).constField) :
    mk U K f ∈ (hsStructure U D).constField :=
  C_mk_eq D f hf

/-- **Manuscript `lem:ultra`(a), exponential-pair half.** If `(x_i, z_i)` is an exponential pair
for the additive series with coefficients `c_j ∈ k₀` (base `Q`) in `(K_i, D_i)` for `U`-almost all
`i`, then `([x_i], [z_i])` is an exponential pair in `(K*, D*)`. Each coefficient of (HSE) is an
identity with finitely many terms, so this is Łoś for those identities. -/
theorem isExpPair_mk (Q : ℕ) (c : ℕ → k₀) (x z : ∀ i, K i)
    (h : ∀ᶠ i in (U : Filter ι),
      (D i).IsExpPair Q (fun j => algebraMap k₀ (K i) (c j)) (x i) (z i)) :
    (hsStructure U D).IsExpPair Q (fun j => algebraMap k₀ (Ultraproduct U K) (c j))
      (mk U K x) (mk U K z) := by
  show hsRingHom U D (mk U K z) = C (mk U K z) +
    addSubst Q (fun j => algebraMap k₀ (Ultraproduct U K) (c j))
      (hsRingHom U D (mk U K x) - C (mk U K x))
  have hc : (fun j => algebraMap k₀ (Ultraproduct U K) (c j)) =
      fun j => mk U K (algebraMap k₀ (∀ i, K i) (c j)) := rfl
  rw [hc, hsRingHom_mk, hsRingHom_mk, ← MvPowerSeries.map_C, ← MvPowerSeries.map_C, ← map_sub,
    ← map_addSubst, ← map_add]
  refine MvPowerSeries.ext fun α => ?_
  rw [coeff_map, coeff_map, mk_eq_mk_iff]
  filter_upwards [h] with i hi
  rw [coeff_map_eval α i, coeff_map_eval α i, map_eval_piHS, map_add, MvPowerSeries.map_C,
    map_addSubst, map_sub, map_eval_piHS, MvPowerSeries.map_C]
  exact congrArg (coeff α) hi

end Ultraproduct

end WeakZilberPink

end
