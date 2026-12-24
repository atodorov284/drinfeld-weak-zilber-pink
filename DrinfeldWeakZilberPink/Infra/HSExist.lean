module

public import DrinfeldWeakZilberPink.Infra.HasseSchmidt
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Perfect
set_option warningAsError false

/-!
# Existence of Hasse-Schmidt structures on fields with a finite `p`-basis

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section 5.3, proof of
`lem:HSformal` (route R3 of `goals/weak-zilber-pink/INFRA.md`, without Nagata and without a
separable Noether normalization).

Let `K` be a field of characteristic `p` with a finite `p`-basis `t = (t_1, …, t_d)`, i.e. the
monomials `t^β` with `0 ≤ β_i < p` form a basis of `K` over `K^p`. Then:

* `pBasisLift` (`K ≅ K^p[Y]/(Y_i^p - t_i^p)`): a ring map `ψ : K^p → A` and elements `u_i ∈ A`
  with `u_i^p = ψ(t_i^p)` extend uniquely (`pBasis_ringHom_ext`) to a ring map `K → A` with
  `t_i ↦ u_i`.
* `hsOfPBasis`: a Hasse-Schmidt structure `D` of rank `d` on `K` over every subring `C` whose image
  consists of `p`-th powers of elements of `C` (for instance a perfect subfield), with
  `D(t_i) = t_i + T_i`. It is the limit of the maps `D_n : K → K⟦T⟧/(T)^{p^n}` defined
  recursively by `D_{n+1}(b^p) = D_n(b)^p` on `K^p` and `D_{n+1}(t_i) = t_i + T_i`.
* `delta_hsOfPBasis`: `δ_k(t_j) = [j = k]`.
* `HSStructure.forall_delta_eq_zero_iff`: for every Hasse-Schmidt structure with
  `δ_k(t_j) = [j = k]`, `⋂_k ker δ_k = K^p` (manuscript `lem:HSformal`(ii)).
* `HSStructure.jacRank_eq_of_derivation`: if every derivation killing `x` is zero (`K = K^p(x)`),
  the Jacobian rank of `x` is `d` (manuscript `lem:HSformal`(i)).
* `HSStructure.exists_eq_pow_of_mem_constField`: constants are `p^e`-th powers for every `e`
  (first half of `K^D = C` in manuscript `lem:HSformal`(iii)).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WeakZilberPink

open MvPowerSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- A `p`-basis of `K`: the monomials `∏ t_i^{β_i}`, `β_i < p`, form a basis of `K` over `K^p`.
The body is that of the lab's `CarlitzAxSchanuel.Field.IsPBasis`. -/
def IsPBasis {d : ℕ} (t : Fin d → K) : Prop :=
  LinearIndependent (frobenius K p).fieldRange (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ)) ∧
    Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) = ⊤

namespace IsPBasis

variable {p} {d : ℕ} {t : Fin d → K} (ht : IsPBasis p t)

/-- The monomial basis of `K` over `K^p`. -/
def basis : Module.Basis (Fin d → Fin p) (frobenius K p).fieldRange K :=
  Module.Basis.mk ht.1 (le_of_eq ht.2.symm)

theorem basis_apply (e : Fin d → Fin p) : ht.basis e = ∏ i, t i ^ (e i : ℕ) := by
  simp [basis]

/-- `t_i^p` as an element of `K^p`. -/
def tp (i : Fin d) : (frobenius K p).fieldRange := ⟨t i ^ p, t i, rfl⟩

omit ht in
theorem coe_tp (i : Fin d) : ((tp (p := p) (t := t) i : (frobenius K p).fieldRange) : K) =
    t i ^ p := rfl

/-- Every monomial is a `K^p`-multiple of a reduced monomial. -/
theorem prod_pow_eq_smul (δ : Fin d → ℕ) :
    ∏ i, t i ^ δ i = (∏ i, tp (p := p) (t := t) i ^ (δ i / p)) •
      ht.basis (fun i => ⟨δ i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩) := by
  rw [basis_apply]
  change _ = ((∏ i, tp (p := p) (t := t) i ^ (δ i / p) : (frobenius K p).fieldRange) : K) * _
  have h1 : ((∏ i, tp (p := p) (t := t) i ^ (δ i / p) : (frobenius K p).fieldRange) : K) =
      ∏ i, (t i ^ p) ^ (δ i / p) := by
    change (frobenius K p).fieldRange.subtype _ = _
    rw [map_prod]
    simp only [map_pow]
    rfl
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

section Lift

variable {A : Type*} [CommRing A] [Algebra (frobenius K p).fieldRange A] (u : Fin d → A)
  (hu : ∀ i, u i ^ p = algebraMap (frobenius K p).fieldRange A (tp (t := t) i))

/-- The `K^p`-linear map `K → A` with `t^β ↦ u^β`. -/
def liftLinear : K →ₗ[(frobenius K p).fieldRange] A :=
  ht.basis.constr (frobenius K p).fieldRange (fun e => ∏ i, u i ^ (e i : ℕ))

include hu in
theorem liftLinear_prod_pow (δ : Fin d → ℕ) :
    ht.liftLinear u (∏ i, t i ^ δ i) = ∏ i, u i ^ δ i := by
  rw [ht.prod_pow_eq_smul δ, LinearMap.map_smul]
  simp only [liftLinear, Module.Basis.constr_basis]
  rw [Algebra.smul_def, map_prod]
  simp only [map_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hu, ← pow_mul, ← pow_add, Nat.div_add_mod]

include hu in
theorem liftLinear_basis_mul (e e' : Fin d → Fin p) :
    ht.liftLinear u (ht.basis e * ht.basis e') =
      ht.liftLinear u (ht.basis e) * ht.liftLinear u (ht.basis e') := by
  rw [basis_apply, basis_apply, ← Finset.prod_mul_distrib]
  simp only [← pow_add]
  rw [ht.liftLinear_prod_pow u hu (fun i => (e i : ℕ) + (e' i : ℕ)),
    ht.liftLinear_prod_pow u hu (fun i => (e i : ℕ)),
    ht.liftLinear_prod_pow u hu (fun i => (e' i : ℕ)), ← Finset.prod_mul_distrib]
  simp only [pow_add]

include hu in
theorem liftLinear_mul (x y : K) :
    ht.liftLinear u (x * y) = ht.liftLinear u x * ht.liftLinear u y := by
  have h1 : ∀ e : Fin d → Fin p, ∀ y : K,
      ht.liftLinear u (ht.basis e * y) = ht.liftLinear u (ht.basis e) * ht.liftLinear u y := by
    intro e
    have := ht.basis.ext (f₁ := (ht.liftLinear u).comp (LinearMap.mulLeft _ (ht.basis e)))
      (f₂ := (LinearMap.mulLeft _ (ht.liftLinear u (ht.basis e))).comp (ht.liftLinear u))
      (fun e' => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
        exact ht.liftLinear_basis_mul u hu e e')
    intro y
    simpa using LinearMap.congr_fun this y
  have := ht.basis.ext (f₁ := (ht.liftLinear u).comp (LinearMap.mulRight _ y))
    (f₂ := (LinearMap.mulRight _ (ht.liftLinear u y)).comp (ht.liftLinear u))
    (fun e => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
      exact h1 e y)
  simpa using LinearMap.congr_fun this x

/-- **`K ≅ K^p[Y]/(Y_i^p - t_i^p)`**: the ring map `K → A` extending `K^p → A` with
`t_i ↦ u_i`. -/
def lift : K →+* A where
  toFun := ht.liftLinear u
  map_one' := by
    have := ht.liftLinear_prod_pow u hu (fun _ => 0)
    simpa using this
  map_mul' := ht.liftLinear_mul u hu
  map_zero' := (ht.liftLinear u).map_zero
  map_add' := (ht.liftLinear u).map_add

theorem lift_coe (c : (frobenius K p).fieldRange) :
    ht.lift u hu (c : K) = algebraMap (frobenius K p).fieldRange A c := by
  have h1 : (c : K) = c • (1 : K) := by rw [Subfield.smul_def, smul_eq_mul, mul_one]
  show ht.liftLinear u (c : K) = _
  rw [h1, LinearMap.map_smul]
  have h2 : ht.liftLinear u 1 = 1 := (ht.lift u hu).map_one
  rw [h2, Algebra.smul_def, mul_one]

theorem lift_t (i : Fin d) : ht.lift u hu (t i) = u i := by
  have := ht.liftLinear_prod_pow u hu (Pi.single i 1)
  rw [Fintype.prod_eq_single i (fun j hj => by rw [Pi.single_eq_of_ne hj, pow_zero]),
    Fintype.prod_eq_single i (fun j hj => by rw [Pi.single_eq_of_ne hj, pow_zero]),
    Pi.single_eq_same, pow_one, pow_one] at this
  exact this

end Lift

include ht in
/-- Ring maps out of `K` are determined by their values on `K^p` and on `t`. -/
theorem ringHom_ext {A : Type*} [CommRing A] {Ψ₁ Ψ₂ : K →+* A}
    (hF : ∀ c : (frobenius K p).fieldRange, Ψ₁ c = Ψ₂ c) (htt : ∀ i, Ψ₁ (t i) = Ψ₂ (t i)) :
    Ψ₁ = Ψ₂ := by
  ext x
  have hx : x ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) := by
    rw [ht.2]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨e, rfl⟩ := hy
      simp only [map_prod, map_pow, htt]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [Subfield.smul_def, smul_eq_mul, map_mul, map_mul, hy, hF]

end IsPBasis

/-! ### The Hasse-Schmidt structure attached to a `p`-basis -/

section Construction

variable {p} {d : ℕ} {t : Fin d → K} (ht : IsPBasis p t)

/-- The ideal `(T_1, …, T_d)` of `K⟦T⟧`. -/
abbrev idealT (K : Type*) [Field K] (d : ℕ) : Ideal (MvPowerSeries (Fin d) K) :=
  Ideal.span (Set.range X)

instance charP_mvPowerSeries' : CharP (MvPowerSeries (Fin d) K) p :=
  charP_of_injective_algebraMap (algebraMap K (MvPowerSeries (Fin d) K)).injective p

theorem frob_mem_pow {a : MvPowerSeries (Fin d) K} {n : ℕ} (ha : a ∈ idealT K d ^ (p ^ n)) :
    frobenius (MvPowerSeries (Fin d) K) p a ∈ idealT K d ^ (p ^ (n + 1)) := by
  rw [frobenius_def, pow_succ, pow_mul]
  exact Ideal.pow_mem_pow ha p

variable (p) in
/-- Frobenius `K⟦T⟧/(T)^{p^n} → K⟦T⟧/(T)^{p^{n+1}}`. -/
def frobQ (d n : ℕ) :
    MvPowerSeries (Fin d) K ⧸ idealT K d ^ (p ^ n) →+*
      MvPowerSeries (Fin d) K ⧸ idealT K d ^ (p ^ (n + 1)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (frobenius (MvPowerSeries (Fin d) K) p))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (frob_mem_pow ha))

theorem frobQ_mk (n : ℕ) (a : MvPowerSeries (Fin d) K) :
    frobQ p d n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a ^ p) := rfl

variable (p) in
/-- The inverse of Frobenius `K^p → K`. -/
def frobInv : (frobenius K p).fieldRange →+* K :=
  ((frobenius K p).rangeRestrictFieldEquiv.symm : (frobenius K p).fieldRange ≃+* K).toRingHom

theorem frobInv_pow (c : (frobenius K p).fieldRange) : frobInv p c ^ p = c := by
  obtain ⟨b, hb⟩ := c.2
  have : frobInv p c = b := by
    rw [frobInv, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [RingHom.rangeRestrictFieldEquiv_apply_coe, hb])
  rw [this, ← frobenius_def, hb]

theorem frobInv_tp (i : Fin d) : frobInv p (IsPBasis.tp (p := p) (t := t) i) = t i := by
  rw [frobInv, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
  exact Subtype.ext (by rw [RingHom.rangeRestrictFieldEquiv_apply_coe]; rfl)

variable (p t) in
/-- A ring map `K → K⟦T⟧/(T)^{p^n}` with `t_i ↦ t_i + T_i`. -/
abbrev Level (n : ℕ) := {D : K →+* MvPowerSeries (Fin d) K ⧸ idealT K d ^ (p ^ n) //
    ∀ i, D (t i) = Ideal.Quotient.mk _ (C (t i) + X i)}

/-- `D_0 = ` the constant embedding. -/
def level0 : Level p t 0 :=
  ⟨(Ideal.Quotient.mk _).comp C, fun i => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq, sub_add_cancel_left, pow_zero, pow_one]
    exact neg_mem (Ideal.subset_span ⟨i, rfl⟩)⟩

theorem levelStep_hu (n : ℕ) (D : Level p t n) (i : Fin d) :
    (Ideal.Quotient.mk (idealT K d ^ (p ^ (n + 1))) (C (t i) + X i)) ^ p =
      ((frobQ p d n).comp (D.1.comp (frobInv p))) (IsPBasis.tp (t := t) i) := by
  rw [RingHom.comp_apply, RingHom.comp_apply, frobInv_tp, D.2 i, frobQ_mk, map_pow]

/-- `D_{n+1}`: `b^p ↦ D_n(b)^p` on `K^p` and `t_i ↦ t_i + T_i`. -/
def levelStep (n : ℕ) (D : Level p t n) : Level p t (n + 1) :=
  letI := ((frobQ p d n).comp (D.1.comp (frobInv p))).toAlgebra
  ⟨ht.lift (fun i => Ideal.Quotient.mk _ (C (t i) + X i)) (levelStep_hu n D),
    fun i => ht.lift_t _ (levelStep_hu n D) i⟩

theorem levelStep_coe (n : ℕ) (D : Level p t n) (c : (frobenius K p).fieldRange) :
    (levelStep ht n D).1 (c : K) = frobQ p d n (D.1 (frobInv p c)) := by
  letI := ((frobQ p d n).comp (D.1.comp (frobInv p))).toAlgebra
  exact ht.lift_coe _ (levelStep_hu n D) c

/-- The truncated structures `D_n : K → K⟦T⟧/(T)^{p^n}` with `D_n(t_i) = t_i + T_i`. -/
def levels : (n : ℕ) → Level p t n
  | 0 => level0
  | n + 1 => levelStep ht n (levels n)

theorem levels_zero : levels ht 0 = level0 := rfl

theorem levels_succ (n : ℕ) : levels ht (n + 1) = levelStep ht n (levels ht n) := rfl

theorem levels_succ_coe (n : ℕ) (c : (frobenius K p).fieldRange) :
    (levels ht (n + 1)).1 (c : K) = frobQ p d n ((levels ht n).1 (frobInv p c)) := by
  rw [levels_succ]; exact levelStep_coe ht n _ c

theorem factorPow_frobQ (n : ℕ) (y : MvPowerSeries (Fin d) K ⧸ idealT K d ^ (p ^ n)) :
    Ideal.Quotient.factorPow (idealT K d)
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos n.le_succ) (frobQ p d n y) = y ^ p := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [frobQ_mk, Ideal.Quotient.factor_mk, map_pow]

theorem levels_compat (n : ℕ) :
    (Ideal.Quotient.factorPow (idealT K d)
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos n.le_succ)).comp (levels ht (n + 1)).1 =
      (levels ht n).1 := by
  refine ht.ringHom_ext (fun c => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, levels_succ_coe, factorPow_frobQ, ← map_pow, frobInv_pow]
  · rw [RingHom.comp_apply, (levels ht (n + 1)).2 i, (levels ht n).2 i,
      Ideal.Quotient.factor_mk]

theorem strictMono_pow : StrictMono (fun n : ℕ => p ^ n) :=
  pow_right_strictMono₀ (Fact.out : p.Prime).one_lt

/-- The Hasse-Schmidt ring map `K → K⟦T⟧` attached to the `p`-basis `t`. -/
def hsMap : K →+* MvPowerSeries (Fin d) K :=
  IsAdicComplete.StrictMono.liftRingHom (idealT K d) (strictMono_pow (p := p))
    (fun n => (levels ht n).1) (fun {m} => levels_compat ht m)

theorem mk_hsMap (n : ℕ) (x : K) :
    Ideal.Quotient.mk (idealT K d ^ (p ^ n)) (hsMap ht x) = (levels ht n).1 x :=
  IsAdicComplete.StrictMono.mk_liftRingHom (idealT K d) (strictMono_pow (p := p)) _ _ x

theorem eq_of_forall_mk_eq {a b : MvPowerSeries (Fin d) K}
    (h : ∀ n, Ideal.Quotient.mk (idealT K d ^ (p ^ n)) a = Ideal.Quotient.mk _ b) : a = b := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := idealT K d) (a - b) fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have h1 := Ideal.Quotient.eq.1 (h n)
  exact Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le h1

theorem idealT_le_ker : idealT K d ≤ RingHom.ker (constantCoeff (σ := Fin d) (R := K)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp

theorem constantCoeff_hsMap (x : K) : constantCoeff (hsMap ht x) = x := by
  have h : Ideal.Quotient.mk (idealT K d ^ (p ^ 0)) (hsMap ht x) = Ideal.Quotient.mk _ (C x) := by
    rw [mk_hsMap, levels_zero]; rfl
  have h1 := Ideal.Quotient.eq.1 h
  rw [pow_zero, pow_one] at h1
  have h2 := idealT_le_ker h1
  rw [RingHom.mem_ker, map_sub, constantCoeff_C, sub_eq_zero] at h2
  exact h2

theorem hsMap_t (i : Fin d) : hsMap ht (t i) = C (t i) + X i :=
  eq_of_forall_mk_eq fun n => by rw [mk_hsMap, (levels ht n).2 i]

theorem levels_algebraMap {C₀ : Type*} [CommRing C₀] [Algebra C₀ K]
    (hC : ∀ c : C₀, ∃ c' : C₀, algebraMap C₀ K c = algebraMap C₀ K c' ^ p) :
    ∀ (n : ℕ) (c : C₀), (levels ht n).1 (algebraMap C₀ K c) =
      Ideal.Quotient.mk _ (C (algebraMap C₀ K c)) := by
  intro n
  induction n with
  | zero => intro c; rw [levels_zero]; rfl
  | succ n ih =>
    intro c
    obtain ⟨c', hc'⟩ := hC c
    have hmem : algebraMap C₀ K c ∈ (frobenius K p).fieldRange :=
      ⟨algebraMap C₀ K c', by rw [frobenius_def, hc']⟩
    have h1 : frobInv p ⟨_, hmem⟩ = algebraMap C₀ K c' := by
      rw [frobInv, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
      refine Subtype.ext ?_
      show algebraMap C₀ K c = _
      rw [RingHom.rangeRestrictFieldEquiv_apply_coe, frobenius_def]; exact hc'
    have h2 := levels_succ_coe ht n ⟨_, hmem⟩
    simp only at h2
    rw [h2, h1, ih, frobQ_mk, ← map_pow, ← hc']

variable (p) in
/-- **Hasse-Schmidt structure attached to a `p`-basis** (proof of manuscript `lem:HSformal`). For
a subring `C₀` whose image in `K` consists of `p`-th powers of images (e.g. a perfect subfield),
`D : K → K⟦T_1,…,T_d⟧` with `D(t_i) = t_i + T_i`. -/
def hsOfPBasis (C₀ : Type*) [CommRing C₀] [Algebra C₀ K]
    (hC : ∀ c : C₀, ∃ c' : C₀, algebraMap C₀ K c = algebraMap C₀ K c' ^ p) :
    HSStructure C₀ K (Fin d) where
  toRingHom := hsMap ht
  constantCoeff_apply' := constantCoeff_hsMap ht
  map_algebraMap' c := eq_of_forall_mk_eq fun n => by
    rw [mk_hsMap, levels_algebraMap ht hC]

theorem hsOfPBasis_t (C₀ : Type*) [CommRing C₀] [Algebra C₀ K]
    (hC : ∀ c : C₀, ∃ c' : C₀, algebraMap C₀ K c = algebraMap C₀ K c' ^ p) (i : Fin d) :
    hsOfPBasis p ht C₀ hC (t i) = C (t i) + X i :=
  hsMap_t ht i

/-- `δ_k(t_j) = [j = k]` for the structure attached to a `p`-basis. -/
theorem delta_hsOfPBasis (C₀ : Type*) [CommRing C₀] [Algebra C₀ K]
    (hC : ∀ c : C₀, ∃ c' : C₀, algebraMap C₀ K c = algebraMap C₀ K c' ^ p) (k j : Fin d) :
    (hsOfPBasis p ht C₀ hC).delta k (t j) = if j = k then 1 else 0 := by
  rw [HSStructure.delta_apply, hsOfPBasis_t, map_add, coeff_C, coeff_X]
  have h1 : Finsupp.single k 1 ≠ (0 : Fin d →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
  rw [if_neg h1, zero_add]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg, if_neg hjk]
    intro h
    exact hjk ((Finsupp.single_left_injective one_ne_zero) h).symm

end Construction

/-! ### Consequences for an arbitrary structure dual to a `p`-basis -/

namespace HSStructure

variable {p} {k₀ : Type*} [CommRing k₀] [Algebra k₀ K] {d : ℕ} {t : Fin d → K}

/-- Logarithmic derivative of a monomial along a derivation dual to `t`. -/
theorem mul_derivation_prod_pow (δ : Derivation k₀ K K) (k : Fin d)
    (hδ : ∀ j, δ (t j) = if j = k then 1 else 0) (n : Fin d → ℕ) (s : Finset (Fin d)) :
    t k * δ (∏ i ∈ s, t i ^ n i) = (if k ∈ s then (n k : K) else 0) * ∏ i ∈ s, t i ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
      Derivation.leibniz_pow, hδ a]
    have e1 : t k * (t a ^ n a * δ (∏ i ∈ s, t i ^ n i)) =
        t a ^ n a * (t k * δ (∏ i ∈ s, t i ^ n i)) := by ring
    rw [e1, ih]
    by_cases hak : a = k
    · subst hak
      rw [if_neg ha, if_pos (Finset.mem_insert_self _ _), if_pos rfl]
      rcases Nat.eq_zero_or_pos (n a) with h0 | hpos
      · simp [h0]
      · obtain ⟨m, hm⟩ : ∃ m, n a = m + 1 := ⟨n a - 1, by omega⟩
        rw [hm, nsmul_eq_mul, smul_eq_mul, mul_one, Nat.add_sub_cancel]
        push_cast
        ring
    · have hk : (k ∈ insert a s) ↔ k ∈ s := by
        rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left (Ne.symm hak), Or.inr⟩
      rw [if_neg hak]
      simp only [smul_zero, mul_zero, add_zero]
      by_cases hks : k ∈ s
      · rw [if_pos hks, if_pos (hk.2 hks)]; ring
      · rw [if_neg hks, if_neg (fun h => hks (hk.1 h))]; ring

theorem derivation_pow_char (δ : Derivation k₀ K K) (g : K) : δ (g ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]

/-- **Manuscript `lem:HSformal`(ii).** If `δ_k(t_j) = [j = k]` for a `p`-basis `t`, then
`⋂_k ker δ_k = K^p`. -/
theorem forall_delta_eq_zero_iff (ht : IsPBasis p t) (D : HSStructure k₀ K (Fin d))
    (hD : ∀ k j, D.delta k (t j) = if j = k then 1 else 0) (f : K) :
    (∀ k, D.delta k f = 0) ↔ ∃ g : K, f = g ^ p := by
  classical
  constructor
  swap
  · rintro ⟨g, rfl⟩ k
    exact derivation_pow_char (p := p) _ g
  intro hf
  set F := (frobenius K p).fieldRange
  let b := ht.basis
  -- `Θ_k = t_k δ_k` is `K^p`-linear and diagonal in the monomial basis
  let Θ : Fin d → K →ₗ[F] K := fun k =>
    { toFun := fun x => t k * D.delta k x
      map_add' := fun x y => by rw [map_add, mul_add]
      map_smul' := fun c x => by
        obtain ⟨g, hg⟩ := c.2
        rw [RingHom.id_apply, Subfield.smul_def, smul_eq_mul, Subfield.smul_def, smul_eq_mul,
          Derivation.leibniz, ← hg, frobenius_def, derivation_pow_char (p := p),
          smul_zero, add_zero, smul_eq_mul]
        ring }
  have hΘ : ∀ k (e : Fin d → Fin p), Θ k (b e) = ((e k : ℕ) : F) • b e := by
    intro k e
    show t k * D.delta k (b e) = _
    rw [IsPBasis.basis_apply, Subfield.smul_def, smul_eq_mul]
    rw [mul_derivation_prod_pow (D.delta k) k (fun j => hD k j) (fun i => (e i : ℕ))
      Finset.univ, if_pos (Finset.mem_univ _)]
    rfl
  have hrepr : ∀ k (e : Fin d → Fin p) (y : K),
      b.repr (Θ k y) e = ((e k : ℕ) : F) * b.repr y e := by
    intro k e
    have := b.ext (f₁ := (b.coord e).comp (Θ k)) (f₂ := ((e k : ℕ) : F) • b.coord e)
      (fun e' => by
        simp only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.smul_apply,
          hΘ k e', LinearEquiv.map_smul, Module.Basis.repr_self, smul_eq_mul,
          Finsupp.smul_apply, Finsupp.single_apply]
        by_cases h : e' = e
        · subst h; simp
        · simp [h])
    intro y
    simpa using LinearMap.congr_fun this y
  have hzero : ∀ e : Fin d → Fin p, e ≠ 0 → b.repr f e = 0 := by
    intro e he
    obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
      by_contra h
      push_neg at h
      exact he (funext h)
    have h1 := hrepr k e f
    have h2 : Θ k f = 0 := by show t k * D.delta k f = 0; rw [hf k, mul_zero]
    rw [h2, map_zero, Finsupp.zero_apply] at h1
    have hne : ((e k : ℕ) : F) ≠ 0 := by
      intro h0
      have h3 : ((e k : ℕ) : K) = 0 := by
        have := congrArg (fun z : F => (z : K)) h0
        simpa using this
      rw [CharP.cast_eq_zero_iff K p] at h3
      have hlt : (e k : ℕ) < p := (e k).2
      have hpos : 0 < (e k : ℕ) := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
      exact absurd (Nat.le_of_dvd hpos h3) (not_le.2 hlt)
    exact (mul_eq_zero.1 h1.symm).resolve_left hne
  have hf0 : f = ((b.repr f 0 : F) : K) := by
    conv_lhs => rw [← b.sum_repr f]
    rw [Finset.sum_eq_single (0 : Fin d → Fin p) (fun e _ he => by rw [hzero e he, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [IsPBasis.basis_apply, Subfield.smul_def, smul_eq_mul]
    simp
  obtain ⟨g, hg⟩ := (b.repr f 0).2
  exact ⟨g, by rw [hf0, ← hg, frobenius_def]⟩

/-- **Manuscript `lem:HSformal`(i).** If `δ_k(t_j) = [j = k]` for some `t` and every
`k₀`-derivation of `K` killing `x` is zero, the Jacobian rank of `x` is `d`. -/
theorem jacRank_eq_of_derivation (D : HSStructure k₀ K (Fin d))
    (hD : ∀ k j, D.delta k (t j) = if j = k then 1 else 0) {n : ℕ} (x : Fin n → K)
    (hx : ∀ δ : Derivation k₀ K K, (∀ i, δ (x i) = 0) → ∀ f, δ f = 0) :
    D.jacRank x = d := by
  classical
  set M := Matrix.of fun (i : Fin n) (k : Fin d) => D.delta k (x i) with hM
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    let δ : Derivation k₀ K K := ∑ k, v k • D.delta k
    have hδ : ∀ y, δ y = ∑ k, v k * D.delta k y := by
      intro y
      show (∑ k, v k • D.delta k) y = _
      rw [← Derivation.coeFnAddMonoidHom_apply (∑ k, _), map_sum, Finset.sum_apply]
      rfl
    have hx' : ∀ i, δ (x i) = 0 := by
      intro i
      rw [hδ]
      have := congrFun hv i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hM, Matrix.of_apply,
        Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    funext j
    have := hx δ hx' (t j)
    rw [hδ] at this
    simpa [hD] using this
  show M.rank = d
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- **Manuscript `lem:HSformal`(iii), first half.** If `⋂_k ker δ_k ⊆ K^p`, every constant is a
`p^e`-th power for every `e`. -/
theorem exists_eq_pow_of_mem_constField (D : HSStructure k₀ K (Fin d))
    (hD : ∀ f : K, (∀ k, D.delta k f = 0) → ∃ g : K, f = g ^ p) :
    ∀ (e : ℕ) (f : K), f ∈ D.constField → ∃ g : K, f = g ^ (p ^ e) := by
  classical
  intro e
  induction e with
  | zero => intro f _; exact ⟨f, by simp⟩
  | succ e ih =>
    intro f hf
    have hδ : ∀ k, D.delta k f = 0 := by
      intro k
      rw [delta_apply, (D.mem_constField).1 hf, coeff_C,
        if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
    obtain ⟨g, rfl⟩ := hD f hδ
    have hg : g ∈ D.constField := by
      rw [mem_constField]
      have h1 : frobenius (MvPowerSeries (Fin d) K) p (D g) =
          frobenius (MvPowerSeries (Fin d) K) p (C g) := by
        rw [frobenius_def, frobenius_def, ← map_pow, ← map_pow]
        exact (D.mem_constField).1 hf
      exact frobenius_inj (MvPowerSeries (Fin d) K) p h1
    obtain ⟨g', rfl⟩ := ih g hg
    exact ⟨g', by rw [← pow_mul, ← pow_succ]⟩

end HSStructure

end WeakZilberPink

end
