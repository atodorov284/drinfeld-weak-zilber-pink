module

public import DrinfeldWeakZilberPink.Proofs.SubmoduleLinear

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:submodules`(b) (task S7)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Proposition
`prop:submodules`(b). Frozen statement: `WeakZilberPink.submodule_iff_blocks` (`Statement.lean`):
`H_L` is a sub-`Φ`-module iff `L` is stable under the projections onto the `m`-blocks.

Write `D = diag(θ^{m_i})`, so that `ν(θ x) = D ν(x)`, and `Φ_T(e_G(x)) = e_G(θ x)` formally
(`aeval_expSubst_comp`).

* Blocks `⟺` `D L ⊆ L` over `Kb` (`blocks_iff_dv`): `D` acts by `θ^μ` on the block `μ`, and the
  `θ^μ` are distinct, so the block projections are polynomials in `D` (Lagrange interpolation).
* `⇐`: `D L ⊆ L` over `Kb` gives `D (L ⊗ A) ⊆ L ⊗ A` for every `Kb`-algebra `A`
  (`dv_mem_of`, the form `ℓ_c ∘ D` lies in the `Kb`-span of the forms of `R`). So for every formal
  family with `ν(x) ∈ L` also `ν(θ x) ∈ L`, and by the formal criterion `f(e_G(θx)) = 0` for `f` in
  the ideal of `H_L`, i.e. `f ∘ Φ_T` lies in the ideal of `H_L`: `Φ_T(H_L) ⊆ H_L`.
* `⇒`: if `Φ_T(H_L) ⊆ H_L`, then `f ∘ Φ_T` lies in `I(H_L)`, which is the special ideal
  (`mem_specialIdeal_of_vanishing`, Nullstellensatz, the special ideal is radical). Hence every
  formal family with `ν(x) ∈ L` has `ν(θ x) ∈ L` (formal criterion, both directions). The family
  `ν(x) = ∑_k Y_k^M v_k` over `C⟦Y_1..Y_d⟧`, `(v_k)` a basis of `L` and `M` a common multiple of
  the `m_i` (`p`-th roots exist since `C` is perfect), then gives `D v_k ∈ L`
  (`dv_of_families`).

The connectedness part of `IsSubModule` is `special_isConnAlgSubgroup` (task S3), passed as the
hypothesis `hS3`.
-/

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

universe u v

namespace SubmoduleBlocks

open MvPowerSeries Intrinsic SubmoduleLinear

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- `θ ∈ Kb`. -/
abbrev θK : Kb := Invariant.alpha (K := Kb) (Polynomial.X : Polynomial Fq)

/-- `D = diag(θ^{m_i})` on `A^n`. -/
def Dv (A : Type*) [CommRing A] [Algebra Kb A] (v : Fin G.n → A) : Fin G.n → A :=
  fun i => algebraMap Kb A (θK (Fq := Fq) (Kb := Kb) ^ G.m i) * v i

/-! ### Formal functional equation for `Φ_T` at an arbitrary formal point -/

theorem aeval_expSubst_comp {N : ℕ} (x : Fin G.n → MvPowerSeries (Fin N) C)
    (hx : ∀ i, constantCoeff (x i) = 0) (f : MvPolynomial (Fin G.n) C) :
    MvPolynomial.aeval (fun i => G.expSubst C i (x i))
        (MvPolynomial.aeval (phiPoly (C := C) G Polynomial.X) f) =
      MvPolynomial.aeval (fun i => G.expSubst C i
        (MvPowerSeries.C (alphaC (Kb := Kb) (C := C) (Polynomial.X : Polynomial Fq)) * x i)) f := by
  have h1 := congrArg (fun φ => φ f) (MvPolynomial.comp_aeval (R := C)
    (f := phiPoly (C := C) G Polynomial.X)
    (MvPolynomial.aeval (fun i => G.expSubst C i (x i)) :
      MvPolynomial (Fin G.n) C →ₐ[C] MvPowerSeries (Fin N) C))
  simp only [AlgHom.comp_apply] at h1
  rw [h1]
  congr 2
  funext i
  have h3 := FormalCriterion.apE_map C (MvPolynomial.aeval (fun i => G.expSubst C i (x i)) :
      MvPolynomial (Fin G.n) C →ₐ[C] MvPowerSeries (Fin N) C)
    (Fintype.card Fq) (phiAG (G.φ i) Polynomial.X) (degB G Polynomial.X i) (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h3
  rw [phiPoly, h3, FormalCriterion.expSubst_eq, FormalCriterion.expSubst_eq,
    FormalCriterion.apE_addSubst_morph (isMorphG_phiAG (G.φ i) (G.s_eq i) Polynomial.X)
      (phiAG_supp G Polynomial.X i) (hx i)]
  congr 3
  rw [alphaC, ← Invariant.phiAG_zero (G.φ i) Polynomial.X]
  rfl

theorem nu_smul {N : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin N) C))
    (x : Fin G.n → MvPowerSeries (Fin N) C) :
    G.nu (fun i => Ideal.Quotient.mk 𝔭
        (MvPowerSeries.C (alphaC (Kb := Kb) (C := C) (Polynomial.X : Polynomial Fq)) * x i)) =
      Dv G (MvPowerSeries (Fin N) C ⧸ 𝔭) (G.nu (fun i => Ideal.Quotient.mk 𝔭 (x i))) := by
  funext i
  simp only [ProdModule.nu, Dv]
  have h : Ideal.Quotient.mk 𝔭 (MvPowerSeries.C (alphaC (Kb := Kb) (C := C)
      (Polynomial.X : Polynomial Fq)) * x i) =
      algebraMap Kb (MvPowerSeries (Fin N) C ⧸ 𝔭) (θK (Fq := Fq) (Kb := Kb)) *
        Ideal.Quotient.mk 𝔭 (x i) := by
    rw [map_mul]
    congr 1
    rw [alphaC, IsScalarTower.algebraMap_apply Kb C (MvPowerSeries (Fin N) C ⧸ 𝔭)]
    rfl
  rw [h, mul_pow, map_pow]
  ring

/-! ### Linear algebra -/

theorem θK_pow_inj : ∀ a b : ℕ, θK (Fq := Fq) (Kb := Kb) ^ a = θK (Fq := Fq) (Kb := Kb) ^ b →
    a = b := by
  have h := alphaC_pow_inj (Kb := Kb) (C := Kb) (Polynomial.X : Polynomial Fq) (by simp)
  simpa [alphaC] using h

/-- The coefficient vector of the form `ℓ_c`. -/
def kappa (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (i : Fin G.n) : Kb :=
  if h : G.cd.cls i = lam then (c ⟨i, h⟩ : Kb) else 0

theorem form_eq_sum {A : Type*} [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    G.form A lam c v = ∑ i, algebraMap Kb A (kappa G lam c i) * v i := by
  classical
  rw [FormalCriterion.form_apply]
  have hs := Finset.sum_subtype (Finset.univ.filter fun i => G.cd.cls i = lam)
    (p := fun i => G.cd.cls i = lam) (F := (inferInstance : Fintype (G.Idx lam))) (by simp)
    (fun i => algebraMap Kb A (kappa G lam c i) * v i)
  rw [Finset.sum_filter] at hs
  calc ∑ j : G.Idx lam, algebraMap Kb A (c j : Kb) * v j.1
      = ∑ j : G.Idx lam, algebraMap Kb A (kappa G lam c j.1) * v j.1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [kappa, j.2]
    _ = ∑ i, (if G.cd.cls i = lam then algebraMap Kb A (kappa G lam c i) * v i else 0) := hs.symm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · simp [kappa, h]

/-- `D = diag(θ^{m_i})` as a `Kb`-linear map. -/
def DvLin : (Fin G.n → Kb) →ₗ[Kb] (Fin G.n → Kb) where
  toFun := Dv G Kb
  map_add' v w := by funext i; simp [Dv, mul_add]
  map_smul' a v := by funext i; simp [Dv]; ring

/-- Extension of a `Kb`-linear form on `Kb^n` to `A^n`. -/
def extA (A : Type*) [CommRing A] [Algebra Kb A] (φ : Module.Dual Kb (Fin G.n → Kb))
    (v : Fin G.n → A) : A :=
  ∑ i, algebraMap Kb A (φ (Pi.single i 1)) * v i

theorem extA_eq {A : Type*} [CommRing A] [Algebra Kb A] (φ : Module.Dual Kb (Fin G.n → Kb))
    (κ : Fin G.n → Kb) (hκ : ∀ v, φ v = ∑ i, κ i * v i) (v : Fin G.n → A) :
    extA G A φ v = ∑ i, algebraMap Kb A (κ i) * v i := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hκ]
  simp [Pi.single_apply]

theorem dv_mem_of (R : G.RelSys) (hD : ∀ v ∈ R.subspace Kb, Dv G Kb v ∈ R.subspace Kb)
    {A : Type*} [CommRing A] [Algebra Kb A] {v : Fin G.n → A} (hv : v ∈ R.subspace A) :
    Dv G A v ∈ R.subspace A := by
  classical
  let gens : Set (Module.Dual Kb (Fin G.n → Kb)) :=
    {φ | ∃ lam, ∃ c ∈ R.R lam, φ = G.form Kb lam c}
  let W := Submodule.span Kb gens
  have hL : ∀ w ∈ W.dualCoannihilator, w ∈ R.subspace Kb := by
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    rw [FormalCriterion.mem_subspace_iff]
    intro lam c hc
    exact hw _ (Submodule.subset_span ⟨lam, c, hc, rfl⟩)
  have hP : ∀ φ ∈ W, extA G A φ v = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨lam, c, hc, rfl⟩ := hφ
      rw [extA_eq G _ (kappa G lam c) (fun w => form_eq_sum G lam c w), ← form_eq_sum]
      exact (FormalCriterion.mem_subspace_iff G R v).1 hv lam c hc
    | zero => simp [extA]
    | add φ ψ _ _ h1 h2 =>
      simp only [extA, LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
      rw [h1, h2, add_zero]
    | smul a φ _ h =>
      simp only [extA, LinearMap.smul_apply, smul_eq_mul, map_mul, mul_assoc] at h ⊢
      rw [← Finset.mul_sum, h, mul_zero]
  rw [FormalCriterion.mem_subspace_iff]
  intro lam c hc
  have hψ : G.form Kb lam c ∘ₗ DvLin G ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator]
    intro w hw
    exact (FormalCriterion.mem_subspace_iff G R _).1 (hD w (hL w hw)) lam c hc
  have := hP _ hψ
  rw [extA_eq G _ (fun i => kappa G lam c i * θK (Fq := Fq) (Kb := Kb) ^ G.m i)] at this
  · rw [form_eq_sum, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Dv, map_mul]
    ring
  · intro w
    simp only [LinearMap.comp_apply, DvLin, LinearMap.coe_mk, AddHom.coe_mk, form_eq_sum, Dv,
      Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem blocks_iff_dv (R : G.RelSys) :
    (∀ v ∈ R.subspace Kb, ∀ μ : ℕ, (fun i => if G.m i = μ then v i else 0) ∈ R.subspace Kb) ↔
      ∀ v ∈ R.subspace Kb, Dv G Kb v ∈ R.subspace Kb := by
  classical
  set S := Finset.univ.image G.m
  set θ := θK (Fq := Fq) (Kb := Kb)
  constructor
  · intro h v hv
    have : Dv G Kb v = ∑ μ ∈ S, θ ^ μ • (fun i => if G.m i = μ then v i else 0) := by
      funext i
      simp only [Dv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finset.sum_ite_eq S (G.m i), if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    rw [this]
    exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (h v hv μ)
  · intro h v hv μ
    by_cases hμ : μ ∈ S
    · let q : Polynomial Kb := ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C (θ ^ ν))
      have hq : q.eval (θ ^ μ) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro ν hν
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        intro he
        exact (Finset.mem_erase.1 hν).1 (θK_pow_inj _ _ he).symm
      have hpow : ∀ j : ℕ, (fun i => (θ ^ G.m i) ^ j * v i) ∈ R.subspace Kb := by
        intro j
        induction j with
        | zero => simpa using hv
        | succ j ih =>
          have := h _ ih
          convert this using 1
          funext i
          simp only [Dv, Algebra.algebraMap_self, RingHom.id_apply]
          ring
      have hqD : (fun i => q.eval (θ ^ G.m i) * v i) ∈ R.subspace Kb := by
        have : (fun i => q.eval (θ ^ G.m i) * v i) =
            ∑ j ∈ q.support, q.coeff j • (fun i => (θ ^ G.m i) ^ j * v i) := by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [this]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hpow j)
      convert Submodule.smul_mem _ (q.eval (θ ^ μ))⁻¹ hqD using 1
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs with hi
      · rw [hi, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
      · have : q.eval (θ ^ G.m i) = 0 := by
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (i := G.m i)
            (Finset.mem_erase.2 ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ?_
          simp
        rw [this, zero_mul, mul_zero]
    · have : (fun i => if G.m i = μ then v i else 0) = 0 := by
        funext i
        rw [if_neg]
        · rfl
        · intro hi; exact hμ (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [this]
      exact Submodule.zero_mem _

/-! ### The generic family -/

theorem dv_of_families (R : G.RelSys)
    (hfam : ∀ (N : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin N) C)) [𝔭.IsPrime]
      (x : Fin G.n → MvPowerSeries (Fin N) C), (∀ i, constantCoeff (x i) = 0) →
      R.Sat (fun i => Ideal.Quotient.mk 𝔭 (x i)) →
      Dv G _ (G.nu (fun i => Ideal.Quotient.mk 𝔭 (x i))) ∈ R.subspace _) :
    ∀ v ∈ R.subspace Kb, Dv G Kb v ∈ R.subspace Kb := by
  classical
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (ringChar Fq).Prime := ⟨hp⟩
  haveI : CharP Kb (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  haveI : CharP C (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Kb C).injective (ringChar Fq)
  set p := ringChar Fq with hpdef
  choose k hk using FormalCriterion.m_eq_pow G
  set K := ∑ i, k i
  have hkK : ∀ i, k i ≤ K := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  set L := R.subspace Kb
  set d := Module.finrank Kb L
  let b := Module.finBasis Kb L
  have hβ : ∀ i, G.β i ≠ 0 := fun i =>
    IsMorphG.coeff_zero_ne_zero (G.cd.iso_morph i) (G.cd.iso_ne i)
  let r : Fin d → Fin G.n → C := fun kk i =>
    (iterateFrobeniusEquiv C p (k i)).symm (algebraMap Kb C ((G.β i)⁻¹ * (b kk : Fin G.n → Kb) i))
  have hr : ∀ kk i, r kk i ^ (p ^ k i) =
      algebraMap Kb C ((G.β i)⁻¹ * (b kk : Fin G.n → Kb) i) := by
    intro kk i
    rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  let x : Fin G.n → MvPowerSeries (Fin d) C := fun i =>
    ∑ kk, MvPowerSeries.C (r kk i) * X kk ^ (p ^ (K - k i))
  have hp0 : ∀ e, p ^ e ≠ 0 := fun e => pow_ne_zero _ hp.ne_zero
  have hx0 : ∀ i, constantCoeff (x i) = 0 := by
    intro i
    simp [x, zero_pow (hp0 _)]
  haveI : CharP (MvPowerSeries (Fin d) C) p :=
    charP_of_injective_algebraMap (R := C) MvPowerSeries.C_injective p
  have hxpow : ∀ i, algebraMap Kb (MvPowerSeries (Fin d) C) (G.β i) * x i ^ G.m i =
      ∑ kk, MvPowerSeries.C (algebraMap Kb C ((b kk : Fin G.n → Kb) i)) * X kk ^ (p ^ K) := by
    intro i
    rw [hk i]
    simp only [x]
    rw [sum_pow_char_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel (hkK i), hr,
      MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul, ← map_mul,
      mul_inv_cancel_left₀ (hβ i)]
  set 𝔭 : Ideal (MvPowerSeries (Fin d) C) := ⊥
  have : 𝔭.IsPrime := by rw [Ideal.isPrime_iff]; refine ⟨bot_ne_top, fun {a b} h => ?_⟩; simpa [𝔭] using h
  have hinj : Function.Injective (Ideal.Quotient.mk 𝔭) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at ha
  have hS : ∀ (u : Fin G.n → Kb) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam),
      G.form _ lam c (fun i => algebraMap Kb (MvPowerSeries (Fin d) C ⧸ 𝔭) (u i) *
        G.nu (fun i => Ideal.Quotient.mk 𝔭 (x i)) i) =
      Ideal.Quotient.mk 𝔭 (∑ kk, MvPowerSeries.C (algebraMap Kb C
        (G.form Kb lam c (fun i => u i * (b kk : Fin G.n → Kb) i))) * X kk ^ (p ^ K)) := by
    intro u lam c
    have hnu : ∀ i, G.nu (fun i => Ideal.Quotient.mk 𝔭 (x i)) i =
        Ideal.Quotient.mk 𝔭 (algebraMap Kb (MvPowerSeries (Fin d) C) (G.β i) * x i ^ G.m i) := by
      intro i
      simp only [ProdModule.nu, map_mul, map_pow, Ideal.Quotient.mk_algebraMap]
    simp only [hnu, hxpow, form_eq_sum]
    simp only [← Ideal.Quotient.mk_algebraMap, ← map_mul, ← map_sum]
    congr 1
    simp only [MvPowerSeries.algebraMap_apply, Finset.mul_sum, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hsat : R.Sat (fun i => Ideal.Quotient.mk 𝔭 (x i)) := by
    show G.nu _ ∈ R.subspace _
    rw [FormalCriterion.mem_subspace_iff]
    intro lam c hc
    have h := hS 1 lam c
    simp only [Pi.one_apply, map_one, one_mul] at h
    rw [h]
    have hb : ∀ kk, G.form Kb lam c (b kk : Fin G.n → Kb) = 0 := fun kk =>
      (FormalCriterion.mem_subspace_iff G R _).1 (b kk).2 lam c hc
    simp [hb]
  have hD := hfam d 𝔭 x hx0 hsat
  have hDb : ∀ kk, Dv G Kb (b kk : Fin G.n → Kb) ∈ L := by
    intro kk
    rw [FormalCriterion.mem_subspace_iff]
    intro lam c hc
    have h := (FormalCriterion.mem_subspace_iff G R _).1 hD lam c hc
    rw [show Dv G _ (G.nu fun i => Ideal.Quotient.mk 𝔭 (x i)) = fun i =>
        algebraMap Kb _ (θK (Fq := Fq) (Kb := Kb) ^ G.m i) *
          G.nu (fun i => Ideal.Quotient.mk 𝔭 (x i)) i from rfl, hS, ← map_zero (Ideal.Quotient.mk 𝔭)] at h
    have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single kk (p ^ K))) (hinj h)
    rw [map_sum, map_zero, Finset.sum_eq_single kk] at h2
    · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, if_pos rfl, mul_one,
        map_eq_zero_iff _ (algebraMap Kb C).injective] at h2
      exact h2
    · intro kk' _ hne
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, if_neg, mul_zero]
      intro he
      exact hne ((Finsupp.single_left_inj (hp0 K)).1 he).symm
    · simp
  intro v hv
  have hrepr := b.sum_repr ⟨v, hv⟩
  have hv' : v = ∑ kk, (b.repr ⟨v, hv⟩ kk) • (b kk : Fin G.n → Kb) := by
    have := congrArg Subtype.val hrepr
    rw [Submodule.coe_sum] at this
    simpa using this.symm
  have : Dv G Kb v = DvLin G v := rfl
  rw [this, hv', map_sum]
  exact Submodule.sum_mem _ fun kk _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (hDb kk)

/-! ### The ideal of `H_L` -/

theorem mem_specialIdeal_of_vanishing (R : G.RelSys) {f : MvPolynomial (Fin G.n) C}
    (hf : f ∈ MvPolynomial.vanishingIdeal C (R.specialSet C)) : f ∈ R.specialIdeal C := by
  rw [RelSys.specialSet, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hf
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.1 hf
  rw [RelSys.specialIdeal, Submodule.mem_iInf] at hk ⊢
  intro 𝔭
  have h1 := hk 𝔭
  haveI : 𝔭.1.IsPrime := 𝔭.2.1
  rw [RingHom.mem_ker, map_pow] at h1
  exact RingHom.mem_ker.2 (eq_zero_of_pow_eq_zero h1)

/-! ### Assembly -/

theorem eval_comp_mem (R : G.RelSys) {N : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin N) C)) [𝔭.IsPrime]
    (x : Fin G.n → MvPowerSeries (Fin N) C) (hx : ∀ i, constantCoeff (x i) = 0)
    (hsat : R.Sat (fun i => Ideal.Quotient.mk 𝔭
      (MvPowerSeries.C (alphaC (Kb := Kb) (C := C) (Polynomial.X : Polynomial Fq)) * x i)))
    {f : MvPolynomial (Fin G.n) C} (hf : f ∈ R.specialIdeal C) :
    MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin N) C ⧸ 𝔭))
      (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (x i)))
      (MvPolynomial.aeval (phiPoly (C := C) G Polynomial.X) f) = 0 := by
  have hx' : ∀ i, constantCoeff (MvPowerSeries.C (alphaC (Kb := Kb) (C := C)
      (Polynomial.X : Polynomial Fq)) * x i) = 0 := fun i => by simp [hx i]
  have h := (formal_criterion_proof G R 𝔭 _ hx').2 hsat f hf
  rw [FormalCriterion.eval₂_mk] at h ⊢
  rw [aeval_expSubst_comp G x hx]
  exact h

/-- `⇐`: blocks give `Φ_T`-stability. -/
theorem phiT_stable_of_blocks (R : G.RelSys)
    (hD : ∀ v ∈ R.subspace Kb, Dv G Kb v ∈ R.subspace Kb) :
    ∀ y ∈ R.specialSet C, G.Phi C Polynomial.X y ∈ R.specialSet C := by
  intro y hy
  rw [RelSys.specialSet, MvPolynomial.mem_zeroLocus_iff] at hy ⊢
  intro f hf
  rw [← eval_phiComp]
  refine hy _ ?_
  rw [RelSys.specialIdeal, Submodule.mem_iInf]
  rintro ⟨𝔭, h𝔭, hsat⟩
  haveI := h𝔭
  rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom]
  have hX : ∀ i, constantCoeff (X i : MvPowerSeries (Fin G.n) C) = 0 := fun i => by simp
  have h := eval_comp_mem G R 𝔭 X hX ?_ hf
  · simp only [FormalCriterion.expSubst_X] at h
    exact h
  · show G.nu _ ∈ R.subspace _
    rw [nu_smul]
    exact dv_mem_of G R hD hsat

/-- `⇒`: `Φ_T`-stability gives `D L ⊆ L`. -/
theorem dv_of_phiT_stable (R : G.RelSys)
    (hst : ∀ y ∈ R.specialSet C, G.Phi C Polynomial.X y ∈ R.specialSet C) :
    ∀ v ∈ R.subspace Kb, Dv G Kb v ∈ R.subspace Kb := by
  refine dv_of_families (C := C) G R fun N 𝔭 _ x hx hsat => ?_
  have hx' : ∀ i, constantCoeff (MvPowerSeries.C (alphaC (Kb := Kb) (C := C)
      (Polynomial.X : Polynomial Fq)) * x i) = 0 := fun i => by simp [hx i]
  rw [← nu_smul]
  refine (formal_criterion_proof G R 𝔭 _ hx').1 fun f hf => ?_
  have hcomp : MvPolynomial.aeval (phiPoly (C := C) G Polynomial.X) f ∈ R.specialIdeal C := by
    refine mem_specialIdeal_of_vanishing G R ?_
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    rw [eval_phiComp]
    exact (MvPolynomial.mem_zeroLocus_iff.1 (hst y hy)) f hf
  have h := (formal_criterion_proof G R 𝔭 x hx).2 hsat _ hcomp
  rw [FormalCriterion.eval₂_mk] at h ⊢
  rw [← aeval_expSubst_comp G x hx]
  exact h

/-- **`prop:submodules`(b)** in the frozen form of `submodule_iff_blocks`, with
`special_isConnAlgSubgroup` (S3, connectedness part) as the hypothesis `hS3`. -/
theorem submodule_iff_blocks_of (R : G.RelSys) (hS3 : IsConnAlgSubgroup (R.specialSet C)) :
    G.IsSubModule C (R.specialSet C) ↔
      ∀ v ∈ R.subspace Kb, ∀ μ : ℕ, (fun i => if G.m i = μ then v i else 0) ∈ R.subspace Kb := by
  rw [blocks_iff_dv]
  exact ⟨fun h => dv_of_phiT_stable G R h.2, fun h => ⟨hS3, phiT_stable_of_blocks G R h⟩⟩

end SubmoduleBlocks

end

end WeakZilberPink
