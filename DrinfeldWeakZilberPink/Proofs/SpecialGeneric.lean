module

public import DrinfeldWeakZilberPink.Proofs.LieSet
public import DrinfeldWeakZilberPink.Proofs.FormalCriterion
public import DrinfeldWeakZilberPink.Infra.AddSubstBasics

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The generic formal family of `S_L` and the ideal of `H_L` (task S3, first part)

Task S3 of `goals/weak-zilber-pink/STATEMENTS.md` §4 (`opus-wz-s35`).

With the frozen definition (`RelSys.specialIdeal`), the ideal of `H_L` is the intersection over all
formal families `(C⟦X⟧ ⧸ 𝔭, x)` with `ν(x) ∈ L` of the kernels of `f ↦ f(e_G(x))`. We show that one
family suffices, the *generic family* of `S_L`:

* `M = p^K`, `e_i = M / m_i` (`LieSetProof.eexp`), `V₀ = {u ∈ k̄^n | (β_i u_i^M) ∈ L}` (a `k̄`-subspace
  of dimension `d = dim L`, `LieSetProof.twistSub`) with basis `a_1, …, a_d`;
* `x(t)_i = (∑_j a_{j,i} t_j)^{e_i} ∈ C⟦t_1, …, t_d⟧` (`genX`), so that `S_L = F(V₀)` is
  parametrized by `t`;
* `specialIdeal_eq_ker`: `I(H_L) = ker (f ↦ f(e_G(x(t))))`.

The inclusion `⊆` is the easy half of the formal criterion. For `⊇`, given a prime `𝔭` of
`C⟦X_1..X_n⟧` with `ν(X) ∈ L mod 𝔭`, put `𝔮 = {g | g^{(M)} ∈ 𝔭}` (`g^{(M)}` = coefficients raised
to the `M`-th power, a ring automorphism since `C` is perfect). The substitution
`ψ : X_i ↦ X_i^M` satisfies `ψ(g)^{(M)} = g^M` (`MvPowerSeries.map_iterateFrobenius_expand`), so
`ψ^{-1}(𝔮) = 𝔭`. Modulo `𝔮` the elements `v_i = X_i^{m_i}` satisfy the `k̄`-linear relations of
`V₀` (`M`-th roots of the relations of `L`), hence `v = A B v` for a left inverse `B` of the
parametrization `A` of `V₀` (double annihilator), hence `ψ(X) = X^M ≡ x(c)` with
`c = B v ∈ 𝔪^d`, and `ψ(f(e_G(X))) ≡ f(e_G(x(c))) = 0`.

Consequences proved here: `specialIdeal` is prime, it is the vanishing ideal of `specialSet`
(Nullstellensatz), and `specialIdeal_baseChange_proof` (frozen `specialIdeal_baseChange`).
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

/-! ## 1. Linear algebra over `k̄` -/

section Linear

variable (G) in
/-- `M = p^K` with `K = ∑ k_i`. -/
abbrev Mexp : ℕ := ringChar Fq ^ Ktot G

theorem Mexp_pos : 0 < Mexp G := pow_pos (prime_ringChar (Fq := Fq)).pos _

/-- `V₀ = {u ∈ k̄^n | (β_i u_i^M)_i ∈ L}`. -/
abbrev V0 (R : G.RelSys) : Submodule Kb (Fin G.n → Kb) := twistSub Kb R

theorem finrank_V0 (R : G.RelSys) : Module.finrank Kb (V0 R) = R.dim := by
  rw [finrank_twistSub, finrank_subspace_baseChange]

/-- A basis `a_1, …, a_d` of `V₀`. -/
def bas (R : G.RelSys) : Module.Basis (Fin R.dim) Kb (V0 R) :=
  Module.finBasisOfFinrankEq Kb _ (finrank_V0 R)

/-- The vectors `a_j ∈ k̄^n`. -/
def avec (R : G.RelSys) (j : Fin R.dim) : Fin G.n → Kb := (bas R j : Fin G.n → Kb)

theorem avec_mem (R : G.RelSys) (j : Fin R.dim) : avec R j ∈ V0 R := (bas R j).2

/-- The parametrization `A : k̄^d → V₀ ⊆ k̄^n`, `c ↦ ∑ c_j a_j`. -/
def Alin (R : G.RelSys) : (Fin R.dim → Kb) →ₗ[Kb] (Fin G.n → Kb) :=
  (V0 R).subtype ∘ₗ (bas R).equivFun.symm.toLinearMap

theorem Alin_apply (R : G.RelSys) (c : Fin R.dim → Kb) : Alin R c = ∑ j, c j • avec R j := by
  simp [Alin, avec, Module.Basis.equivFun_symm_apply]

theorem ker_Alin (R : G.RelSys) : LinearMap.ker (Alin R) = ⊥ := by
  rw [Alin, LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
    LinearEquiv.ker]

/-- A left inverse `B` of `A`. -/
def Blin (R : G.RelSys) : (Fin G.n → Kb) →ₗ[Kb] (Fin R.dim → Kb) :=
  (LinearMap.exists_leftInverse_of_injective (Alin R) (ker_Alin R)).choose

theorem Blin_Alin (R : G.RelSys) (c : Fin R.dim → Kb) : Blin R (Alin R c) = c :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (Alin R) (ker_Alin R)).choose_spec c

theorem Alin_Blin_of_mem (R : G.RelSys) {u : Fin G.n → Kb} (hu : u ∈ V0 R) :
    Alin R (Blin R u) = u := by
  have : u = Alin R ((bas R).equivFun ⟨u, hu⟩) := by
    simp [Alin]
  rw [this, Blin_Alin]

/-- An `M`-th root in `k̄`. -/
def rootM (a : Kb) : Kb := (IsAlgClosed.exists_pow_nat_eq a (Mexp_pos (G := G))).choose

theorem rootM_pow (a : Kb) : rootM (G := G) a ^ Mexp G = a :=
  (IsAlgClosed.exists_pow_nat_eq a (Mexp_pos (G := G))).choose_spec

/-- The `M`-th root of the relation `ℓ`, twisted by `β`: `r(ℓ)_i = (ℓ_i β_i)^{1/M}`. -/
def rvec (ℓ : Fin G.n → Kb) : Fin G.n → Kb := fun i => rootM (G := G) (ℓ i * G.β i)

theorem frob_sum {A : Type*} [CommRing A] [CharP A (ringChar Fq)] {ι : Type*} (s : Finset ι)
    (f : ι → A) (k : ℕ) : (∑ i ∈ s, f i) ^ ringChar Fq ^ k = ∑ i ∈ s, f i ^ ringChar Fq ^ k := by
  have : Fact (ringChar Fq).Prime := ⟨prime_ringChar (Fq := Fq)⟩
  exact sum_pow_char_pow (ringChar Fq) k s f

/-- `u ∈ V₀` iff `r(ℓ) · u = 0` for every relation vector `ℓ` of `L`. -/
theorem mem_V0_iff (R : G.RelSys) (u : Fin G.n → Kb) :
    u ∈ V0 R ↔ ∀ ℓ ∈ relVecs R, rvec (G := G) ℓ ⬝ᵥ u = 0 := by
  have : CharP Kb (ringChar Fq) := charP_of_alg (Fq := Fq) (Kb := Kb) Kb
  have key : ∀ ℓ : Fin G.n → Kb, pairing (fun i => algebraMap Kb Kb (G.β i) * u i ^ Mexp G) ℓ =
      (rvec (G := G) ℓ ⬝ᵥ u) ^ Mexp G := by
    intro ℓ
    rw [dotProduct, Mexp, frob_sum]
    change ∑ i, algebraMap Kb Kb (ℓ i) * (algebraMap Kb Kb (G.β i) * u i ^ Mexp G) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, rvec, rootM_pow]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  change (fun i => algebraMap Kb Kb (G.β i) * u i ^ Mexp G) ∈ R.subspace Kb ↔ _
  rw [mem_subspace_iff_relVecs]
  refine forall₂_congr fun ℓ _ => ?_
  rw [key, pow_eq_zero_iff (Mexp_pos (G := G)).ne']

/-- The functional `u ↦ r · u`. -/
def dp (r : Fin G.n → Kb) : Module.Dual Kb (Fin G.n → Kb) where
  toFun u := r ⬝ᵥ u
  map_add' u u' := dotProduct_add r u u'
  map_smul' t u := by simp [dotProduct_smul]

theorem dp_single (r : Fin G.n → Kb) (i : Fin G.n) : dp r (Pi.single i 1) = r i := by
  simp [dp]

/-- The span of the functionals `r(ℓ) · -`. -/
def Wrel (R : G.RelSys) : Submodule Kb (Module.Dual Kb (Fin G.n → Kb)) :=
  Submodule.span Kb ((fun ℓ => dp (rvec (G := G) ℓ)) '' relVecs R)

/-- The `i`-th row of `I - A B`. -/
def rowρ (R : G.RelSys) (i : Fin G.n) : Fin G.n → Kb := fun i' =>
  (if i = i' then 1 else 0) - Alin R (Blin R (Pi.single i' 1)) i

theorem rowρ_dot (R : G.RelSys) (i : Fin G.n) (u : Fin G.n → Kb) :
    rowρ R i ⬝ᵥ u = u i - Alin R (Blin R u) i := by
  have hu : u = ∑ i', u i' • (Pi.single i' 1 : Fin G.n → Kb) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, rowρ,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp [Pi.single_apply, mul_comm]

theorem dp_rowρ_mem (R : G.RelSys) (i : Fin G.n) : dp (rowρ R i) ∈ Wrel R := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Wrel R), Submodule.mem_dualAnnihilator]
  intro u hu
  rw [Submodule.mem_dualCoannihilator] at hu
  have hu0 : u ∈ V0 R := (mem_V0_iff R u).2 fun ℓ hℓ =>
    hu _ (Submodule.subset_span ⟨ℓ, hℓ, rfl⟩)
  change rowρ R i ⬝ᵥ u = 0
  rw [rowρ_dot, Alin_Blin_of_mem R hu0, sub_self]

/-- A property of functionals stable under `k̄`-linear combinations that holds on the generators
`r(ℓ) · -` holds on every row of `I - A B`. -/
theorem rowρ_induction (R : G.RelSys) (P : Module.Dual Kb (Fin G.n → Kb) → Prop) (h0 : P 0)
    (hadd : ∀ φ ψ, P φ → P ψ → P (φ + ψ)) (hsmul : ∀ (t : Kb) φ, P φ → P (t • φ))
    (hgen : ∀ ℓ ∈ relVecs R, P (dp (rvec (G := G) ℓ))) (i : Fin G.n) : P (dp (rowρ R i)) := by
  have hmem := dp_rowρ_mem R i
  generalize dp (rowρ R i) = φ at hmem
  induction hmem using Submodule.span_induction with
  | mem φ hφ => obtain ⟨ℓ, hℓ, rfl⟩ := hφ; exact hgen ℓ hℓ
  | zero => exact h0
  | add φ ψ _ _ h1 h2 => exact hadd φ ψ h1 h2
  | smul t φ _ h1 => exact hsmul t φ h1

end Linear

/-! ## 2. The generic family -/

section Generic

variable (C : Type*) [Field C] [Algebra Kb C]

/-- `∑_j a_{j,i} t_j`. -/
def genLin (R : G.RelSys) (i : Fin G.n) : MvPowerSeries (Fin R.dim) C :=
  ∑ j, MvPowerSeries.C (algebraMap Kb C (avec R j i)) * MvPowerSeries.X j

/-- The generic point of the germ of `S_L`: `x(t)_i = (∑_j a_{j,i} t_j)^{e_i}`. -/
def genX (R : G.RelSys) (i : Fin G.n) : MvPowerSeries (Fin R.dim) C := genLin C R i ^ eexp G i

/-- `e_G(x(t))`. -/
def genE (R : G.RelSys) (i : Fin G.n) : MvPowerSeries (Fin R.dim) C := G.expSubst C i (genX C R i)

/-- `f ↦ f(e_G(x(t)))`. -/
def genHom (R : G.RelSys) : MvPolynomial (Fin G.n) C →ₐ[C] MvPowerSeries (Fin R.dim) C :=
  MvPolynomial.aeval (genE C R)

theorem genX_constantCoeff (R : G.RelSys) (i : Fin G.n) :
    MvPowerSeries.constantCoeff (genX C R i) = 0 := by
  simp [genX, genLin, map_sum, zero_pow (eexp_pos G i).ne']

theorem charP_mvPowerSeries {σ : Type*} (hC : CharP C (ringChar Fq)) :
    CharP (MvPowerSeries σ C) (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap C (MvPowerSeries σ C)).injective _

/-- Any `x_i = (∑_j a_{j,i} s_j)^{e_i}` satisfies `ν(x) ∈ L`. -/
theorem sat_pow_lin (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A]
    [CharP A (ringChar Fq)] (s : Fin R.dim → A) :
    R.Sat (fun i => (∑ j, algebraMap Kb A (avec R j i) * s j) ^ eexp G i) := by
  rw [RelSys.Sat, FormalCriterion.mem_subspace_iff]
  intro lam c hc
  have hnu : G.nu (fun i => (∑ j, algebraMap Kb A (avec R j i) * s j) ^ eexp G i) =
      fun i => ∑ j, algebraMap Kb A (G.β i * avec R j i ^ Mexp G) * s j ^ Mexp G := by
    funext i
    change algebraMap Kb A (G.β i) * ((∑ j, algebraMap Kb A (avec R j i) * s j) ^ eexp G i) ^
      G.m i = _
    rw [← pow_mul, mul_comm (eexp G i), m_mul_eexp, frob_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, map_mul, map_pow]
    ring
  rw [FormalCriterion.form_apply, hnu]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 := (FormalCriterion.mem_subspace_iff G R _).1 (avec_mem R j) lam c hc
  rw [FormalCriterion.form_apply] at h0
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
  have : ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) *
      (algebraMap Kb A (G.β i.1 * avec R j i.1 ^ Mexp G) * s j ^ Mexp G) =
      algebraMap Kb A (∑ i : G.Idx lam, (c i : Kb) * (G.β i.1 * avec R j i.1 ^ Mexp G)) *
        s j ^ Mexp G := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul]
    ring
  rw [this, h0, map_zero, zero_mul]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `ν(x) ∈ L` is preserved by ring maps compatible with `Kb`. -/
theorem sat_map (R : G.RelSys) {A A' : Type*} [CommRing A] [Algebra Kb A] [CommRing A']
    [Algebra Kb A'] (h : A →+* A') (hh : ∀ k : Kb, h (algebraMap Kb A k) = algebraMap Kb A' k)
    {x : Fin G.n → A} (hx : R.Sat x) : R.Sat (fun i => h (x i)) := by
  rw [RelSys.Sat, FormalCriterion.mem_subspace_iff] at hx ⊢
  intro lam c hc
  rw [← FormalCriterion.map_form_nu G h hh, hx lam c hc, map_zero]

theorem genX_eq (R : G.RelSys) (i : Fin G.n) :
    genX C R i = (∑ j, algebraMap Kb (MvPowerSeries (Fin R.dim) C) (avec R j i) *
      MvPowerSeries.X j) ^ eexp G i := by
  simp only [genX, genLin, MvPowerSeries.algebraMap_apply]

theorem sat_genX (R : G.RelSys) : R.Sat (genX C R) := by
  have := charP_mvPowerSeries (Fq := Fq) C (σ := Fin R.dim) (charP_of_alg (Fq := Fq) (Kb := Kb) C)
  have h := sat_pow_lin R (A := MvPowerSeries (Fin R.dim) C) (fun j => MvPowerSeries.X j)
  convert h using 1
  funext i
  exact genX_eq C R i

/-- `I(H_L) ⊆ ker (f ↦ f(e_G(x(t))))`: the easy half of the formal criterion. -/
theorem specialIdeal_le_ker (R : G.RelSys) : R.specialIdeal C ≤ RingHom.ker (genHom C R) := by
  intro f hf
  have : (⊥ : Ideal (MvPowerSeries (Fin R.dim) C)).IsPrime := Ideal.isPrime_bot
  have hsat : R.Sat (fun i => Ideal.Quotient.mk ⊥ (genX C R i)) := by
    refine sat_map R (Ideal.Quotient.mk ⊥) (fun k => ?_) (sat_genX C R)
    rw [← Ideal.Quotient.mk_algebraMap]
  have h := formal_criterion_mpr G R (⊥ : Ideal (MvPowerSeries (Fin R.dim) C)) (genX C R)
    (genX_constantCoeff C R) hsat f hf
  rw [FormalCriterion.eval₂_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h
  exact h

end Generic

/-! ## 3. Every formal family on `S_L` factors through the generic one -/

section Reverse

variable (C : Type*) [Field C] [Algebra Kb C]

/-- `c̃_j = ∑_{i'} B(e_{i'})_j X_{i'}^{m_{i'}}`, i.e. `c̃ = B v` with `v_i = X_i^{m_i}`. -/
def ctil (R : G.RelSys) (j : Fin R.dim) : MvPowerSeries (Fin G.n) C :=
  ∑ i', MvPowerSeries.C (algebraMap Kb C (Blin R (Pi.single i' 1) j)) *
    MvPowerSeries.X i' ^ G.m i'

theorem ctil_constantCoeff (R : G.RelSys) (j : Fin R.dim) :
    MvPowerSeries.constantCoeff (ctil C R j) = 0 := by
  simp [ctil, map_sum, zero_pow (FormalCriterion.m_ne_zero' G _)]

/-- `v_i - (A B v)_i = (I - A B)_i · v`. -/
theorem row_identity (R : G.RelSys) (i : Fin G.n) :
    MvPowerSeries.X i ^ G.m i - ∑ j, MvPowerSeries.C (algebraMap Kb C (avec R j i)) * ctil C R j =
      ∑ i', MvPowerSeries.C (algebraMap Kb C (rowρ R i i')) * MvPowerSeries.X i' ^ G.m i' := by
  simp only [rowρ, Alin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum,
    map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ctil, apply_ite, map_one, map_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The rows of `I - A B` give elements of `𝔮` once the generators `r(ℓ)` do. -/
theorem mem_of_rel (R : G.RelSys) (𝔮 : Ideal (MvPowerSeries (Fin G.n) C))
    (hgen : ∀ ℓ ∈ relVecs R, ∑ i', MvPowerSeries.C (algebraMap Kb C (rvec (G := G) ℓ i')) *
      MvPowerSeries.X i' ^ G.m i' ∈ 𝔮) (i : Fin G.n) :
    ∑ i', MvPowerSeries.C (algebraMap Kb C (rowρ R i i')) * MvPowerSeries.X i' ^ G.m i' ∈ 𝔮 := by
  have h := rowρ_induction R (fun φ => ∑ i', MvPowerSeries.C (algebraMap Kb C
      (φ (Pi.single i' 1))) * MvPowerSeries.X i' ^ G.m i' ∈ 𝔮) ?_ ?_ ?_ ?_ i
  · simpa [dp_single] using h
  · simp
  · intro φ ψ h1 h2
    simp only [LinearMap.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    exact 𝔮.add_mem h1 h2
  · intro t φ h1
    have : ∑ i', MvPowerSeries.C (algebraMap Kb C ((t • φ) (Pi.single i' 1))) *
        MvPowerSeries.X i' ^ G.m i' = MvPowerSeries.C (algebraMap Kb C t) *
        ∑ i', MvPowerSeries.C (algebraMap Kb C (φ (Pi.single i' 1))) *
          MvPowerSeries.X i' ^ G.m i' := by
      simp [Finset.mul_sum, mul_assoc]
    rw [this]
    exact 𝔮.mul_mem_left _ h1
  · intro ℓ hℓ
    simpa [dp_single] using hgen ℓ hℓ

/-- `ker (f ↦ f(e_G(x(t)))) ⊆ I(H_L)`: every formal family with `ν(x) ∈ L` factors, after the
purely inseparable substitution `X ↦ X^M`, through the generic family. -/
theorem ker_le_specialIdeal (R : G.RelSys) : RingHom.ker (genHom C R) ≤ R.specialIdeal C := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  have hC : CharP C (ringChar Fq) := charP_of_alg (Fq := Fq) (Kb := Kb) C
  have : ExpChar C (ringChar Fq) := expChar_of_alg (Fq := Fq) (Kb := Kb) C
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  have hp0 : ringChar Fq ≠ 0 := (prime_ringChar (Fq := Fq)).ne_zero
  have hM0 : ringChar Fq ^ Ktot G ≠ 0 := pow_ne_zero _ hp0
  refine Submodule.mem_iInf _ |>.2 fun 𝔭' => ?_
  obtain ⟨𝔭, h𝔭, hsat⟩ := 𝔭'
  rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom]
  change MvPolynomial.eval₂ _ (fun j => Ideal.Quotient.mk 𝔭 (G.expSeries C j)) f = 0
  rw [FormalCriterion.eval₂_mk, Ideal.Quotient.eq_zero_iff_mem]
  let Fr : MvPowerSeries (Fin G.n) C →+* MvPowerSeries (Fin G.n) C :=
    MvPowerSeries.map (iterateFrobenius C (ringChar Fq) (Ktot G))
  let 𝔮 : Ideal (MvPowerSeries (Fin G.n) C) := 𝔭.comap Fr
  let ψ : MvPowerSeries (Fin G.n) C →ₐ[C] MvPowerSeries (Fin G.n) C :=
    MvPowerSeries.expand (ringChar Fq ^ Ktot G) (pow_ne_zero (Ktot G) hp0)
  have hFrψ : ∀ g, Fr (ψ g) = g ^ (ringChar Fq ^ Ktot G) := fun g =>
    MvPowerSeries.map_iterateFrobenius_expand (ringChar Fq) hp0 g (Ktot G)
  suffices hψ : ψ (MvPolynomial.aeval (G.expSeries C) f) ∈ 𝔮 by
    have h1 : Fr (ψ (MvPolynomial.aeval (G.expSeries C) f)) ∈ 𝔭 := hψ
    rw [hFrψ] at h1
    exact h𝔭.mem_of_pow_mem _ h1
  have hXM : ∀ i, MvPowerSeries.constantCoeff
      ((MvPowerSeries.X i : MvPowerSeries (Fin G.n) C) ^ (ringChar Fq ^ Ktot G)) = 0 := by
    intro i; simp [hp0]
  have hψe : ∀ i, ψ (G.expSeries C i) =
      G.expSubst C i (MvPowerSeries.X i ^ (ringChar Fq ^ Ktot G)) := by
    intro i
    rw [← FormalCriterion.expSubst_X, FormalCriterion.expSubst_eq, FormalCriterion.expSubst_eq]
    change MvPowerSeries.substAlgHom (MvPowerSeries.HasSubst.X_pow (pow_ne_zero (Ktot G) hp0)) _ = _
    rw [MvPowerSeries.coe_substAlgHom,
      FormalCriterion.subst_addSubst _ hQ _ _ hXM (by simp),
      MvPowerSeries.subst_X (MvPowerSeries.HasSubst.X_pow (pow_ne_zero _ hp0))]
  have hcomp : ∀ {σ τ : Type} (φ : MvPowerSeries σ C →ₐ[C] MvPowerSeries τ C)
      (e : Fin G.n → MvPowerSeries σ C),
      φ (MvPolynomial.aeval e f) = MvPolynomial.aeval (fun i => φ (e i)) f := by
    intro σ τ φ e
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [hcomp]
  simp_rw [hψe]
  -- the substitution `t ↦ c̃`
  have hc : MvPowerSeries.HasSubst (ctil C R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (ctil_constantCoeff C R)
  let Φc : MvPowerSeries (Fin R.dim) C →ₐ[C] MvPowerSeries (Fin G.n) C :=
    MvPowerSeries.substAlgHom hc
  have hΦe : ∀ i, Φc (genE C R i) = G.expSubst C i (Φc (genX C R i)) := by
    intro i
    rw [genE, FormalCriterion.expSubst_eq, FormalCriterion.expSubst_eq,
      MvPowerSeries.coe_substAlgHom,
      FormalCriterion.subst_addSubst _ hQ _ _ (ctil_constantCoeff C R) (genX_constantCoeff C R i)]
  have h0 : MvPolynomial.aeval (fun i => G.expSubst C i (Φc (genX C R i))) f = 0 := by
    have h1 := congrArg Φc hf
    rw [map_zero, genHom, hcomp] at h1
    simpa [hΦe] using h1
  -- the generators of `L` give relations of `v_i = X_i^{m_i}` modulo `𝔮`
  have hgen : ∀ ℓ ∈ relVecs R, ∑ i', MvPowerSeries.C (algebraMap Kb C (rvec (G := G) ℓ i')) *
      MvPowerSeries.X i' ^ G.m i' ∈ 𝔮 := by
    intro ℓ hℓ
    change Fr _ ∈ 𝔭
    have hFr : Fr (∑ i', MvPowerSeries.C (algebraMap Kb C (rvec (G := G) ℓ i')) *
        MvPowerSeries.X i' ^ G.m i') = ∑ i', MvPowerSeries.C (algebraMap Kb C (ℓ i' * G.β i')) *
        MvPowerSeries.X i' ^ G.m i' := by
      simp only [Fr, map_sum, map_mul, map_pow, MvPowerSeries.map_C, MvPowerSeries.map_X,
        iterateFrobenius_def]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [← map_pow, ← map_pow, rvec, rootM_pow, map_mul, map_mul]
    rw [hFr, ← Ideal.Quotient.eq_zero_iff_mem]
    have h1 := (mem_subspace_iff_relVecs R _).1 hsat ℓ hℓ
    refine Eq.trans ?_ h1
    rw [map_sum]
    change _ = ∑ i, algebraMap Kb _ (ℓ i) * (algebraMap Kb _ (G.β i) *
      (Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i)) ^ G.m i)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, FormalCriterion.mk_C_algebraMap, map_mul, mul_assoc]
  -- the congruence `X^M ≡ x(c̃) mod 𝔮`
  have hcong : ∀ i, MvPowerSeries.X i ^ (ringChar Fq ^ Ktot G) - Φc (genX C R i) ∈ 𝔮 := by
    intro i
    have hΦ : Φc (genX C R i) = (∑ j, MvPowerSeries.C (algebraMap Kb C (avec R j i)) *
        ctil C R j) ^ eexp G i := by
      rw [genX, genLin, map_pow, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, MvPowerSeries.substAlgHom_X,
        ← MvPowerSeries.c_eq_algebraMap]
    have hab : MvPowerSeries.X i ^ G.m i -
        ∑ j, MvPowerSeries.C (algebraMap Kb C (avec R j i)) * ctil C R j ∈ 𝔮 := by
      rw [row_identity]
      exact mem_of_rel C R 𝔮 hgen i
    rw [hΦ, ← m_mul_eexp G i, pow_mul]
    refine Ideal.Quotient.eq.1 ?_
    have h2 := Ideal.Quotient.eq.2 hab
    simp only [map_pow] at h2 ⊢
    rw [h2]
  have hcong' : ∀ i, Ideal.Quotient.mkₐ C 𝔮 (G.expSubst C i (MvPowerSeries.X i ^
      (ringChar Fq ^ Ktot G))) = Ideal.Quotient.mkₐ C 𝔮 (G.expSubst C i (Φc (genX C R i))) := by
    intro i
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, ← ProdModule.expSubst_sub,
      FormalCriterion.expSubst_eq]
    refine FormalCriterion.addSubst_mem_of_mem _ hQ _ ?_ 𝔮 (hcong i)
    rw [map_sub, hXM, MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.constantCoeff_subst_eq_zero hc (ctil_constantCoeff C R)
        (genX_constantCoeff C R i), sub_zero]
  have hq : ∀ e : Fin G.n → MvPowerSeries (Fin G.n) C, Ideal.Quotient.mkₐ C 𝔮
      (MvPolynomial.aeval e f) = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ C 𝔮 (e i)) f := by
    intro e
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk C, hq]
  simp_rw [hcong']
  rw [← hq, h0, map_zero]

/-- **The ideal of `H_L` is the kernel of the generic family.** -/
theorem specialIdeal_eq_ker (R : G.RelSys) : R.specialIdeal C = RingHom.ker (genHom C R) :=
  le_antisymm (specialIdeal_le_ker C R) (ker_le_specialIdeal C R)

end Reverse

/-! ## 4. Consequences: primality, vanishing ideal, base change -/

section Consequences

theorem isDomain_mvPowerSeries (K : Type*) [Field K] (σ : Type*) : IsDomain (MvPowerSeries σ K) :=
  NoZeroDivisors.to_isDomain _

variable (C : Type*) [Field C] [Algebra Kb C]

/-- `I(H_L)` is prime. -/
theorem specialIdeal_isPrime (R : G.RelSys) : (R.specialIdeal C).IsPrime := by
  have := isDomain_mvPowerSeries C (Fin R.dim)
  rw [specialIdeal_eq_ker]
  exact RingHom.ker_isPrime _

/-- `I(H_L)` is the vanishing ideal of `H_L(C)` (Nullstellensatz). -/
theorem vanishingIdeal_specialSet [IsAlgClosed C] (R : G.RelSys) :
    MvPolynomial.vanishingIdeal C (R.specialSet C) = R.specialIdeal C := by
  rw [RelSys.specialSet, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
    (specialIdeal_isPrime C R).radical]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Kb C] in
theorem map_addSubst {σ : Type*} {C' : Type*} [Field C'] (φ : C →+* C') (Q : ℕ) (a : ℕ → C)
    (f : MvPowerSeries σ C) :
    MvPowerSeries.map φ (DenisAxSchanuel.addSubst Q a f) =
      DenisAxSchanuel.addSubst Q (fun j => φ (a j)) (MvPowerSeries.map φ f) := by
  ext μ
  rw [MvPowerSeries.coeff_map]
  change φ (DenisAxSchanuel.addSubst Q a f μ) = DenisAxSchanuel.addSubst Q _ _ μ
  simp only [DenisAxSchanuel.addSubst, map_sum, map_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_pow, MvPowerSeries.coeff_map]

theorem map_genX (R : G.RelSys) (i : Fin G.n) :
    MvPowerSeries.map (algebraMap Kb C) (genX Kb R i) = genX C R i := by
  simp [genX, genLin, map_pow, map_sum, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]

theorem map_genE (R : G.RelSys) (i : Fin G.n) :
    MvPowerSeries.map (algebraMap Kb C) (genE Kb R i) = genE C R i := by
  rw [genE, genE, expSubst, expSubst, map_addSubst, map_genX]
  rfl

theorem genHom_map (R : G.RelSys) (f : MvPolynomial (Fin G.n) Kb) :
    genHom C R (MvPolynomial.map (algebraMap Kb C) f) =
      MvPowerSeries.map (algebraMap Kb C) (genHom Kb R f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [genHom, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, MvPolynomial.map_X, map_mul, map_mul]
    simp only [genHom, MvPolynomial.aeval_X, map_genE]

/-- Coefficients of `f(e_G(x(t)))` are `k̄`-combinations of the coefficients of `f`. -/
theorem coeff_genHom (K : Type*) [Field K] [Algebra Kb K] (R : G.RelSys)
    (P : MvPolynomial (Fin G.n) K) (s : Finset (Fin G.n →₀ ℕ)) (hs : P.support ⊆ s)
    (γ : Fin R.dim →₀ ℕ) :
    MvPowerSeries.coeff γ (genHom K R P) =
      ∑ α ∈ s, P.coeff α * MvPowerSeries.coeff γ (genHom K R (MvPolynomial.monomial α 1)) := by
  have hP : P = ∑ α ∈ s, MvPolynomial.monomial α (P.coeff α) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_subset hs fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.1 hα, MvPolynomial.monomial_zero]
  conv_lhs => rw [hP]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show MvPolynomial.monomial α (P.coeff α) =
      MvPolynomial.C (P.coeff α) * MvPolynomial.monomial α 1 by
        rw [MvPolynomial.C_mul_monomial, mul_one],
    map_mul, MvPolynomial.algHom_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, MvPowerSeries.coeff_C_mul]

/-- **Base change.** `I(H_L)` over `C` is generated by `I(H_L)` over `k̄`. -/
theorem specialIdeal_baseChange_aux (R : G.RelSys) :
    R.specialIdeal C = Ideal.map (MvPolynomial.map (algebraMap Kb C)) (R.specialIdeal Kb) := by
  classical
  rw [specialIdeal_eq_ker, specialIdeal_eq_ker]
  apply le_antisymm
  · intro F hF
    rw [RingHom.mem_ker] at hF
    let b := Module.Basis.ofVectorSpace Kb C
    let Fk : Module.Basis.ofVectorSpaceIndex Kb C → MvPolynomial (Fin G.n) Kb := fun k =>
      ∑ α ∈ F.support, MvPolynomial.monomial α (b.repr (F.coeff α) k)
    have hcoeff : ∀ k α, (Fk k).coeff α = b.repr (F.coeff α) k := by
      intro k α
      simp only [Fk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.mem_support_iff]
      split_ifs with h
      · rfl
      · rw [not_not.1 h, map_zero, Finsupp.zero_apply]
    have hsupp : ∀ k, (Fk k).support ⊆ F.support := by
      intro k α hα
      rw [MvPolynomial.mem_support_iff] at hα ⊢
      intro h0
      rw [hcoeff, h0, map_zero, Finsupp.zero_apply] at hα
      exact hα rfl
    have hker : ∀ k, genHom Kb R (Fk k) = 0 := by
      intro k
      ext γ
      rw [coeff_genHom Kb R _ F.support (hsupp k), map_zero]
      have h1 := congrArg (MvPowerSeries.coeff γ) hF
      rw [coeff_genHom C R F F.support subset_rfl, map_zero] at h1
      have h2 : ∑ α ∈ F.support, F.coeff α *
          MvPowerSeries.coeff γ (genHom C R (MvPolynomial.monomial α 1)) =
          ∑ α ∈ F.support, MvPowerSeries.coeff γ (genHom Kb R (MvPolynomial.monomial α 1)) •
            F.coeff α := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [show (MvPolynomial.monomial α (1 : C)) = MvPolynomial.map (algebraMap Kb C)
            (MvPolynomial.monomial α 1) by simp [MvPolynomial.map_monomial], genHom_map,
          MvPowerSeries.coeff_map, Algebra.smul_def, mul_comm]
      rw [h2] at h1
      have h3 := congrArg (b.coord k) h1
      simp only [map_sum, map_smul, smul_eq_mul, map_zero, Module.Basis.coord_apply] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hcoeff, mul_comm]
    let K := F.support.biUnion fun α => (b.repr (F.coeff α)).support
    have hF : F = ∑ k ∈ K, MvPolynomial.C (b k) * MvPolynomial.map (algebraMap Kb C) (Fk k) := by
      ext α
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hcoeff]
      have h1 := b.linearCombination_repr (F.coeff α)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
      conv_lhs => rw [← h1]
      refine Finset.sum_subset ?_ ?_ |>.trans (Finset.sum_congr rfl fun k _ => ?_)
      · intro k hk
        by_cases hα : α ∈ F.support
        · exact Finset.mem_biUnion.2 ⟨α, hα, hk⟩
        · rw [MvPolynomial.notMem_support_iff.1 hα, map_zero] at hk
          simp at hk
      · intro k _ hk
        rw [Finsupp.notMem_support_iff.1 hk, zero_smul]
      · rw [Algebra.smul_def, mul_comm]
    rw [hF]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    exact hker k
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker, genHom_map, (RingHom.mem_ker).1 hf, map_zero]

end Consequences

end SpecialGeneric

/-- **After `def:special`**, the frozen `specialIdeal_baseChange`: "every special subgroup is
defined over `k̄`; its ideal is generated over `k̄`". -/
theorem specialIdeal_baseChange_proof (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys) :
    R.specialIdeal C = Ideal.map (MvPolynomial.map (algebraMap Kb C)) (R.specialIdeal Kb) :=
  SpecialGeneric.specialIdeal_baseChange_aux C R

end

end WeakZilberPink
