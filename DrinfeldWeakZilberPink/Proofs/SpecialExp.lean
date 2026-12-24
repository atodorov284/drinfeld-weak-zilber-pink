module

public import DrinfeldWeakZilberPink.Proofs.AL
public import DrinfeldWeakZilberPink.Proofs.SpecialExpCover
public import DrinfeldWeakZilberPink.Proofs.SpecialGeneric
public import DrinfeldWeakZilberPink.Proofs.FormalCriterion

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `lem:structure`(b) analytic part and (c): `e_G(S_L) = H_L` over `C_∞` (task S6)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, task S6 (`opus-wz-s6`).
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Lemma `lem:structure`.

Frozen statements: `WeakZilberPink.special_exp_image` and `WeakZilberPink.exp_preimage_special`
(`Statement.lean`). With them, `AL_maximal_proof` is `ALProof.AL_maximal_of`.

## Proof

Throughout `K` is a `C_∞`-type field (`CinfField`). Points are evaluated through the Taylor map:
the value of an entire series `F` at `y` is the constant coefficient of `shiftSeries y F`, and on
entire series this is a ring homomorphism (`shiftSeries_aeval`).

* **Monomial substitutions** (`coeff_addSubst_monomial`, `isRestricted_addSubst_monomial`,
  `cc_shiftSeries_addSubst_monomial`). The series `e(b X_i^e) = ∑_k c_k b^{q^k} X_i^{e q^k}` is
  entire when `e` is entire, and its value at `y` is `e(b y_i^e)`.
* **`e_G(S_L) ⊆ H_L`** (`expPt_mem_specialSet`). For `u ∈ S_L` the one-variable family
  `x_i(T) = u_i T^{e_i}` (`e_i m_i = p^K`) has `ν(x) = T^{p^K} ν(u) ∈ L`, so by the formal criterion
  `f(e_G(x(T))) = 0` in `K⟦T⟧` for `f ∈ I(H_L)`. Its value at `T = 1` is `f(e_G(u))`.
* **`H_L ⊆ e_G(S_L)`** (`specialSet_subset_image`): lying over from the cover data of `Proofs/SpecialExpCover.lean`.
* **`exp_preimage_special`**. The first assertion follows from `special_exp_image` and additivity
  of `e_G`. For the second, the inclusion `S_L ∩ B_ε ⊆ e_G^{-1}(H_L)` is the easy half, and the
  converse is `exists_ball_lieSet`: the relations `F_c` of `exists_relation_poly` lie in
  `I(H_L)` and `F_c(e_G(u)) = e_{ψ_λ}(ℓ_{Dc}(ν(u)))`, which for small `u` vanishes only if
  `ℓ_c(ν(u)) = 0` (`Λ_ψ` is discrete).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

namespace SpecialExp


/-! ### The analytic setting -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- `e_{φ_i}(b X_j^e)` is entire. -/
theorem isEntireSer_expSubst_monomial {N : ℕ} (i : Fin G.n) (j : Fin N) (b : K) {e : ℕ}
    (he : 0 < e) : IsEntireSer (G.expSubst K i (MvPowerSeries.C b * MvPowerSeries.X j ^ e)) := by
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  intro ρ
  have h1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (‖b‖ * |ρ j| ^ e) h1
  refine isRestricted_addSubst_monomial _ (two_le_Q0 (G.φ i)) _ j b he ρ (theta Fq K ^ M) ?_
    (summable_expCoeffC G i _)
  rw [norm_pow, CinfField.norm_theta (Fq := Fq)]
  exact hM.le

/-- The value of `e_{φ_i}(b X_j^e)` at `y` is `e_{φ_i}(b y_j^e)`. -/
theorem cc_shiftSeries_expSubst_monomial {N : ℕ} (i : Fin G.n) (j : Fin N) (b : K) {e : ℕ}
    (he : 0 < e) (y : Fin N → K) :
    MvPowerSeries.constantCoeff
        (shiftSeries y (G.expSubst K i (MvPowerSeries.C b * MvPowerSeries.X j ^ e))) =
      addConst (G.φ i).Q0 (G.expCoeffC K i) (b * y j ^ e) :=
  cc_shiftSeries_addSubst_monomial _ (two_le_Q0 (G.φ i)) _ j b he y

/-! ### `e_G(S_L) ⊆ H_L` -/

/-- The family `x_i(T) = u_i T^{e_i}` over `K⟦T⟧` satisfies `L` when `u ∈ S_L`. -/
theorem sat_monomial_family (R : G.RelSys) {u : Fin G.n → K} (hu : u ∈ R.lieSet K) :
    R.Sat (fun i => Ideal.Quotient.mk (⊥ : Ideal (MvPowerSeries (Fin 1) K))
      (MvPowerSeries.C (u i) * MvPowerSeries.X 0 ^ LieSetProof.eexp G i)) := by
  let A := MvPowerSeries (Fin 1) K
  have h1 : R.Sat (fun i => algebraMap K A (u i)) :=
    SpecialGeneric.sat_map (G := G) R (algebraMap K A)
      (fun k => (IsScalarTower.algebraMap_apply Kb K A k).symm) hu
  have h2 : R.Sat (fun i => (MvPowerSeries.C (u i) * MvPowerSeries.X 0 ^ LieSetProof.eexp G i : A)) := by
    have hnu : G.nu (fun i =>
        (MvPowerSeries.C (u i) * MvPowerSeries.X 0 ^ LieSetProof.eexp G i : A)) =
        (MvPowerSeries.X 0 ^ (ringChar Fq ^ LieSetProof.Ktot G) : A) •
          G.nu (fun i => algebraMap K A (u i)) := by
      funext i
      simp only [nu_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul,
        ← LieSetProof.m_mul_eexp G i, MvPowerSeries.c_eq_algebraMap]
      ring
    rw [RelSys.Sat, hnu]
    exact (R.subspace A).smul_mem _ h1
  exact SpecialGeneric.sat_map (G := G) R (A := A) (Ideal.Quotient.mk (⊥ : Ideal A))
    (fun k => Ideal.Quotient.mk_algebraMap Kb (⊥ : Ideal A) k) h2

/-- **`e_G(S_L) ⊆ H_L`.** -/
theorem expPt_mem_specialSet (R : G.RelSys) {u : Fin G.n → K} (hu : u ∈ R.lieSet K) :
    G.expPt K u ∈ R.specialSet K := by
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  set x : Fin G.n → MvPowerSeries (Fin 1) K :=
    fun i => MvPowerSeries.C (u i) * MvPowerSeries.X 0 ^ LieSetProof.eexp G i with hxdef
  have hx0 : ∀ i, MvPowerSeries.constantCoeff (x i) = 0 := fun i => by
    simp [hxdef, zero_pow (LieSetProof.eexp_pos G i).ne']
  have hcrit := (formal_criterion_proof G R (⊥ : Ideal (MvPowerSeries (Fin 1) K)) x hx0).2
    (sat_monomial_family G R hu)
  intro f hf
  have h1 := hcrit f hf
  -- lift to `K⟦T⟧`
  have h2 : MvPolynomial.aeval (fun i => G.expSubst K i (x i)) f = 0 := by
    have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal (MvPowerSeries (Fin 1) K))) :=
      fun a b h => by simpa [Ideal.Quotient.eq, sub_eq_zero] using h
    apply hinj
    rw [map_zero, ← h1, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    rfl
  have hent : ∀ i, IsEntireSer (G.expSubst K i (x i)) := fun i =>
    isEntireSer_expSubst_monomial G i 0 (u i) (LieSetProof.eexp_pos G i)
  have h3 := congrArg (fun F => MvPowerSeries.constantCoeff (shiftSeries (fun _ => (1 : K)) F)) h2
  rw [shiftSeries_aeval _ _ hent, ALProof.constantCoeff_aeval] at h3
  have hval : ∀ i, MvPowerSeries.constantCoeff
      (shiftSeries (fun _ => (1 : K)) (G.expSubst K i (x i))) = G.expPt K u i := fun i => by
    rw [cc_shiftSeries_expSubst_monomial G i 0 (u i) (LieSetProof.eexp_pos G i), one_pow,
      mul_one]
    rfl
  simp only [hval] at h3
  have h0 : shiftSeries (fun _ => (1 : K)) (0 : MvPowerSeries (Fin 1) K) = 0 := by
    ext β
    change ∑' m : Fin 1 →₀ ℕ, MvPowerSeries.coeff m (0 : MvPowerSeries (Fin 1) K) * _ = 0
    simp
  rw [h0, map_zero] at h3
  exact h3

/-! ### `H_L ⊆ e_G(S_L)` -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `x ↦ x^{p^a}` is injective on `K`. -/
theorem pow_char_pow_injective {N : ℕ} (hN : ∃ a, N = ringChar Fq ^ a) {x y : K}
    (h : x ^ N = y ^ N) : x = y := by
  haveI := charP_K (Fq := Fq) (K := K)
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  obtain ⟨a, rfl⟩ := hN
  have h2 : (x - y) ^ ringChar Fq ^ a = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : (ringChar Fq).Prime).ne_zero)
    |>.mp h2)

/-- **Assembly of `H_L ⊆ e_G(S_L)` by lying over.** Let `B` be a `K`-algebra with elements
`z_1..z_n` and `w_1..w_d` such that

* `z_i^{N_i} = r_i(w)` with `N_i` a power of `p` (`hzr`),
* every `w_k` is integral over `K[z]` (`hint`),
* every polynomial relation of `z` lies in `I(H_L)` (`hgen`),
* for every `ω ∈ K^d` some `u ∈ S_L` has `e_G(u)_i^{N_i} = r_i(ω)` (`hcov`).

Then `H_L ⊆ e_G(S_L)`. Indeed, a point `y ∈ H_L` is a point of `Spec K[z]`, which lifts to a point
`(y, ω)` of `Spec K[z, w]` (`exists_preimage_of_isIntegralElem`), so `y_i^{N_i} = r_i(ω)
= e_G(u)_i^{N_i}` and `y = e_G(u)`. In the application `B = K⟦t_1..t_d⟧`, `z = e_G(x(t))` for a
parametrization `x(t)` of the germ of `S_L` and `w_k = e_{ψ_λ(k)}(t_k^M)`. -/
theorem specialSet_subset_image_of (R : G.RelSys) {B : Type*} [CommRing B] [Algebra K B] {d : ℕ}
    (z : Fin G.n → B) (w : Fin d → B) (r : Fin G.n → MvPolynomial (Fin d) K) (N : Fin G.n → ℕ)
    (hN : ∀ i, ∃ a, N i = ringChar Fq ^ a)
    (hzr : ∀ i, z i ^ N i = MvPolynomial.aeval w (r i))
    (hint : ∀ k, ∃ p : Polynomial (MvPolynomial (Fin G.n) K), p.Monic ∧
      p.eval₂ (MvPolynomial.aeval z).toRingHom (w k) = 0)
    (hgen : RingHom.ker (MvPolynomial.aeval z : MvPolynomial (Fin G.n) K →ₐ[K] B) ≤
      R.specialIdeal K)
    (hcov : ∀ ω : Fin d → K, ∃ u ∈ R.lieSet K, ∀ i,
      G.expPt K u i ^ N i = MvPolynomial.aeval ω (r i)) :
    R.specialSet K ⊆ G.expPt K '' R.lieSet K := by
  classical
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  intro y hy
  set ev : MvPolynomial (Fin G.n ⊕ Fin d) K →ₐ[K] B := MvPolynomial.aeval (Sum.elim z w)
  set J := RingHom.ker ev
  set φ : MvPolynomial (Fin G.n) K →ₐ[K] MvPolynomial (Fin G.n ⊕ Fin d) K :=
    MvPolynomial.rename Sum.inl
  have hevφ : ∀ g, ev (φ g) = MvPolynomial.aeval z g := fun g => by
    simp only [ev, φ, MvPolynomial.aeval_rename]
    rfl
  have hI : J.comap φ.toRingHom ≤ R.specialIdeal K := by
    intro g hg
    apply hgen
    rw [RingHom.mem_ker, ← hevφ]
    exact hg
  have hint' : ∀ j : Fin G.n ⊕ Fin d, ((Ideal.Quotient.mk J).comp φ.toRingHom).IsIntegralElem
      (Ideal.Quotient.mk J (MvPolynomial.X j)) := by
    rintro (i | k)
    · have : Ideal.Quotient.mk J (MvPolynomial.X (Sum.inl i)) =
          ((Ideal.Quotient.mk J).comp φ.toRingHom) (MvPolynomial.X i) := by
        simp [φ]
      rw [this]
      exact RingHom.isIntegralElem_map _
    · obtain ⟨p, hpm, hp⟩ := hint k
      refine ⟨p, hpm, ?_⟩
      rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
      have h1 := Polynomial.hom_eval₂ p φ.toRingHom ev.toRingHom (MvPolynomial.X (Sum.inr k))
      have h2 : ev.toRingHom.comp φ.toRingHom = (MvPolynomial.aeval z).toRingHom :=
        RingHom.ext hevφ
      rw [h2] at h1
      change ev.toRingHom _ = 0
      rw [h1]
      simpa [ev] using hp
  obtain ⟨pt, hpt, hpty⟩ := exists_preimage_of_isIntegralElem φ J (R.specialIdeal K) hI hint' hy
  have hyi : ∀ i, pt (Sum.inl i) = y i := fun i => by
    rw [← hpty i]
    simp [φ]
  obtain ⟨u, hu, hu'⟩ := hcov (fun k => pt (Sum.inr k))
  refine ⟨u, hu, funext fun i => ?_⟩
  have hmem : (MvPolynomial.X (Sum.inl i) ^ N i - MvPolynomial.rename Sum.inr (r i) :
      MvPolynomial (Fin G.n ⊕ Fin d) K) ∈ J := by
    rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, Sum.elim_inl,
      MvPolynomial.aeval_rename, hzr i]
    simp [Function.comp_def]
  have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hpt) _ hmem
  rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, sub_eq_zero, hyi] at h0
  have hu'' := hu' i
  rw [show (fun k => pt (Sum.inr k)) = pt ∘ Sum.inr from rfl] at hu''
  rw [← hu''] at h0
  exact (pow_char_pow_injective (hN i) h0).symm

/-- **Cover data for `H_L`**: entire-series data `z = e_G(x(t))`, `w`, `r`, `N` as in
`specialSet_subset_image_of`, over `B = K⟦t_1..t_d⟧`. Proved in `Proofs/SpecialExpCover.lean`
(`exists_cover_data_of`), see the docstring there. -/
theorem exists_cover_data (R : G.RelSys) : ∃ (d : ℕ) (z : Fin G.n → MvPowerSeries (Fin d) K)
    (w : Fin d → MvPowerSeries (Fin d) K) (r : Fin G.n → MvPolynomial (Fin d) K)
    (N : Fin G.n → ℕ), (∀ i, ∃ a, N i = ringChar Fq ^ a) ∧
      (∀ i, z i ^ N i = MvPolynomial.aeval w (r i)) ∧
      (∀ k, ∃ p : Polynomial (MvPolynomial (Fin G.n) K), p.Monic ∧
        p.eval₂ (MvPolynomial.aeval z).toRingHom (w k) = 0) ∧
      RingHom.ker (MvPolynomial.aeval z : MvPolynomial (Fin G.n) K →ₐ[K] _) ≤ R.specialIdeal K ∧
      ∀ ω : Fin d → K, ∃ u ∈ R.lieSet K, ∀ i, G.expPt K u i ^ N i = MvPolynomial.aeval ω (r i) :=
  exists_cover_data_of G R

/-- **`H_L ⊆ e_G(S_L)`**, from the cover data by lying over. -/
theorem specialSet_subset_image (R : G.RelSys) : R.specialSet K ⊆ G.expPt K '' R.lieSet K := by
  obtain ⟨d, z, w, r, N, hN, hzr, hint, hgen, hcov⟩ := exists_cover_data G (K := K) R
  exact specialSet_subset_image_of G R z w r N hN hzr hint hgen hcov

/-! ### The ball around `0` -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem prod_le_of_mem {ι : Type*} {f : ι → ℝ} {t : Finset ι} (h0 : ∀ i ∈ t, 0 ≤ f i)
    (h1 : ∀ i ∈ t, f i ≤ 1) {a : ι} (ha : a ∈ t) : ∏ i ∈ t, f i ≤ f a := by
  classical
  rw [← Finset.mul_prod_erase t f ha]
  calc f a * ∏ i ∈ t.erase a, f i ≤ f a * 1 := by
        gcongr
        · exact h0 a ha
        · exact Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_of_mem_erase hi))
            fun i hi => h1 i (Finset.mem_of_mem_erase hi)
    _ = f a := mul_one _

/-- The value at `y` of `F(e_G(U))` is `F(e_G(y))`. -/
theorem cc_shift_aeval_expSeries (y : Fin G.n → K) (F : MvPolynomial (Fin G.n) K) :
    MvPowerSeries.constantCoeff (shiftSeries y (MvPolynomial.aeval (G.expSeries K) F)) =
      MvPolynomial.aeval (G.expPt K y) F := by
  have h := ALProof.cc_shift_graphEval G y (MvPolynomial.rename Sum.inr F)
  rw [ProdModule.graphEval, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at h
  exact h

/-- One relation: for `c ∈ R_λ` and `u` small with `e_G(u) ∈ H_L`, `ℓ_c(ν(u)) = 0`. -/
theorem exists_ball_form (R : G.RelSys) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (hc : c ∈ R.R lam) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ u : Fin G.n → K,
      (∀ i, ‖u i‖ < ε) → G.expPt K u ∈ R.specialSet K → G.form K lam c (G.nu u) = 0 := by
  classical
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  haveI := charP_K (Fq := Fq) (K := K)
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  set ψ := G.cd.ψ lam
  obtain ⟨D, hD, hD0, hDc⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam) c
  obtain ⟨F, hF⟩ := FormalCriterion.exists_relation_poly G K lam (fun i => D * (c i : Kb)) hDc
  set b : G.Idx lam → K := fun i => algebraMap Kb K (D * (c i : Kb) * G.β i.1) with hb
  set ψK := ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, G.cd.ψ_s lam, pow_one]
  have hexp : ∀ v : K, ψK.expVal v =
      addConst (Fintype.card Fq) (FormalCriterion.eC (C := K) ψ) v := by
    intro v
    unfold DrinfeldData.expVal
    rw [DrinfeldData.mapAlgHom_Q0, hQ]
    congr 1
    funext m
    rw [DrinfeldData.expCoeff_mapAlgHom]
    rfl
  have hQp : ∃ s, Fintype.card Fq = ringChar Fq ^ s := by
    obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
    exact ⟨k, hk⟩
  have hQ2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  -- `F ∈ I(H_L)`
  have hFmem : F ∈ R.specialIdeal K := by
    rw [SpecialGeneric.specialIdeal_eq_ker K R, RingHom.mem_ker, SpecialGeneric.genHom]
    have h1 := hF (SpecialGeneric.genX K R) (SpecialGeneric.genX_constantCoeff K R)
    have h2 : ∑ i : G.Idx lam, MvPowerSeries.C (algebraMap Kb K (D * (c i : Kb) * G.β i.1)) *
        SpecialGeneric.genX K R i.1 ^ G.m i.1 = 0 := by
      have hs := (FormalCriterion.mem_subspace_iff G R _).1 (SpecialGeneric.sat_genX K R) lam c hc
      rw [FormalCriterion.form_apply] at hs
      have := congrArg (fun t => MvPowerSeries.C (algebraMap Kb K D) * t) hs
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [nu_apply, map_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      ring
    rw [h2, addSubst_zero _ (by omega)] at h1
    exact h1
  -- the value of `F` at `e_G(u)`
  have hval : ∀ u : Fin G.n → K, MvPolynomial.aeval (G.expPt K u) F =
      ψK.expVal (∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1) := by
    intro u
    have h1 := hF (N := G.n) MvPowerSeries.X (fun i => MvPowerSeries.constantCoeff_X i)
    simp only [expSubst_X] at h1
    rw [← cc_shift_aeval_expSeries, h1, addSubst_sum (ringChar Fq) hQp]
    set g : G.Idx lam → MvPowerSeries (Fin G.n) K := fun i =>
      DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (C := K) ψ)
        (MvPowerSeries.C (algebraMap Kb K (D * (c i : Kb) * G.β i.1)) *
          MvPowerSeries.X i.1 ^ G.m i.1)
    have hm : ∀ i : G.Idx lam, 0 < G.m i.1 := fun i =>
      Nat.pos_of_ne_zero (FormalCriterion.m_ne_zero' G i.1)
    have hent : ∀ i, IsEntireSer (g i) := by
      intro i ρ
      have h1' : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
      obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (‖b i‖ * |ρ i.1| ^ G.m i.1) h1'
      refine isRestricted_addSubst_monomial _ hQ2 _ i.1 _ (hm i) ρ (theta Fq K ^ M) ?_ ?_
      · rw [norm_pow, CinfField.norm_theta (Fq := Fq)]
        exact hM.le
      · have := summable_expCoeff ψK (theta Fq K ^ M)
        simp only [ψK, DrinfeldData.expCoeff_mapAlgHom, DrinfeldData.mapAlgHom_Q0, hQ] at this
        exact this
    have hsum : (∑ i : G.Idx lam, g i) =
        MvPolynomial.aeval g (∑ i : G.Idx lam, (MvPolynomial.X i : MvPolynomial (G.Idx lam) K)) := by
      simp
    rw [hsum, shiftSeries_aeval _ _ hent, ALProof.constantCoeff_aeval]
    simp only [map_sum, MvPolynomial.aeval_X]
    let eH : K →+ K := AddMonoidHom.mk' ψK.expVal (u3_expVal_add ψK (G.cd.ψ_s lam))
    rw [show ψK.expVal (∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1) =
      eH (∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cc_shiftSeries_addSubst_monomial _ hQ2 _ i.1 _ (hm i)]
    exact (hexp _).symm
  obtain ⟨δ, hδ, hδker⟩ := kerExp_discrete ψK
  set Bsum : ℝ := ∑ i : G.Idx lam, ‖b i‖
  refine ⟨min 1 (δ / (1 + Bsum)), lt_min one_pos (div_pos hδ (by positivity)), min_le_left _ _,
    fun u hu hy => ?_⟩
  have hF0 : ψK.expVal (∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1) = 0 := by
    rw [← hval]
    exact hy F hFmem
  have hw0 : ∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1 = 0 := by
    by_contra hne
    have h1 := hδker _ hF0 hne
    have h2 : ‖∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1‖ < δ := by
      have hB : 0 ≤ Bsum := Finset.sum_nonneg fun i _ => norm_nonneg _
      calc ‖∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1‖
          ≤ ∑ i : G.Idx lam, ‖b i * u i.1 ^ G.m i.1‖ := norm_sum_le _ _
        _ ≤ ∑ i : G.Idx lam, ‖b i‖ * (δ / (1 + Bsum)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_pow]
          gcongr
          calc ‖u i.1‖ ^ G.m i.1 ≤ ‖u i.1‖ :=
                pow_le_of_le_one (norm_nonneg _) ((hu i.1).le.trans (min_le_left _ _))
                  (FormalCriterion.m_ne_zero' G i.1)
            _ ≤ δ / (1 + Bsum) := (hu i.1).le.trans (min_le_right _ _)
        _ = Bsum * (δ / (1 + Bsum)) := by rw [← Finset.sum_mul]
        _ < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
    linarith
  have : ∑ i : G.Idx lam, b i * u i.1 ^ G.m i.1 =
      algebraMap Kb K D * G.form K lam c (G.nu u) := by
    rw [FormalCriterion.form_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hb, nu_apply, map_mul]
    ring
  rw [this] at hw0
  exact (mul_eq_zero.mp hw0).resolve_left (by simpa using hD0)

/-- **`e_G^{-1}(H_L) ∩ B_ε ⊆ S_L`**. -/
theorem exists_ball_lieSet (R : G.RelSys) : ∃ ε : ℝ, 0 < ε ∧ ∀ u : Fin G.n → K,
    (∀ i, ‖u i‖ < ε) → G.expPt K u ∈ R.specialSet K → u ∈ R.lieSet K := by
  classical
  choose s hs using fun lam => IsNoetherian.noetherian (R.R lam)
  have hball : ∀ lam (c : G.Idx lam → G.E lam), ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (c ∈ R.R lam → ∀ u : Fin G.n → K, (∀ i, ‖u i‖ < ε) → G.expPt K u ∈ R.specialSet K →
        G.form K lam c (G.nu u) = 0) := by
    intro lam c
    by_cases hc : c ∈ R.R lam
    · obtain ⟨ε, h1, h2, h3⟩ := exists_ball_form G (K := K) R lam c hc
      exact ⟨ε, h1, h2, fun _ => h3⟩
    · exact ⟨1, one_pos, le_rfl, fun h => absurd h hc⟩
  choose e he0 he1 he using hball
  set P : Fin G.cd.ℓ → ℝ := fun lam => ∏ c ∈ s lam, e lam c
  have hP0 : ∀ lam, 0 < P lam := fun lam => Finset.prod_pos fun c _ => he0 lam c
  have hP1 : ∀ lam, P lam ≤ 1 := fun lam =>
    Finset.prod_le_one₀ (fun c _ => (he0 lam c).le) fun c _ => he1 lam c
  refine ⟨∏ lam, P lam, Finset.prod_pos fun lam _ => hP0 lam, fun u hu hy => ?_⟩
  have key : ∀ lam, ∀ c ∈ s lam, G.form K lam c (G.nu u) = 0 := by
    intro lam c hcs
    refine he lam c ?_ u (fun i => (hu i).trans_le ?_) hy
    · rw [← hs lam]
      exact Submodule.subset_span hcs
    · calc ∏ lam, P lam ≤ P lam :=
            prod_le_of_mem (fun l _ => (hP0 l).le) (fun l _ => hP1 l) (Finset.mem_univ lam)
        _ ≤ e lam c := prod_le_of_mem (fun c _ => (he0 lam c).le) (fun c _ => he1 lam c) hcs
  change G.nu u ∈ R.subspace K
  rw [FormalCriterion.mem_subspace_iff]
  intro lam c hc
  rw [← hs lam] at hc
  induction hc using Submodule.span_induction with
  | mem c hc => exact key lam c hc
  | zero => exact form_zero G lam _
  | add c c' _ _ h h' => rw [form_add, h, h', add_zero]
  | smul a c _ h => rw [form_smul, h, mul_zero]

end SpecialExp

open SpecialExp

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- **`lem:structure`(b), analytic part**, the frozen `special_exp_image`. -/
theorem special_exp_image_proof (R : G.RelSys) : G.expPt K '' R.lieSet K = R.specialSet K :=
  Set.Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact expPt_mem_specialSet G R hu)
    (specialSet_subset_image G R)

/-- **`lem:structure`(c)**, the frozen `exp_preimage_special`. -/
theorem exp_preimage_special_proof (R : G.RelSys) :
    {u | G.expPt K u ∈ R.specialSet K} =
        Set.image2 (· + ·) (R.lieSet K) {l | G.expPt K l = 0} ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ u : Fin G.n → K, (∀ i, ‖u i‖ < ε) →
        (G.expPt K u ∈ R.specialSet K ↔ u ∈ R.lieSet K) := by
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · intro u hu
    rw [Set.mem_setOf_eq, ← special_exp_image_proof G R] at hu
    obtain ⟨s, hs, hsu⟩ := hu
    refine ⟨s, hs, u - s, ?_, add_sub_cancel s u⟩
    have h := ALProof.expPt_add G s (u - s)
    rw [add_sub_cancel, ← hsu] at h
    exact (left_eq_add.mp h)
  · rintro _ ⟨s, hs, l, hl, rfl⟩
    rw [Set.mem_setOf_eq, ALProof.expPt_add, Set.mem_setOf_eq.mp hl, add_zero]
    exact expPt_mem_specialSet G R hs
  · obtain ⟨ε, hε, h⟩ := exists_ball_lieSet G (K := K) R
    exact ⟨ε, hε, fun u hu => ⟨h u hu, fun hs => expPt_mem_specialSet G R hs⟩⟩

/-- **`thm:AL`, maximal case**, the frozen `AL_maximal`. -/
theorem AL_maximal_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V Z : Set (Fin G.n → K))
    (hV : IsZarClosed V) (hZ : IsIrred Z) (a : Fin G.n → K) (ha : a ∈ Z)
    (hZV : ∀ u ∈ Z, G.expPt K u ∈ V)
    (hmax : ∀ Z' : Set (Fin G.n → K), IsIrred Z' → Z ⊆ Z' → (∀ u ∈ Z', G.expPt K u ∈ V) →
      Z' = Z) :
    Z = transl a ((G.relSysSet Z a).lieSet K) ∧
      G.expPt K '' Z = transl (G.expPt K a) ((G.relSysSet Z a).specialSet K) :=
  ALProof.AL_maximal_of G (fun R => special_exp_image_proof G (K := K) R) hP hT V Z hV hZ a ha hZV hmax

end

end WeakZilberPink
