module

public import DrinfeldWeakZilberPink.Foundations.InvariantCurves
public import DrinfeldWeakZilberPink.Infra.AddSubstBasics
public import DrinfeldWeakZilberPink.Proofs.FormalCriterion
public import DrinfeldWeakZilberPink.Unified.Drinfeld.PhaseCZariski
public import DrinfeldWeakZilberPink.Infra.TwistedDivision

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Helpers for `thm:invariant`, isogeny assertion (worker `opus-wz-d3h`)

Sub-lemmas of the two halves of `InvIsog.isMorphG_of_algDep` in
`Proofs/InvariantIsogenous.lean`:

* `additive_relation_of_algDep` (step (a)): a relation of minimal total degree between
  `f = e_φ(cZ)` and `g = e_ψ(dZ)` is additive. Pieces: `eq_zero_of_aeval_eq_zero` (a series of
  order one is transcendental), `subst_add_rescale_expSeries` (`f(Z + Y) = f(Z) + f(Y)` in
  `K⟦Z, Y⟧`), `additive_of_minimal` (the minimality argument), and `additive_is_pPoly` of
  `PhaseCZariski.lean` (additive polynomials are `p`-polynomials).
* `isMorphG_of_additive_relation` (steps (b)-(d)): `qrel_of_prel` (a `p`-polynomial relation
  gives a `q`-polynomial one), `exists_phiA_relation` (the left ideal argument: some `ψ_a`,
  `a ≠ 0`, lies in the ideal), `isMorphG_of_addPoly` (an additive polynomial `Q` with
  `Q(e_φ(cZ)) = e_ψ(λZ)` is a morphism).
-/

/-! ## Polynomial algebra for the minimality argument (namespace `InvIsogAdd`) -/

namespace WeakZilberPink.InvIsogAdd

open MvPolynomial

section Deg
variable {A : Type*} [CommRing A]

theorem totalDegree_X_pow_le' (i : Fin 2) (m : ℕ) :
    ((X i : MvPolynomial (Fin 2) A) ^ m).totalDegree ≤ m := by
  rw [X_pow_eq_monomial]
  exact (totalDegree_monomial_le _ _).trans (by simp)

theorem totalDegree_X_add_C_pow_sub (i : Fin 2) (a : A) (m : ℕ) :
    ((X i + C a) ^ m - X i ^ m : MvPolynomial (Fin 2) A).totalDegree ≤ m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [← map_natCast (C : A →+* MvPolynomial (Fin 2) A), ← map_pow, mul_assoc, ← map_mul]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C]
  have := totalDegree_X_pow_le' (A := A) i j
  omega

theorem totalDegree_X_add_C_pow_le (i : Fin 2) (a : A) (m : ℕ) :
    ((X i + C a) ^ m : MvPolynomial (Fin 2) A).totalDegree ≤ m := by
  refine (totalDegree_pow _ _).trans ?_
  have : (X i + C a : MvPolynomial (Fin 2) A).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simpa using totalDegree_X_pow_le' (A := A) i 1) (by simp))
  nlinarith

theorem totalDegree_shift_monomial (c : Fin 2 → A) (m n : ℕ) :
    ((X 0 + C (c 0)) ^ m * (X 1 + C (c 1)) ^ n - X 0 ^ m * X 1 ^ n :
      MvPolynomial (Fin 2) A).totalDegree ≤ m + n - 1 := by
  have h : ((X 0 + C (c 0)) ^ m * (X 1 + C (c 1)) ^ n - X 0 ^ m * X 1 ^ n :
      MvPolynomial (Fin 2) A) = ((X 0 + C (c 0)) ^ m - X 0 ^ m) * (X 1 + C (c 1)) ^ n +
        X 0 ^ m * ((X 1 + C (c 1)) ^ n - X 1 ^ n) := by ring
  rw [h]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X_add_C_pow_sub (0 : Fin 2) (c 0) m
      have := totalDegree_X_add_C_pow_le (1 : Fin 2) (c 1) n
      omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_X_add_C_pow_sub (1 : Fin 2) (c 1) n
      have := totalDegree_X_pow_le' (A := A) (0 : Fin 2) m
      omega

/-- Shifting the variables by constants lowers the degree of `P(w + c) - P(w)`. -/
theorem totalDegree_shift_sub_le (P : MvPolynomial (Fin 2) A) (c : Fin 2 → A) :
    (aeval (fun i => X i + C (c i)) P - P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ν hν => ?_)
  have hmon : ∀ (F : Fin 2 → MvPolynomial (Fin 2) A),
      aeval F (monomial ν (P.coeff ν)) = C (P.coeff ν) * (F 0 ^ ν 0 * F 1 ^ ν 1) := by
    intro F
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    rfl
  have h2 : monomial ν (P.coeff ν) = aeval (fun i => (X i : MvPolynomial (Fin 2) A))
      (monomial ν (P.coeff ν)) := by rw [aeval_X_left_apply]
  rw [hmon, h2, hmon, ← mul_sub]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_shift_monomial c (ν 0) (ν 1)).trans ?_
  have : ν 0 + ν 1 ≤ P.totalDegree := by
    have := le_totalDegree hν
    simpa [Finsupp.degree, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  omega

end Deg

section Main
variable {L : Type*} [Field L]

theorem coeff_toMv_mul (g m : PowerSeries L) (k j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j)
      (PowerSeries.toMvPowerSeries (σ := Fin 2) 0 g *
        PowerSeries.toMvPowerSeries (σ := Fin 2) 1 m) =
    PowerSeries.coeff k g * PowerSeries.coeff j m := by
  classical
  have hv : ∀ (i : Fin 2) (h : PowerSeries L) (n : ℕ),
      MvPowerSeries.coeff (Finsupp.single i n) (PowerSeries.toMvPowerSeries (σ := Fin 2) i h) =
        PowerSeries.coeff n h := by
    intro i h n
    have := MvPowerSeries.coeff_embDomain_rename (Function.Embedding.punit i) h
      (Finsupp.single () n)
    rw [Finsupp.embDomain_single] at this
    exact this
  have hz : ∀ (i : Fin 2) (h : PowerSeries L) (a : Fin 2 →₀ ℕ), (∀ n, a ≠ Finsupp.single i n) →
      MvPowerSeries.coeff a (PowerSeries.toMvPowerSeries (σ := Fin 2) i h) = 0 := by
    intro i h a ha
    rw [PowerSeries.toMvPowerSeries_apply]
    refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
    rintro ⟨a', rfl⟩
    apply ha (a' ())
    conv_lhs => rw [Finsupp.unique_single a']
    rw [Finsupp.mapDomain_single]
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single 0 k, Finsupp.single 1 j)]
  · rw [hv, hv]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : ∃ n, a = Finsupp.single 0 n
    · by_cases hb : ∃ n, b = Finsupp.single 1 n
      · obtain ⟨n, rfl⟩ := ha
        obtain ⟨n', rfl⟩ := hb
        exfalso
        apply hne
        have h0 := congrArg (fun w : Fin 2 →₀ ℕ => w 0) hab
        have h1 := congrArg (fun w : Fin 2 →₀ ℕ => w 1) hab
        simp at h0 h1
        rw [h0, h1]
      · push Not at hb
        rw [hz 1 m b hb, mul_zero]
    · push Not at ha
      rw [hz 0 g a ha, zero_mul]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]

theorem additive_of_minimal' (f g : PowerSeries L)
    (h0f : PowerSeries.constantCoeff f = 0) (h0g : PowerSeries.constantCoeff g = 0)
    (hf : PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L) f =
      PowerSeries.toMvPowerSeries (σ := Fin 2) 0 f + PowerSeries.toMvPowerSeries (σ := Fin 2) 1 f)
    (hg : PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L) g =
      PowerSeries.toMvPowerSeries (σ := Fin 2) 0 g + PowerSeries.toMvPowerSeries (σ := Fin 2) 1 g)
    (P : MvPolynomial (Fin 2) L) (hP : MvPolynomial.aeval ![f, g] P = 0)
    (hmin : ∀ R : MvPolynomial (Fin 2) L, R.totalDegree < P.totalDegree →
      MvPolynomial.aeval ![f, g] R = 0 → R = 0) :
    ∀ y z : Fin 2 → L,
      MvPolynomial.eval (y + z) P = MvPolynomial.eval y P + MvPolynomial.eval z P := by
  classical
  set x : Fin 2 → PowerSeries L := ![f, g] with hx
  set d := P.totalDegree with hd
  -- the degenerate case
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · have hPC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd0
    rw [hPC, aeval_C] at hP
    have : P.coeff 0 = 0 := by
      have := congrArg (PowerSeries.coeff 0) hP
      simpa using this
    rw [this, map_zero] at hPC
    intro y z
    simp [hPC]
  obtain ⟨P', hP'⟩ : ∃ P' : MvPolynomial (Fin 2) (PowerSeries L),
      P' = MvPolynomial.map (algebraMap L (PowerSeries L)) P := ⟨_, rfl⟩
  have hP'd : P'.totalDegree ≤ d := by
    rw [hP']
    exact Finset.sup_mono (support_map_subset _ _)
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (Fin 2) (PowerSeries L),
      G = aeval (fun i => X i + C (x i)) P' - P' := ⟨_, rfl⟩
  have hGd : G.totalDegree ≤ d - 1 := hG ▸ (totalDegree_shift_sub_le P' x).trans (by omega)
  -- the coefficient polynomials
  obtain ⟨Gk, hGk⟩ : ∃ Gk : ℕ → MvPolynomial (Fin 2) L, Gk = fun k =>
    ∑ μ ∈ G.support, monomial μ (PowerSeries.coeff k (G.coeff μ)) := ⟨_, rfl⟩
  have hGk_coeff : ∀ k μ, (Gk k).coeff μ = PowerSeries.coeff k (G.coeff μ) := by
    intro k μ
    rw [hGk]
    dsimp only
    rw [coeff_sum, Finset.sum_eq_single μ]
    · rw [coeff_monomial, if_pos rfl]
    · intro ν _ hν; rw [coeff_monomial, if_neg hν]
    · intro hμ; rw [notMem_support_iff.mp hμ, map_zero, coeff_monomial, if_pos rfl]
  have hGk_deg : ∀ k, (Gk k).totalDegree < d := by
    intro k
    rw [hGk]
    refine lt_of_le_of_lt (totalDegree_finsetSum_le fun μ hμ =>
      (totalDegree_monomial_le _ _).trans (le_totalDegree hμ)) ?_
    omega
  -- `Φ G = 0` in `L⟦Z, Y⟧`
  set ι0 : PowerSeries L →ₐ[L] MvPowerSeries (Fin 2) L := PowerSeries.toMvPowerSeries 0 with hι0
  set ι1 : PowerSeries L →ₐ[L] MvPowerSeries (Fin 2) L := PowerSeries.toMvPowerSeries 1 with hι1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : MvPolynomial (Fin 2) (PowerSeries L) →+* MvPowerSeries (Fin 2) L,
    Φ = eval₂Hom (ι0 : PowerSeries L →+* MvPowerSeries (Fin 2) L) (fun i => ι1 (x i)) := ⟨_, rfl⟩
  have hS : ∀ i, ι1 (x i) + ι0 (x i) =
      PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L) (x i) := by
    intro i
    fin_cases i
    · simp [hx, hf, ι0, ι1, add_comm]
    · simp [hx, hg, ι0, ι1, add_comm]
  have hHS : PowerSeries.HasSubst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hΦP' : ∀ (w : Fin 2 → MvPowerSeries (Fin 2) L),
      eval₂Hom (ι0 : PowerSeries L →+* MvPowerSeries (Fin 2) L) w P' = aeval w P := by
    intro w
    rw [hP', coe_eval₂Hom, eval₂_map, AlgHom.comp_algebraMap]
    rfl
  have hΦG : Φ G = 0 := by
    rw [hG, map_sub, aeval_eq_bind₁, hΦ, eval₂Hom_bind₁]
    simp only [map_add, eval₂Hom_X', eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hΦP', hΦP']
    have h1 : (fun i => ι1 (x i) + ι0 (x i)) = fun i =>
        PowerSeries.substAlgHom hHS (x i) := by
      funext i; rw [hS, PowerSeries.coe_substAlgHom]
    rw [h1, ← MvPolynomial.comp_aeval_apply, hP, map_zero]
    have h2 : (fun i => ι1 (x i)) = fun i => ι1 (x i) := rfl
    rw [← MvPolynomial.comp_aeval_apply (φ := ι1), hP, map_zero, sub_zero]
  have hΦexp : Φ G = ∑ μ ∈ G.support, ι0 (G.coeff μ) * ι1 (∏ i, x i ^ μ i) := by
    rw [hΦ, coe_eval₂Hom, eval₂_eq']
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_prod]
    simp [map_pow]
  have hGk0 : ∀ k, aeval x (Gk k) = 0 := by
    intro k
    ext j
    have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j))
      (hΦexp.symm.trans hΦG)
    rw [map_sum, map_zero] at h
    simp only [hι0, hι1, coeff_toMv_mul] at h
    rw [hGk, map_sum, map_sum, map_zero]
    rw [← h]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp [PowerSeries.coeff_C_mul]
  have hGk_zero : ∀ k, Gk k = 0 := fun k => hmin _ (hGk_deg k) (hGk0 k)
  have hG0 : G = 0 := by
    ext μ : 1
    refine PowerSeries.ext fun k => ?_
    rw [← hGk_coeff, hGk_zero]
    simp
  have hGeq : aeval (fun i => X i + C (x i)) P' = P' := by
    rw [hG] at hG0; exact sub_eq_zero.mp hG0
  -- `P(C y + x) = C (P(y))`
  have hstar : ∀ y : Fin 2 → L, aeval (fun i => algebraMap L (PowerSeries L) (y i) + x i) P =
      algebraMap L (PowerSeries L) (eval y P) := by
    intro y
    have h := congrArg (eval₂Hom (RingHom.id (PowerSeries L))
      (fun i => algebraMap L (PowerSeries L) (y i))) hGeq
    rw [aeval_eq_bind₁, eval₂Hom_bind₁] at h
    simp only [map_add, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply] at h
    rw [hP', coe_eval₂Hom, coe_eval₂Hom, eval₂_map, eval₂_map, RingHom.id_comp] at h
    rw [show (aeval fun i => algebraMap L (PowerSeries L) (y i) + x i) P =
      eval₂ (algebraMap L (PowerSeries L)) (fun i => algebraMap L (PowerSeries L) (y i) + x i) P
      from rfl, h]
    rw [eval, coe_eval₂Hom, eval₂_comp_left]
    rfl
  -- the polynomial `P(w + y) - P(w) - P(y)` has degree `< d` and vanishes at `x`
  have hRy : ∀ y : Fin 2 → L,
      aeval (fun i => X i + C (y i)) P - P - C (eval y P) = 0 := by
    intro y
    refine hmin _ ?_ ?_
    · refine lt_of_le_of_lt ((totalDegree_sub _ _).trans (max_le ?_ (by simp))) (by omega : d - 1 < d)
      exact totalDegree_shift_sub_le P y
    · rw [map_sub, map_sub, MvPolynomial.comp_aeval_apply, hP, sub_zero, aeval_C]
      simp only [map_add, aeval_X, aeval_C]
      rw [← hstar y, sub_eq_zero]
      congr 2
      funext i
      exact add_comm _ _
  intro y z
  have h := congrArg (eval y) (hRy z)
  rw [map_sub, map_sub, eval_C, map_zero] at h
  have hev : eval y (aeval (fun i => X i + C (z i)) P) = eval (y + z) P := by
    change aeval y (aeval (fun i => X i + C (z i)) P) = aeval (y + z) P
    rw [MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    simp
  rw [hev] at h
  linear_combination h

end Main

end WeakZilberPink.InvIsogAdd

namespace WeakZilberPink

open DenisAxSchanuel Polynomial

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

namespace InvIsogAux

open Invariant

/-! ## 1. Transcendence of a series of order one -/

section Transc

variable {L : Type*} [Field L]

/-- A power series of order exactly one is transcendental over the coefficient field: the
coefficient of `Z^{n₀}` in `F(f)` is `F_{n₀} · f_1^{n₀}` for `n₀` the trailing degree of `F`. -/
theorem eq_zero_of_aeval_eq_zero {f : PowerSeries L} (h0 : PowerSeries.constantCoeff f = 0)
    (h1 : PowerSeries.coeff 1 f ≠ 0) {F : L[X]} (hF : aeval f F = 0) : F = 0 := by
  classical
  by_contra hF0
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ f := PowerSeries.X_dvd_iff.mpr h0
  have hu0 : PowerSeries.constantCoeff u = PowerSeries.coeff 1 f := by
    rw [hu, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set n₀ := F.natTrailingDegree with hn₀
  have hlead : F.coeff n₀ ≠ 0 := by
    have := mt Polynomial.trailingCoeff_eq_zero.mp hF0
    exact this
  have h := congrArg (PowerSeries.coeff n₀) hF
  rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_eq_single n₀] at h
  · rw [hu, mul_pow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hu0, map_zero,
      smul_eq_mul] at h
    exact mul_ne_zero hlead (pow_ne_zero _ h1) h
  · intro n _ hn
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, zero_mul]
    · rw [hu, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  · intro h'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree F))) h'


/-- The coefficients of a `p`-polynomial relation `∑_e a_e f^{p^e} = 0` vanish, `f` of order one. -/
theorem pPoly_coeff_eq_zero (p : ℕ) (hp : 2 ≤ p) {n : ℕ} {f : PowerSeries L}
    (h0 : PowerSeries.constantCoeff f = 0) (h1 : PowerSeries.coeff 1 f ≠ 0) (a : Fin n → L)
    (h : ∑ e : Fin n, PowerSeries.C (a e) * f ^ (p ^ (e : ℕ)) = 0) : ∀ e, a e = 0 := by
  classical
  set F : L[X] := ∑ e : Fin n, Polynomial.C (a e) * Polynomial.X ^ (p ^ (e : ℕ)) with hF
  have hF0 : F = 0 := by
    refine eq_zero_of_aeval_eq_zero h0 h1 ?_
    rw [hF, map_sum]
    simpa [PowerSeries.algebraMap_apply] using h
  intro e
  have hc := congrArg (fun G : L[X] => G.coeff (p ^ (e : ℕ))) hF0
  simp only [hF, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single e] at hc
  · simpa using hc
  · intro e' _ he'
    have : p ^ (e : ℕ) ≠ p ^ (e' : ℕ) := fun hpe =>
      he' (Fin.ext (Nat.pow_right_injective hp hpe).symm)
    simp [this]
  · intro he; exact absurd (Finset.mem_univ e) he

end Transc

/-! ## 2. Step (a): a minimal relation is additive -/

section StepA

/-- An additive series is the substitution of `X` into itself (`addSubst`). -/
theorem addSeries_eq_addSubst {K : Type*} [Field K] {Q : ℕ} (hQ : 2 ≤ Q) (a : ℕ → K) :
    (Invariant.addSeries Q a : PowerSeries K) =
      DenisAxSchanuel.addSubst Q a (MvPowerSeries.X () : MvPowerSeries Unit K) := by
  classical
  ext n
  rw [Invariant.addSeries, PowerSeries.coeff_mk]
  show _ = ∑ m ∈ Finset.range ((Finsupp.single () n).degree + 1),
    a m * MvPowerSeries.coeff (Finsupp.single () n) ((MvPowerSeries.X () : MvPowerSeries Unit K) ^ (Q ^ m))
  have hQ0 : ∀ m, Q ^ m ≠ 0 := fun m => pow_ne_zero _ (by omega)
  simp only [MvPowerSeries.coeff_X_pow, Finsupp.degree_single, Finsupp.single_eq_single_iff,
    true_and, hQ0, and_false, or_false, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (Nat.find h)]
    · rw [if_pos (Nat.find_spec h)]
    · intro m _ hm
      rw [if_neg]
      intro hm'
      exact hm (Nat.pow_right_injective hQ (hm'.symm.trans (Nat.find_spec h)))
    · intro hn
      exact absurd (Finset.mem_range.mpr (by
        have := Nat.find_spec h
        have h2 : Nat.find h < Q ^ Nat.find h := Nat.lt_pow_self (by omega)
        omega)) hn
  · refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [if_neg]
    rintro rfl
    exact h ⟨m, rfl⟩

/-- **Additivity of the exponential in `K⟦Z, Y⟧`**: `f(Z + Y) = f(Z) + f(Y)` for
`f = e_φ(cZ) = ∑ c^{q^n} c_n Z^{q^n}` (`subst_addSubst`, `addSubst_add`). -/
theorem subst_add_rescale_expSeries {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (φ : DrinfeldData Fq K) (c : K) :
    PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)
        (PowerSeries.rescale c (expSeries φ)) =
      PowerSeries.toMvPowerSeries (σ := Fin 2) 0 (PowerSeries.rescale c (expSeries φ)) +
        PowerSeries.toMvPowerSeries (σ := Fin 2) 1 (PowerSeries.rescale c (expSeries φ)) := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have : CharP K (ringChar Fq) := charP_K
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨e, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  rw [expSeries_eq_addSeries, rescale_addSeries hq2, addSeries_eq_addSubst hq2,
    PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_eq_subst]
  have hX : ∀ x : MvPowerSeries (Fin 2) K, MvPowerSeries.constantCoeff x = 0 →
      PowerSeries.subst x (DenisAxSchanuel.addSubst (Fintype.card Fq)
        (fun n => c ^ (Fintype.card Fq ^ n) * φ.expCoeff n) (MvPowerSeries.X () : MvPowerSeries Unit K)) =
        DenisAxSchanuel.addSubst (Fintype.card Fq)
          (fun n => c ^ (Fintype.card Fq ^ n) * φ.expCoeff n) x := by
    intro x hx
    show MvPowerSeries.subst (fun _ => x) _ = _
    rw [FormalCriterion.subst_addSubst _ hq2 _ _ (fun _ => hx) (MvPowerSeries.constantCoeff_X _),
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => hx)]
  rw [hX _ (by simp), hX _ (by simp), hX _ (by simp)]
  exact WeakZilberPink.addSubst_add (ringChar Fq) ⟨e, hq⟩ _ _ _


/-- **The minimality argument.** Let `f, g ∈ L⟦Z⟧` be additive (`f(Z + Y) = f(Z) + f(Y)`) without
constant term, and `P ≠ 0` a relation `P(f, g) = 0` of minimal total degree `d`. Then `P` is
additive: `P(y + z) = P(y) + P(z)` on `L²`.

Route. Write `P(u + u', v + v') - P(u, v) - P(u', v') = ∑_μ (u, v)^μ D_μ(u', v')` with
`D_μ = ∑_{ν > μ} p_ν binom(ν, μ) (u', v')^{ν - μ}` for `μ ≠ 0` and `D_0 = 0` (`P(0, 0) = 0`);
so `deg D_μ ≤ d - |μ|` and `D_μ = 0` for `|μ| ≥ d`. Evaluating at
`(f(Z), g(Z), f(Y), g(Y))` (the substitution `Z ↦ Z + Y` kills `P(f, g)`) gives
`∑_μ D_μ(f(Y), g(Y)) (f, g)^μ(Z) = 0` in `L⟦Z, Y⟧`; the `Y^k`-coefficient is
`W_k(f, g) = 0` with `W_k = ∑_μ [Y^k] D_μ(f, g) · (u, v)^μ` of degree `< d`, so `W_k = 0`, i.e.
`D_μ(f, g) = 0`; as `deg D_μ < d` for `μ ≠ 0`, `D_μ = 0`. Hence the polynomial identity, and
evaluation gives the claim. -/
theorem additive_of_minimal {L : Type*} [Field L] (f g : PowerSeries L)
    (h0f : PowerSeries.constantCoeff f = 0) (h0g : PowerSeries.constantCoeff g = 0)
    (hf : PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L) f =
      PowerSeries.toMvPowerSeries (σ := Fin 2) 0 f + PowerSeries.toMvPowerSeries (σ := Fin 2) 1 f)
    (hg : PowerSeries.subst (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) L) g =
      PowerSeries.toMvPowerSeries (σ := Fin 2) 0 g + PowerSeries.toMvPowerSeries (σ := Fin 2) 1 g)
    (P : MvPolynomial (Fin 2) L) (hP : MvPolynomial.aeval ![f, g] P = 0)
    (hmin : ∀ R : MvPolynomial (Fin 2) L, R.totalDegree < P.totalDegree →
      MvPolynomial.aeval ![f, g] R = 0 → R = 0) :
    ∀ y z : Fin 2 → L,
      MvPolynomial.eval (y + z) P = MvPolynomial.eval y P + MvPolynomial.eval z P :=
  InvIsogAdd.additive_of_minimal' f g h0f h0g hf hg P hP hmin

end StepA

/-! ## 3. Steps (b)-(d): an additive relation gives a morphism -/

section StepB

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]


/-! ### Helpers for `qrel_of_prel` and `exists_phiA_relation` (worker `opus-wz-d3c`) -/

theorem addPoly_eq_qpoly (Q : ℕ) (c : ℕ → K) (N : ℕ) :
    addPoly Q c N = TwistedDiv.qpoly Q c N := rfl

/-- `φ_{T^k}` as the `k`-fold composite of `φ_T`. -/
theorem addPoly_iterate (ψ : DrinfeldData Fq K) (k : ℕ) :
    addPoly (Fintype.card Fq) (addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k) (k * ψ.r + 1) =
      (addPoly (Fintype.card Fq) ψ.phiCoeffsG (ψ.r + 1)).comp^[k] X := by
  have hD : ∀ m, ψ.r < m → ψ.phiCoeffsG m = 0 := fun m hm => phiCoeffsG_eq_zero_of_lt ψ hm
  have hvan : ∀ j m, j * ψ.r + 1 ≤ m → addCompPowG (Fintype.card Fq) ψ.phiCoeffsG j m = 0 :=
    fun j m hm => addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ ψ.r hD j m (by omega)
  induction k with
  | zero => simp [addPoly, addCompPowG, addIdG]
  | succ k ih =>
    rw [show addCompPowG (Fintype.card Fq) ψ.phiCoeffsG (k + 1) =
        addCompG (Fintype.card Fq) ψ.phiCoeffsG (addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k)
        from rfl,
      addPoly_addCompG _ _ (ψ.r + 1) (k * ψ.r + 1) _ (fun m hm => hD m (by omega)) (hvan k)
        (hvan (k + 1)), ih, Function.iterate_succ_apply']

/-- `φ_a = ∑_k a_k φ_T^{∘k}` as polynomials. -/
theorem phiAPoly_eq_sum_iterate (ψ : DrinfeldData Fq K) (a : Polynomial Fq) :
    phiAPoly ψ a = ∑ k ∈ a.support,
      C (algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k))) *
        (addPoly (Fintype.card Fq) ψ.phiCoeffsG (ψ.r + 1)).comp^[k] X := by
  classical
  have hD : ∀ m, ψ.r < m → ψ.phiCoeffsG m = 0 := fun m hm => phiCoeffsG_eq_zero_of_lt ψ hm
  have hvan : ∀ j m, j * ψ.r + 1 ≤ m → addCompPowG (Fintype.card Fq) ψ.phiCoeffsG j m = 0 :=
    fun j m hm => addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ ψ.r hD j m (by omega)
  rw [phiAPoly, addPoly]
  simp only [Invariant.phiAG, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ a.natDegree := le_natDegree_of_mem_supp k hk
  rw [← addPoly_iterate, ← addPoly_mono _ (by nlinarith : k * ψ.r + 1 ≤ a.natDegree * ψ.r + 1)
    (hvan k), addPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, mul_assoc]

/-- Support of a Frobenius power: if `F` only has monomials `Z^{q^i}` (`q = p^e`), then
`F^{p^k}` only has monomials `Z^{p^{k + e i}}`. -/
theorem coeff_pow_p_ne_zero {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] (e : ℕ)
    (F : PowerSeries L) (hF : ∀ n, PowerSeries.coeff n F ≠ 0 → ∃ i, n = (p ^ e) ^ i) (k n : ℕ)
    (h : PowerSeries.coeff n (F ^ (p ^ k)) ≠ 0) : ∃ i, n = p ^ (k + e * i) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← PowerSeries.map_iterateFrobenius_expand p hp0 F k, PowerSeries.coeff_map,
    PowerSeries.coeff_expand] at h
  split_ifs at h with hd
  · obtain ⟨i, hi⟩ := hF _ (fun h0 => h (by rw [h0, map_zero]))
    refine ⟨i, ?_⟩
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ (pow_pos (Nat.pos_of_ne_zero hp0) _)] at hi
    rw [hi, ← pow_mul, ← pow_add]
  · exact absurd (map_zero _) h

/-- **Projection to a residue class.** If the terms `u k`, `v k` only have monomials
`Z^{p^{k + e i}}`, a relation `∑ u = ∑ v` holds separately on each class `k ≡ j (mod e)`. -/
theorem proj_eq {L : Type*} [Field L] {p e : ℕ} (hp : 2 ≤ p) (N j : ℕ)
    (u v : ℕ → PowerSeries L)
    (hu : ∀ k n, PowerSeries.coeff n (u k) ≠ 0 → ∃ i, n = p ^ (k + e * i))
    (hv : ∀ k n, PowerSeries.coeff n (v k) ≠ 0 → ∃ i, n = p ^ (k + e * i))
    (h : ∑ k ∈ Finset.range N, u k = ∑ k ∈ Finset.range N, v k) :
    ∑ k ∈ Finset.range N, (if k % e = j then u k else 0) =
      ∑ k ∈ Finset.range N, (if k % e = j then v k else 0) := by
  classical
  ext n
  simp only [map_sum, apply_ite (PowerSeries.coeff n), map_zero]
  by_cases hn : ∃ m, n = p ^ m ∧ m % e = j
  · obtain ⟨m, rfl, hm⟩ := hn
    have key : ∀ (w : ℕ → PowerSeries L),
        (∀ k n, PowerSeries.coeff n (w k) ≠ 0 → ∃ i, n = p ^ (k + e * i)) →
        ∑ k ∈ Finset.range N, (if k % e = j then PowerSeries.coeff (p ^ m) (w k) else 0) =
          PowerSeries.coeff (p ^ m) (∑ k ∈ Finset.range N, w k) := by
      intro w hw
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · by_contra h0
        obtain ⟨i, hi⟩ := hw k _ (Ne.symm h0)
        have := Nat.pow_right_injective hp hi
        apply hk
        rw [← hm, this, Nat.add_mul_mod_self_left]
    rw [key u hu, key v hv, h]
  · have key : ∀ (w : ℕ → PowerSeries L),
        (∀ k n, PowerSeries.coeff n (w k) ≠ 0 → ∃ i, n = p ^ (k + e * i)) →
        ∑ k ∈ Finset.range N, (if k % e = j then PowerSeries.coeff n (w k) else 0) = 0 := by
      intro w hw
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · by_contra h0
        obtain ⟨i, hi⟩ := hw k _ h0
        exact hn ⟨k + e * i, hi, by rw [Nat.add_mul_mod_self_left, hk]⟩
      · rfl
    rw [key u hu, key v hv]

/-- Reindexing a residue class `k ≡ j (mod e)` by `k = j + e i`. -/
theorem sum_residue_reindex {M : Type*} [AddCommMonoid M] {e j : ℕ} (he : 0 < e) (hj : j < e)
    (N : ℕ) (T : ℕ → M) :
    ∑ k ∈ Finset.range N, (if k % e = j then T k else 0) =
      ∑ i ∈ Finset.range N, (if j + e * i < N then T (j + e * i) else 0) := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun k _ => k / e) (fun i _ => j + e * i) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    have := Nat.mod_add_div k e
    refine ⟨lt_of_le_of_lt (Nat.div_le_self _ _) hk.1, ?_⟩
    rw [← hk.2]; omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨hi.2, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · intro k hk
    rw [Finset.mem_filter] at hk
    have := Nat.mod_add_div k e
    rw [← hk.2]; omega
  · intro i _
    rw [Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hj, zero_add]
  · intro k hk
    rw [Finset.mem_filter] at hk
    have := Nat.mod_add_div k e
    congr 1
    rw [← hk.2]; omega

/-- A `q`-polynomial relation from a residue class of a `p`-polynomial relation (`p^j`-th roots). -/
theorem pow_aeval_addPoly_root {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    [PerfectRing L p] {e : ℕ} (he : 0 < e) (j : ℕ) (hj : j < e) (N : ℕ) (a : ℕ → L)
    (F : PowerSeries L) :
    (aeval F (addPoly (p ^ e) (fun i => if j + e * i < N then
        (iterateFrobeniusEquiv L p j).symm (a (j + e * i)) else 0) N)) ^ (p ^ j) =
      ∑ k ∈ Finset.range N, (if k % e = j then PowerSeries.C (a k) * F ^ (p ^ k) else 0) := by
  haveI : CharP (PowerSeries L) p :=
    charP_of_injective_algebraMap (algebraMap L (PowerSeries L)).injective p
  rw [sum_residue_reindex he hj]
  simp only [addPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_add, add_comm (e * i)]
    congr 2
    · have := (iterateFrobeniusEquiv L p j).apply_symm_apply (a (j + e * i))
      rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
      simpa [PowerSeries.algebraMap_apply] using this
  · simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

/-- **From `p`-polynomials to `q`-polynomials.** A relation `A(f) = B(g)` with nonzero
`p`-polynomials gives one with nonzero `q`-polynomials (`q = p^e = |𝔽_q|`).
Route: `f(ζZ) = ζ f(Z)` for `ζ ∈ 𝔽_q`, so `A_ζ(f) = B_ζ(g)` with `A_ζ(X) = A(ζX)`; averaging
`∑_{ζ ∈ 𝔽_q^×} ζ^{-p^j} A_ζ` (`FiniteField.sum_pow_units`) keeps the terms `a_i X^{p^i}` with
`i ≡ j (mod e)`; choose `j` with such a term in `A` (then `B` has one too, transcendence of `f`);
the class-`j` parts are `p^j`-th powers of `q`-polynomials (`K` perfect), and Frobenius is
injective on `K⟦Z⟧`. -/
theorem qrel_of_prel [IsAlgClosed K] (φ ψ : DrinfeldData Fq K) (hφ : φ.s = 1)
    (hψ : ψ.s = 1) (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) (N : ℕ) (a b : ℕ → K)
    (ha : ∃ k < N, a k ≠ 0) (hb : ∃ k < N, b k ≠ 0)
    (hrel : ∑ k ∈ Finset.range N, PowerSeries.C (a k) *
          PowerSeries.rescale c (expSeries φ) ^ (ringChar Fq ^ k) =
        ∑ k ∈ Finset.range N, PowerSeries.C (b k) *
          PowerSeries.rescale d (expSeries ψ) ^ (ringChar Fq ^ k)) :
    ∃ (M : ℕ) (a' b' : ℕ → K), (∃ k < M, a' k ≠ 0) ∧ (∃ k < M, b' k ≠ 0) ∧
      aeval (PowerSeries.rescale c (expSeries φ)) (addPoly (Fintype.card Fq) a' M) =
        aeval (PowerSeries.rescale d (expSeries ψ)) (addPoly (Fintype.card Fq) b' M) := by
  classical
  haveI : CharP K (ringChar Fq) := charP_K
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨e', hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  haveI : CharP (PowerSeries K) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective (ringChar Fq)
  set p := ringChar Fq with hpdef
  set e : ℕ := (e' : ℕ) with hedef
  have he : 0 < e := e'.pos
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  set f := PowerSeries.rescale c (expSeries φ) with hfdef
  set g := PowerSeries.rescale d (expSeries ψ) with hgdef
  have hsupp : ∀ (χ : DrinfeldData Fq K) (c' : K) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.rescale c' (expSeries χ)) ≠ 0 → ∃ i, n = (p ^ e) ^ i := by
    intro χ c' n hn
    by_contra hne
    push_neg at hne
    apply hn
    rw [PowerSeries.coeff_rescale, expSeries_eq_addSeries,
      coeff_addSeries_of_ne _ (fun k => by rw [hq]; exact hne k), mul_zero]
  have hterm : ∀ (F : PowerSeries K) (x : ℕ → K),
      (∀ n, PowerSeries.coeff n F ≠ 0 → ∃ i, n = (p ^ e) ^ i) →
      ∀ k n, PowerSeries.coeff n (PowerSeries.C (x k) * F ^ (p ^ k)) ≠ 0 →
        ∃ i, n = p ^ (k + e * i) := by
    intro F x hF k n hn
    rw [PowerSeries.coeff_C_mul] at hn
    exact coeff_pow_p_ne_zero e F hF k n (right_ne_zero_of_mul hn)
  obtain ⟨k₀, hk₀, hak₀⟩ := ha
  set j := k₀ % e with hj
  have hje : j < e := Nat.mod_lt _ he
  have hproj := proj_eq hp.two_le N j _ _ (hterm f a (hsupp φ c)) (hterm g b (hsupp ψ d)) hrel
  set a' : ℕ → K := fun i => if j + e * i < N then
    (iterateFrobeniusEquiv K p j).symm (a (j + e * i)) else 0 with ha'def
  set b' : ℕ → K := fun i => if j + e * i < N then
    (iterateFrobeniusEquiv K p j).symm (b (j + e * i)) else 0 with hb'def
  have hA := pow_aeval_addPoly_root he j hje N a f
  have hB := pow_aeval_addPoly_root he j hje N b g
  have hrel' : aeval f (addPoly (p ^ e) a' N) = aeval g (addPoly (p ^ e) b' N) := by
    apply iterateFrobenius_inj (PowerSeries K) p j
    rw [iterateFrobenius_def, iterateFrobenius_def, hA, hB, hproj]
  have hi₀ : k₀ / e < N := lt_of_le_of_lt (Nat.div_le_self _ _) hk₀
  have hjk : j + e * (k₀ / e) = k₀ := Nat.mod_add_div k₀ e
  have ha'0 : a' (k₀ / e) ≠ 0 := by
    simp only [ha'def, hjk, if_pos hk₀]
    exact (map_ne_zero_iff _ (iterateFrobeniusEquiv K p j).symm.injective).mpr hak₀
  rw [← hq] at hrel'
  refine ⟨N, a', b', ⟨_, hi₀, ha'0⟩, ?_, hrel'⟩
  by_contra hall
  push_neg at hall
  have hB0 : addPoly (Fintype.card Fq) b' N = 0 := Finset.sum_eq_zero fun k hk => by
    rw [hall k (Finset.mem_range.mp hk), C_0, zero_mul]
  rw [hB0, map_zero] at hrel'
  have h0f : PowerSeries.constantCoeff f = 0 := by
    rw [hfdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expSeries, mul_zero]
  have h1f : PowerSeries.coeff 1 f ≠ 0 := by
    rw [hfdef, PowerSeries.coeff_rescale, coeff_one_expSeries]; simpa using hc
  have h0 := eq_zero_of_aeval_eq_zero h0f h1f hrel'
  have hcf := congrArg (fun P : K[X] => P.coeff (Fintype.card Fq ^ (k₀ / e))) h0
  simp only [addPoly_eq_qpoly, TwistedDiv.coeff_qpoly_pow hq2, if_pos hi₀, coeff_zero] at hcf
  exact ha'0 hcf

/-- **The left ideal argument.** If `A(f) = B(g)` for nonzero `q`-polynomials, then some
`ψ_a(g)`, `a ≠ 0`, is a `q`-polynomial in `f`.
Route: the `B` with `B(g) = A(f)` for some `A` form a left ideal `I` of `K{τ}` (`τ = Z^q`),
stable under `B ↦ B ∘ ψ_T` (`ψ_T(g) = g(θZ)`). Take `B₀ ∈ I ∖ 0` of minimal degree `n`. Right
division (`B = C ∘ B₀ + R`, `deg R < n`, `R ∈ I`) gives `I = K{τ} B₀` and `B₀ ∘ ψ_T = C ∘ B₀`.
`B₀` is separable: otherwise `B₀ = τ B₁`, the `Z`-coefficient of `A₀(f) = B₁(g)^q` vanishes, so
`A₀ = τ A₁` and `A₁(f) = B₁(g)` (Frobenius injective), contradicting minimality. So
`Λ = ker B₀ ⊆ K` has `q^n` elements, is an `𝔽_q`-subspace and is `ψ_T`-stable; the
characteristic polynomial `a ∈ 𝔽_q[T]` of `ψ_T|Λ` gives `ψ_a(Λ) = 0`, and right division
`ψ_a = B̂ ∘ B₀ + R` with `R` vanishing on `Λ`, `deg R < q^n`, gives `R = 0`. Hence
`ψ_a ∈ I`. -/
theorem exists_phiA_relation [IsAlgClosed K] (φ ψ : DrinfeldData Fq K) (hφ : φ.s = 1)
    (hψ : ψ.s = 1) (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) (M : ℕ) (a b : ℕ → K)
    (ha : ∃ k < M, a k ≠ 0) (hb : ∃ k < M, b k ≠ 0)
    (hrel : aeval (PowerSeries.rescale c (expSeries φ)) (addPoly (Fintype.card Fq) a M) =
        aeval (PowerSeries.rescale d (expSeries ψ)) (addPoly (Fintype.card Fq) b M)) :
    ∃ (a : Polynomial Fq) (M' : ℕ) (e : ℕ → K), a ≠ 0 ∧
      aeval (PowerSeries.rescale c (expSeries φ)) (addPoly (Fintype.card Fq) e M') =
        aeval (PowerSeries.rescale d (expSeries ψ)) (phiAPoly ψ a) := by
  classical
  haveI : CharP K (ringChar Fq) := charP_K
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨e', hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  haveI : CharP (PowerSeries K) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective (ringChar Fq)
  set p := ringChar Fq with hpdef
  set q := Fintype.card Fq with hqdef
  have he : 0 < (e' : ℕ) := e'.pos
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set f := PowerSeries.rescale c (expSeries φ) with hfdef
  set g := PowerSeries.rescale d (expSeries ψ) with hgdef
  set Φ := addPoly q φ.phiCoeffsG (φ.r + 1) with hΦdef
  set Ψ := addPoly q ψ.phiCoeffsG (ψ.r + 1) with hΨdef
  have hΦ : aeval f Φ = PowerSeries.rescale (theta Fq K) f := by
    rw [hfdef, aeval_rescale_D2, aeval_expSeries_T φ hφ, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale, mul_comm]
  have hΨ : aeval g Ψ = PowerSeries.rescale (theta Fq K) g := by
    rw [hgdef, aeval_rescale_D2, aeval_expSeries_T ψ hψ, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale, mul_comm]
  have hΦq : TwistedDiv.IsQPoly q Φ := TwistedDiv.isQPoly_qpoly _ _
  have hΨq : TwistedDiv.IsQPoly q Ψ := TwistedDiv.isQPoly_qpoly _ _
  have h0f : PowerSeries.constantCoeff f = 0 := by
    rw [hfdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expSeries, mul_zero]
  have h0g : PowerSeries.constantCoeff g = 0 := by
    rw [hgdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expSeries, mul_zero]
  have h1f : PowerSeries.coeff 1 f ≠ 0 := by
    rw [hfdef, PowerSeries.coeff_rescale, coeff_one_expSeries]; simpa using hc
  -- the left ideal `I` of relations
  let S : K[X] → Prop := fun B =>
    TwistedDiv.IsQPoly q B ∧ ∃ A : K[X], TwistedDiv.IsQPoly q A ∧ aeval f A = aeval g B
  have hSsub : ∀ B₁ B₂, S B₁ → S B₂ → S (B₁ - B₂) := by
    rintro B₁ B₂ ⟨h1, A₁, hA₁, e₁⟩ ⟨h2, A₂, hA₂, e₂⟩
    exact ⟨h1.sub h2, A₁ - A₂, hA₁.sub hA₂, by rw [map_sub, map_sub, e₁, e₂]⟩
  have hScomp : ∀ Cq B, TwistedDiv.IsQPoly q Cq → S B → S (Cq.comp B) := by
    rintro Cq B hC ⟨hB, A, hA, eA⟩
    exact ⟨hC.comp p hB he hq, Cq.comp A, hC.comp p hA he hq, by
      rw [aeval_comp, aeval_comp, eA]⟩
  have hSΨ : ∀ B, S B → S (B.comp Ψ) := by
    rintro B ⟨hB, A, hA, eA⟩
    refine ⟨hB.comp p hΨq he hq, A.comp Φ, hA.comp p hΦq he hq, ?_⟩
    rw [aeval_comp, aeval_comp, hΦ, hΨ, aeval_rescale_D2 A (theta Fq K) f,
      aeval_rescale_D2 B (theta Fq K) g, eA]
  have hBne : addPoly q b M ≠ 0 := by
    obtain ⟨k, hk, hbk⟩ := hb
    intro h0
    have := congrArg (fun P : K[X] => P.coeff (q ^ k)) h0
    simp only [addPoly_eq_qpoly, TwistedDiv.coeff_qpoly_pow hq2, if_pos hk, coeff_zero] at this
    exact hbk this
  have hS0 : S (addPoly q b M) :=
    ⟨TwistedDiv.isQPoly_qpoly _ _, addPoly q a M, TwistedDiv.isQPoly_qpoly _ _, hrel⟩
  -- a generator of minimal degree
  have hex : ∃ n, ∃ B, S B ∧ B ≠ 0 ∧ B.natDegree = n := ⟨_, _, hS0, hBne, rfl⟩
  obtain ⟨B₀, hSB₀, hB₀0, hB₀n⟩ := Nat.find_spec hex
  have hmin : ∀ B, S B → B.natDegree < B₀.natDegree → B = 0 := by
    intro B hB hlt
    by_contra hne
    have := Nat.find_min' hex ⟨B, hB, hne, rfl⟩
    omega
  obtain ⟨hB₀q, A₀, hA₀q, hA₀⟩ := hSB₀
  -- `B₀` is separable
  have hsep1 : B₀.coeff 1 ≠ 0 := by
    intro h1
    obtain ⟨B₁, hB₁q, hB₁⟩ := hB₀q.exists_root p he hq h1
    have hcoeffA : A₀.coeff 1 = 0 := by
      have h := congrArg (PowerSeries.coeff 1) hA₀
      rw [coeff_aeval_of_dvd A₀ (hA₀q.coeff_zero (by omega)) f 1 le_rfl
        (by simpa using PowerSeries.X_dvd_iff.mpr h0f)] at h
      obtain ⟨B₂, hB₂⟩ := Polynomial.X_dvd_iff.mpr (hB₁q.coeff_zero (by omega))
      obtain ⟨g', hg'⟩ := PowerSeries.X_dvd_iff.mpr h0g
      rw [hB₁, map_pow, hB₂, map_mul, aeval_X, hg', mul_assoc, mul_pow,
        PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right h1f
    obtain ⟨A₁, hA₁q, hA₁⟩ := hA₀q.exists_root p he hq hcoeffA
    have hrel1 : aeval f A₁ = aeval g B₁ := by
      have h := hA₀
      rw [hA₁, hB₁, map_pow, map_pow, hq] at h
      apply iterateFrobenius_inj (PowerSeries K) p e'
      rw [iterateFrobenius_def, iterateFrobenius_def]
      exact h
    have hB₁0 : B₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hB₁
      exact hB₀0 hB₁
    have hlt : B₁.natDegree < B₀.natDegree := by
      rw [hB₁, natDegree_pow]
      have := hB₁q.natDegree_pos (by omega) hB₁0
      nlinarith
    exact hB₁0 (hmin B₁ ⟨hB₁q, A₁, hA₁q, hrel1⟩ hlt)
  have hB₀sep : B₀.Separable := hB₀q.separable p he hq hsep1
  have hSB₀ : S B₀ := ⟨hB₀q, A₀, hA₀q, hA₀⟩
  -- `B₀ ∘ ψ_T = C ∘ B₀`
  obtain ⟨Cq, R, hCq, hRq, hdiv, hRd⟩ :=
    hB₀q.exists_rightDiv p he hq hB₀0 (hB₀q.comp p hΨq he hq)
  have hR0 : R = 0 := by
    refine hmin R ?_ hRd
    have : R = B₀.comp Ψ - Cq.comp B₀ := by rw [hdiv]; ring
    rw [this]
    exact hSsub _ _ (hSΨ _ hSB₀) (hScomp _ _ hCq hSB₀)
  rw [hR0, add_zero] at hdiv
  -- some `ψ_α`, `α ≠ 0`, kills `ker B₀`
  letI : Algebra Fq K := ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  obtain ⟨α, hα0, hαΛ⟩ := TwistedDiv.exists_annihilating p Fq rfl he hq hB₀q hB₀0 hΨq hCq hdiv
  have hψα : ∀ x, B₀.eval x = 0 → (phiAPoly ψ α).eval x = 0 := by
    intro x hx
    rw [phiAPoly_eq_sum_iterate, eval_finsetSum, ← hαΛ x hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, iterate_comp_eval, eval_X]
    rfl
  -- right division of `ψ_α` by `B₀` is exact
  have hψq : TwistedDiv.IsQPoly q (phiAPoly ψ α) := TwistedDiv.isQPoly_qpoly _ _
  obtain ⟨Ĉ, R', hĈ, hR'q, hdiv', hR'd⟩ := hB₀q.exists_rightDiv p he hq hB₀0 hψq
  have hR'0 : R' = 0 := by
    refine TwistedDiv.eq_zero_of_eval_roots hB₀sep (fun x hx => ?_) hR'd
    have h := congrArg (eval x) hdiv'
    rw [eval_add, eval_comp, hx, hĈ.eval_zero (by omega), zero_add, hψα x hx] at h
    exact h.symm
  rw [hR'0, add_zero] at hdiv'
  have hE : TwistedDiv.IsQPoly q (Ĉ.comp A₀) := hĈ.comp p hA₀q he hq
  refine ⟨α, (Ĉ.comp A₀).natDegree + 1, fun i => (Ĉ.comp A₀).coeff (q ^ i), hα0, ?_⟩
  rw [addPoly_eq_qpoly, ← hE.eq_qpoly hq2 (Nat.lt_succ_self _), hdiv', aeval_comp, aeval_comp,
    hA₀]

/-- Coefficients of an additive polynomial at `Q`-powers. -/
theorem coeff_addPoly_pow {Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → K) (N k : ℕ) :
    (addPoly Q c N).coeff (Q ^ k) = if k < N then c k else 0 := by
  classical
  rw [addPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have : ∀ m, (Q ^ k = Q ^ m) ↔ (m = k) := fun m =>
    ⟨fun h => (Nat.pow_right_injective hQ h).symm, fun h => h ▸ rfl⟩
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]

/-- A composite of finitely supported additive sequences is finitely supported. -/
theorem addCompG_eq_zero_of_le (Q : ℕ) (hQ : 0 < Q) (d A : ℕ → K) (M N : ℕ)
    (hd : ∀ m, M ≤ m → d m = 0) (hA : ∀ m, N ≤ m → A m = 0) (n : ℕ) (hn : M + N ≤ n + 1) :
    addCompG Q d A n = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hiM : M ≤ i
  · rw [hd i hiM, zero_mul]
  · rw [hA (n - i) (by omega), zero_pow (pow_ne_zero _ hQ.ne'), mul_zero]

/-- **A `q`-polynomial carrying `e_φ(cZ)` to `e_ψ(λZ)` is a morphism.** Both `Q ∘ φ_T` and
`ψ_T ∘ Q` send `f = e_φ(cZ)` to `e_ψ(λθZ)`, so they agree (transcendence of `f`); the
coefficients of `Q` intertwine `φ_T` and `ψ_T` (`addPoly_addCompG`). -/
theorem isMorphG_of_addPoly (φ ψ : DrinfeldData Fq K) (hφ : φ.s = 1) (hψ : ψ.s = 1)
    (c lam : K) (hc : c ≠ 0) (hlam : lam ≠ 0) (M : ℕ) (e : ℕ → K)
    (hrel : aeval (PowerSeries.rescale c (expSeries φ)) (addPoly (Fintype.card Fq) e M) =
      PowerSeries.rescale lam (expSeries ψ)) :
    ∃ b : ℕ → K, b ≠ 0 ∧ IsMorphG φ ψ b := by
  classical
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  set q := Fintype.card Fq with hqdef
  set f := PowerSeries.rescale c (expSeries φ) with hfdef
  set b : ℕ → K := fun i => if i < M then e i else 0 with hbdef
  have hb : ∀ m, M ≤ m → b m = 0 := fun m hm => by simp [hbdef]; omega
  have hbM : addPoly q b M = addPoly q e M :=
    Finset.sum_congr rfl fun m hm => by simp [hbdef, Finset.mem_range.mp hm]
  have h0f : PowerSeries.constantCoeff f = 0 := by
    rw [hfdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expSeries, mul_zero]
  have h1f : PowerSeries.coeff 1 f ≠ 0 := by
    rw [hfdef, PowerSeries.coeff_rescale, coeff_one_expSeries]; simpa using hc
  set Φ := addPoly q φ.phiCoeffsG (φ.r + 1) with hΦdef
  set Ψ := addPoly q ψ.phiCoeffsG (ψ.r + 1) with hΨdef
  have hΦ : aeval f Φ = PowerSeries.rescale (theta Fq K) f := by
    rw [hfdef, aeval_rescale_D2, aeval_expSeries_T φ hφ, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale, mul_comm]
  have hcomp : aeval f ((addPoly q b M).comp Φ - Ψ.comp (addPoly q b M)) = 0 := by
    rw [map_sub, Polynomial.aeval_comp, Polynomial.aeval_comp, hΦ, hbM, aeval_rescale_D2, hrel,
      aeval_rescale_D2, aeval_expSeries_T ψ hψ, PowerSeries.rescale_rescale,
      PowerSeries.rescale_rescale, mul_comm, sub_self]
  have hcomp' := sub_eq_zero.mp (eq_zero_of_aeval_eq_zero h0f h1f hcomp)
  have hφv : ∀ m, φ.r + 1 ≤ m → φ.phiCoeffsG m = 0 :=
    fun m hm => phiCoeffsG_eq_zero_of_lt φ (by omega)
  have hψv : ∀ m, ψ.r + 1 ≤ m → ψ.phiCoeffsG m = 0 :=
    fun m hm => phiCoeffsG_eq_zero_of_lt ψ (by omega)
  set N' := M + φ.r + ψ.r + 2 with hN'
  have hv1 : ∀ m, N' ≤ m → addCompG q b φ.phiCoeffsG m = 0 := fun m hm =>
    addCompG_eq_zero_of_le q (by omega) b _ M (φ.r + 1) hb hφv m (by omega)
  have hv2 : ∀ m, N' ≤ m → addCompG q ψ.phiCoeffsG b m = 0 := fun m hm =>
    addCompG_eq_zero_of_le q (by omega) _ b (ψ.r + 1) M hψv hb m (by omega)
  rw [hΦdef, hΨdef, ← addPoly_addCompG b _ M (φ.r + 1) N' hb hφv hv1,
    ← addPoly_addCompG _ b (ψ.r + 1) M N' hψv hb hv2] at hcomp'
  refine ⟨b, ?_, hφ, hψ, ⟨M, fun i hi => hb i hi.le⟩, funext fun m => ?_⟩
  · intro hb0
    have h1 := congrArg (PowerSeries.coeff 1) hrel
    rw [← hbM, hb0] at h1
    have h0 : addPoly q (0 : ℕ → K) M = 0 := by
      unfold addPoly; simp
    rw [h0, map_zero, map_zero, PowerSeries.coeff_rescale, coeff_one_expSeries, pow_one,
      mul_one] at h1
    exact hlam h1.symm
  · by_cases hm : m < N'
    · have := congrArg (fun P : K[X] => P.coeff (Fintype.card Fq ^ m)) hcomp'
      rwa [coeff_addPoly_pow hq2, coeff_addPoly_pow hq2, if_pos hm, if_pos hm] at this
    · rw [hv1 m (by omega), hv2 m (by omega)]


end StepB

end InvIsogAux

end

end WeakZilberPink
