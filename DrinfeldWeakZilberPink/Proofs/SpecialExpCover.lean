module

public import DrinfeldWeakZilberPink.Proofs.AL
public import DrinfeldWeakZilberPink.Proofs.ReverseIsogeny

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Cover data for `H_L ⊆ e_G(S_L)` (task S6, `exists_cover_data`)

Helper file of `Proofs/SpecialExp.lean` (`opus-wz-cov`). Manuscript: proof of `lem:structure`(b).

`specialSet_subset_image_of` reduces `H_L ⊆ e_G(S_L)` to data `z, w, r, N` over
`B = K⟦t_1..t_d⟧`. We take `d = dim L`, `N_i = m_i` and

* `z = e_G(x(t))` the generic point of `SpecialGeneric` (`genE`), so genericity is
  `SpecialGeneric.specialIdeal_eq_ker`;
* `w_j = e_{ψ_λ}(ν(x(t))_k / D_λ)` for the `j`-th free coordinate `k = freeIdx R j` (the non-pivot
  coordinates of `SpecialStructureAux2.Jset`), `λ` its class, `D_λ` a common denominator;
* `r_i = ρ_i(∑_j [D_λ γ_{ij} / a_i(θ)](W_j))`, where `ν_i = ∑_j γ_{ij} ν_{k_j}` on `S_L`
  (`exists_free_comb`, pivot relations) and `ρ_i, a_i` come from the reverse isogeny identity
  `ReverseIsogeny.exists_reverse_pow`.

Then `z_i^{m_i} = r_i(w)` formally, `w_j` is integral over `K[z]` since `[D_λ](w_j) = π_k(z_k)`
(`exists_pi_poly`), and for the cover we evaluate at a point `t = c` solving
`e_{ψ_λ}(ν(x(c))_{k_j} / D_λ) = ω_j` (`expVal_surjective`, `exists_rightInv`). Evaluation is the
Taylor map, a ring homomorphism on entire series (`shiftSeries_aeval`), and the series involved
are sums of monomial substitutions (`addSubst_linPow`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

namespace SpecialExp

/-! ### Monomial substitutions into additive series -/

section Monomial

variable {K : Type*} [NormedField K] {N : ℕ}

/-- `(b X_i^e)^{Q^m} = b^{Q^m} X_i^{e Q^m}`, coefficientwise. -/
theorem coeff_pow_monomial (b : K) (i : Fin N) (e m : ℕ) (μ : Fin N →₀ ℕ) :
    MvPowerSeries.coeff μ ((MvPowerSeries.C b * MvPowerSeries.X i ^ e) ^ m) =
      if μ = Finsupp.single i (e * m) then b ^ m else 0 := by
  classical
  rw [mul_pow, ← map_pow, ← pow_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
  split_ifs <;> simp

theorem coeff_addSubst_monomial (Q : ℕ) (hQ : 2 ≤ Q) (c : ℕ → K) (i : Fin N) (b : K) {e : ℕ}
    (he : 0 < e) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single i (e * Q ^ k))
        (DenisAxSchanuel.addSubst Q c (MvPowerSeries.C b * MvPowerSeries.X i ^ e)) =
      c k * b ^ (Q ^ k) := by
  classical
  have hinj : Function.Injective (fun k : ℕ => e * Q ^ k) := fun a a' h =>
    Nat.pow_right_injective hQ (Nat.eq_of_mul_eq_mul_left he h)
  change ∑ m ∈ Finset.range ((Finsupp.single i (e * Q ^ k)).degree + 1),
    c m * MvPowerSeries.coeff _ ((MvPowerSeries.C b * MvPowerSeries.X i ^ e) ^ (Q ^ m)) = _
  simp only [coeff_pow_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hm
    rw [if_neg, mul_zero]
    intro h
    exact hm (hinj (Finsupp.single_injective i h).symm)
  · intro hk
    exfalso
    apply hk
    rw [Finset.mem_range, Finsupp.degree_single]
    have h1 := Nat.lt_pow_self (n := k) (by omega : 1 < Q)
    have h2 : Q ^ k ≤ e * Q ^ k := Nat.le_mul_of_pos_left _ he
    omega

theorem coeff_addSubst_monomial_of_not (Q : ℕ) (c : ℕ → K) (i : Fin N) (b : K) (e : ℕ)
    (μ : Fin N →₀ ℕ) (h : ¬ ∃ k, μ = Finsupp.single i (e * Q ^ k)) :
    MvPowerSeries.coeff μ
        (DenisAxSchanuel.addSubst Q c (MvPowerSeries.C b * MvPowerSeries.X i ^ e)) = 0 := by
  classical
  change ∑ m ∈ Finset.range (μ.degree + 1),
    c m * MvPowerSeries.coeff _ ((MvPowerSeries.C b * MvPowerSeries.X i ^ e) ^ (Q ^ m)) = _
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_pow_monomial, if_neg, mul_zero]
  intro h'
  exact h ⟨m, h'⟩

theorem isRestricted_addSubst_monomial (Q : ℕ) (hQ : 2 ≤ Q) (c : ℕ → K) (i : Fin N) (b : K)
    {e : ℕ} (he : 0 < e) (ρ : Fin N → ℝ) (z : K) (hz : ‖b‖ * |ρ i| ^ e ≤ ‖z‖)
    (hs : Summable fun m => c m * z ^ (Q ^ m)) :
    MvPowerSeries.IsRestricted ρ
      (DenisAxSchanuel.addSubst Q c (MvPowerSeries.C b * MvPowerSeries.X i ^ e)) := by
  classical
  rw [← MvPowerSeries.isRestricted_abs_iff, MvPowerSeries.IsRestricted, Metric.tendsto_nhds]
  intro ε hε
  have hfin := Metric.tendsto_nhds.1 hs.tendsto_cofinite_zero ε hε
  rw [Filter.eventually_cofinite] at hfin ⊢
  refine (hfin.image (fun k => Finsupp.single i (e * Q ^ k))).subset ?_
  intro t ht'
  simp only [Set.mem_setOf_eq] at ht'
  by_cases h : ∃ k, t = Finsupp.single i (e * Q ^ k)
  · obtain ⟨k, rfl⟩ := h
    refine ⟨k, ?_, rfl⟩
    simp only [Set.mem_setOf_eq]
    intro hk
    apply ht'
    rw [coeff_addSubst_monomial Q hQ c i b he k, Finsupp.prod_single_index (by simp)]
    rw [dist_zero_right, norm_mul, norm_pow] at hk
    have hpow : ‖b‖ ^ Q ^ k * |ρ i| ^ (e * Q ^ k) = (‖b‖ * |ρ i| ^ e) ^ Q ^ k := by
      rw [mul_pow, ← pow_mul]
    rw [Real.dist_eq, sub_zero, Pi.abs_apply, abs_of_nonneg (by positivity), norm_mul, norm_pow,
      mul_assoc, hpow]
    calc ‖c k‖ * (‖b‖ * |ρ i| ^ e) ^ Q ^ k ≤ ‖c k‖ * ‖z‖ ^ Q ^ k := by
          gcongr
      _ < ε := hk
  · exfalso
    apply ht'
    rw [coeff_addSubst_monomial_of_not Q c i b e t h]
    simp [hε]

/-- The value of `e(b X_i^e)` at `y` is `e(b y_i^e)`. -/
theorem cc_shiftSeries_addSubst_monomial (Q : ℕ) (hQ : 2 ≤ Q) (c : ℕ → K) (i : Fin N) (b : K)
    {e : ℕ} (he : 0 < e) (y : Fin N → K) :
    MvPowerSeries.constantCoeff (shiftSeries y
        (DenisAxSchanuel.addSubst Q c (MvPowerSeries.C b * MvPowerSeries.X i ^ e))) =
      addConst Q c (b * y i ^ e) := by
  classical
  set F := DenisAxSchanuel.addSubst Q c (MvPowerSeries.C b * MvPowerSeries.X i ^ e)
  have hg : Function.Injective (fun k : ℕ => Finsupp.single i (e * Q ^ k)) := fun k k' h =>
    Nat.pow_right_injective hQ (Nat.eq_of_mul_eq_mul_left he (Finsupp.single_injective i h))
  change ∑' m : Fin N →₀ ℕ, MvPowerSeries.coeff m F *
      ∏ j, (((m j).choose ((0 : Fin N →₀ ℕ) j) : ℕ) : K) * y j ^ (m j - (0 : Fin N →₀ ℕ) j) = _
  have hsupp : Function.support (fun m : Fin N →₀ ℕ => MvPowerSeries.coeff m F *
      ∏ j, (((m j).choose ((0 : Fin N →₀ ℕ) j) : ℕ) : K) * y j ^ (m j - (0 : Fin N →₀ ℕ) j)) ⊆
      Set.range (fun k : ℕ => Finsupp.single i (e * Q ^ k)) := by
    intro m hm
    by_contra h
    apply hm
    have h' : ¬ ∃ k, m = Finsupp.single i (e * Q ^ k) := fun ⟨k, hk⟩ => h ⟨k, hk.symm⟩
    simp only [F, coeff_addSubst_monomial_of_not Q c i b e m h', zero_mul]
  rw [← hg.tsum_eq hsupp]
  unfold addConst
  refine tsum_congr fun k => ?_
  simp only [F, coeff_addSubst_monomial Q hQ c i b he k]
  rw [Finset.prod_eq_single i]
  · simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, Nat.choose_zero_right,
      Nat.cast_one, one_mul, Nat.sub_zero]
    rw [mul_pow, ← pow_mul, mul_comm e, mul_assoc]
  · intro j _ hj
    simp [Finsupp.single_apply, Ne.symm hj]
  · simp

end Monomial

/-! ### Evaluation of additive series in a linear form -/

section LinPow

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K]

/-- The value of a polynomial expression in entire series is the expression in the values. -/
theorem cc_shift_aeval {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ} {ι : Type*} (c : Fin d → K) (y : ι → MvPowerSeries (Fin d) K)
    (hy : ∀ j, IsEntireSer (y j)) (P : MvPolynomial ι K) :
    MvPowerSeries.constantCoeff (shiftSeries c (MvPolynomial.aeval y P)) =
      MvPolynomial.aeval (fun j => MvPowerSeries.constantCoeff (shiftSeries c (y j))) P := by
  rw [shiftSeries_aeval _ _ hy, ALProof.constantCoeff_aeval]

/-- `e(b (∑_j γ_j t_j)^e)` (`e` a power of `p`, `e` entire) is entire, with value
`e(b (∑_j γ_j c_j)^e)` at `c`. -/
theorem addSubst_linPow (Q : ℕ) (hQ : ∃ s, Q = ringChar Fq ^ s) (hQ2 : 2 ≤ Q) (a : ℕ → K)
    (ha : ∀ z : K, Summable fun m => a m * z ^ (Q ^ m)) (b : K) {d : ℕ} (γ : Fin d → K) {e : ℕ}
    (he : ∃ s, e = ringChar Fq ^ s) :
    IsEntireSer (DenisAxSchanuel.addSubst Q a (MvPowerSeries.C b *
        (∑ j, MvPowerSeries.C (γ j) * MvPowerSeries.X j) ^ e)) ∧
    ∀ c : Fin d → K, MvPowerSeries.constantCoeff (shiftSeries c (DenisAxSchanuel.addSubst Q a
        (MvPowerSeries.C b * (∑ j, MvPowerSeries.C (γ j) * MvPowerSeries.X j) ^ e))) =
      addConst Q a (b * (∑ j, γ j * c j) ^ e) := by
  classical
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI := charP_K (Fq := Fq) (K := K)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  haveI : CharP (MvPowerSeries (Fin d) K) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap K (MvPowerSeries (Fin d) K)).injective _
  obtain ⟨s, rfl⟩ := he
  have hepos : 0 < ringChar Fq ^ s := pow_pos (Fact.out : (ringChar Fq).Prime).pos s
  have hexp : MvPowerSeries.C b * (∑ j, MvPowerSeries.C (γ j) * MvPowerSeries.X j) ^
      ringChar Fq ^ s = ∑ j, MvPowerSeries.C (b * γ j ^ ringChar Fq ^ s) *
        (MvPowerSeries.X j : MvPowerSeries (Fin d) K) ^ ringChar Fq ^ s := by
    rw [sum_pow_char_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, map_mul, mul_assoc]
  rw [hexp, addSubst_sum (ringChar Fq) hQ]
  set g : Fin d → MvPowerSeries (Fin d) K := fun j => DenisAxSchanuel.addSubst Q a
    (MvPowerSeries.C (b * γ j ^ ringChar Fq ^ s) * MvPowerSeries.X j ^ ringChar Fq ^ s) with hg
  have hent : ∀ j, IsEntireSer (g j) := by
    intro j ρ
    have h1' : (1 : ℝ) < (Fintype.card Fq : ℝ) := by exact_mod_cast Fintype.one_lt_card
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
      (‖b * γ j ^ ringChar Fq ^ s‖ * |ρ j| ^ ringChar Fq ^ s) h1'
    exact isRestricted_addSubst_monomial Q hQ2 a j _ hepos ρ (theta Fq K ^ M)
      (by rw [norm_pow, CinfField.norm_theta (Fq := Fq)]; exact hM.le) (ha _)
  have hsum : ∑ j, g j = MvPolynomial.aeval g (∑ j, (MvPolynomial.X j : MvPolynomial (Fin d) K)) := by
    simp
  refine ⟨?_, fun c => ?_⟩
  · rw [hsum]
    exact isEntireSer_aeval g hent _
  · rw [hsum, cc_shift_aeval c g hent]
    simp only [map_sum, MvPolynomial.aeval_X, hg,
      cc_shiftSeries_addSubst_monomial Q hQ2 a _ _ hepos c]
    let eH : K →+ K := AddMonoidHom.mk' (addConst Q a)
      (fun x y => DrinfeldData.addConst_add (Fq := Fq) hQ (ha x) (ha y))
    rw [sum_pow_char_pow, Finset.mul_sum]
    change _ = eH _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = addConst Q a _
    congr 1
    ring

end LinPow

/-! ### The data -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {G : ProdModule Fq Kb}

open SpecialGeneric LieSetProof

/-- The `j`-th free (non-pivot) coordinate. -/
def freeIdx (R : G.RelSys) (j : Fin R.dim) : Fin G.n :=
  (((Jset R).equivFinOfCardEq (card_Jset R)).symm j : Fin G.n)

theorem freeIdx_mem (R : G.RelSys) (j : Fin R.dim) : freeIdx R j ∈ Jset R :=
  (((Jset R).equivFinOfCardEq (card_Jset R)).symm j).2

theorem exists_freeIdx_eq (R : G.RelSys) {k : Fin G.n} (hk : k ∈ Jset R) :
    ∃ j, freeIdx R j = k :=
  ⟨(Jset R).equivFinOfCardEq (card_Jset R) ⟨k, hk⟩, by simp [freeIdx]⟩

theorem freeIdx_injective (R : G.RelSys) : Function.Injective (freeIdx R) := fun j j' h =>
  ((Jset R).equivFinOfCardEq (card_Jset R)).symm.injective (Subtype.ext h)

theorem sum_freeIdx (R : G.RelSys) {M : Type*} [AddCommMonoid M] (F : Fin G.n → M) :
    ∑ j, F (freeIdx R j) = ∑ k ∈ Jset R, F k := by
  rw [← Finset.sum_coe_sort (Jset R)]
  exact Fintype.sum_equiv ((Jset R).equivFinOfCardEq (card_Jset R)).symm _ _ (fun _ => rfl)

/-- **`ν_i` in terms of the free coordinates** (pivot relations): on `S_L`,
`ν_i = ∑_j γ_{ij} ν_{k_j}` with `γ_{ij} ∈ E_λ` and `γ_{ij} = 0` unless `k_j` is in the class of
`i`. -/
theorem exists_free_comb (R : G.RelSys) (i : Fin G.n) : ∃ γ : Fin R.dim → Kb,
    (∀ j, γ j ≠ 0 → G.cd.cls (freeIdx R j) = G.cd.cls i) ∧ (∀ j, γ j ∈ G.E (G.cd.cls i)) ∧
    ∀ {A : Type u} [CommRing A] [Algebra Kb A] (x : Fin G.n → A), R.Sat x →
      G.nu x i = ∑ j, algebraMap Kb A (γ j) * G.nu x (freeIdx R j) := by
  classical
  by_cases hi : i ∈ Jset R
  · obtain ⟨j0, hj0⟩ := exists_freeIdx_eq R hi
    refine ⟨fun j => if j = j0 then 1 else 0, fun j hj => ?_, fun j => ?_, fun x _ => ?_⟩
    · have : j = j0 := by by_contra h; simp [h] at hj
      rw [this, hj0]
    · show (if j = j0 then (1 : Kb) else 0) ∈ _
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · simp [hj0]
  -- `i` is a pivot
  set lam := G.cd.cls i
  have hpiv : (⟨i, rfl⟩ : G.Idx lam) ∈ piv R lam := mem_piv_of_not_mem_Jset R _ hi
  obtain ⟨c, hc, hci, hc0⟩ := piv_rel R lam _ hpiv
  set cf : Fin G.n → Kb := fun k => if h : G.cd.cls k = lam then (c ⟨k, h⟩ : Kb) else 0 with hcf
  refine ⟨fun j => -cf (freeIdx R j), fun j hj => ?_, fun j => ?_, fun {A} _ _ x hx => ?_⟩
  · by_contra h
    exact hj (by simp [hcf, h])
  · refine neg_mem ?_
    simp only [hcf]
    split_ifs
    · exact SetLike.coe_mem _
    · exact zero_mem _
  · have h0 := (FormalCriterion.mem_subspace_iff G R _).1 hx lam c hc
    rw [FormalCriterion.form_apply] at h0
    set F : Fin G.n → A := fun k => algebraMap Kb A (cf k) * G.nu x k with hF
    have hcfi : ∀ k : G.Idx lam, cf k.1 = (c k : Kb) := fun k => by
      simp only [hcf, dif_pos k.2]
    have h1 : ∑ k : G.Idx lam, algebraMap Kb A (c k : Kb) * G.nu x k.1 = ∑ k, F k := by
      rw [show ∑ k : G.Idx lam, algebraMap Kb A (c k : Kb) * G.nu x k.1 =
          ∑ k : G.Idx lam, F k.1 from Finset.sum_congr rfl fun k _ => by simp only [hF, hcfi],
        ← Finset.sum_subtype (p := fun k => G.cd.cls k = lam)
          (Finset.univ.filter fun k => G.cd.cls k = lam) (by simp) F, Finset.sum_filter_of_ne]
      · intro k _ hk
        by_contra h
        exact hk (by simp [hF, hcf, h])
    have hsplit : ∀ k, F k = (if k = i then F k else 0) + (if k ∈ Jset R then F k else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [hi]
      · by_cases hk : k ∈ Jset R
        · simp [hki, hk]
        · simp only [hki, hk, if_false, zero_add]
          by_cases hcl : G.cd.cls k = lam
          · have := hc0 ⟨k, hcl⟩ (mem_piv_of_not_mem_Jset R ⟨k, hcl⟩ hk)
              (fun h => hki (congrArg Subtype.val h))
            simp [hF, hcf, hcl, this]
          · simp [hF, hcf, hcl]
    rw [h1, Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← sum_freeIdx R F] at h0
    have hFi : F i = G.nu x i := by
      simp only [hF, hcfi ⟨i, rfl⟩, hci, OneMemClass.coe_one, map_one, one_mul]
    rw [hFi] at h0
    rw [eq_neg_of_add_eq_zero_left h0, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hF, map_neg, neg_mul]

/-- A nonzero morphism is a nonconstant polynomial on exponentials. -/
theorem natDegree_pos_of_morph (C : Type*) [NormedField C] [Algebra Kb C] (χ ψ : DrinfeldData Fq Kb)
    {dd : Kb} (hd : dd ≠ 0) (qp : Polynomial C)
    (hq : ∀ {N : ℕ} (g : MvPowerSeries (Fin N) C), MvPowerSeries.constantCoeff g = 0 →
      Polynomial.aeval (DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC χ) g) qp =
        DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC ψ)
          (MvPowerSeries.C (algebraMap Kb C dd) * g)) :
    0 < qp.natDegree := by
  classical
  have hQ2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  by_contra h0
  have hgC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
  have h := hq (N := 1) (MvPowerSeries.X 0) (by simp)
  rw [hgC, Polynomial.aeval_C, ← pow_one (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) C)] at h
  have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (1 * Fintype.card Fq ^ 0))) h
  rw [coeff_addSubst_monomial _ hQ2 _ 0 _ one_pos 0, MvPowerSeries.algebraMap_apply,
    MvPowerSeries.coeff_C, if_neg (by simp)] at h2
  have he0 : FormalCriterion.eC (C := C) ψ 0 = 1 := by
    simp [FormalCriterion.eC, DenisAxSchanuel.expCoeff_zero]
  rw [he0, one_mul, pow_zero, pow_one] at h2
  exact hd ((map_eq_zero_iff _ (algebraMap Kb C).injective).1 h2.symm)

/-- Solving for the free coordinates of the parametrization of `V₀`. -/
theorem exists_lin_solution (C : Type*) [Field C] [Algebra Kb C] (R : G.RelSys)
    (y : Fin R.dim → C) : ∃ c : Fin R.dim → C,
      ∀ j', ∑ j, algebraMap Kb C (avec R j (freeIdx R j')) * c j = y j' := by
  classical
  obtain ⟨B, hB⟩ := exists_rightInv R
  have hB' : ∀ j' j'', ∑ j, avec R j (freeIdx R j') * B j ⟨freeIdx R j'', freeIdx_mem R j''⟩ =
      if j' = j'' then 1 else 0 := by
    intro j' j''
    have := hB ⟨freeIdx R j', freeIdx_mem R j'⟩ ⟨freeIdx R j'', freeIdx_mem R j''⟩
    rw [this]
    simp [Subtype.ext_iff, (freeIdx_injective R).eq_iff]
  refine ⟨fun j => ∑ j'', algebraMap Kb C (B j ⟨freeIdx R j'', freeIdx_mem R j''⟩) * y j'',
    fun j' => ?_⟩
  have e : ∑ j, algebraMap Kb C (avec R j (freeIdx R j')) *
      ∑ j'', algebraMap Kb C (B j ⟨freeIdx R j'', freeIdx_mem R j''⟩) * y j'' =
      ∑ j'', algebraMap Kb C (∑ j, avec R j (freeIdx R j') *
        B j ⟨freeIdx R j'', freeIdx_mem R j''⟩) * y j'' := by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [e]
  simp only [hB', apply_ite (algebraMap Kb C), map_one, map_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

variable (G) in
theorem summable_eC (lam : Fin G.cd.ℓ) (z : K) :
    Summable fun m => FormalCriterion.eC (C := K) (G.cd.ψ lam) m * z ^ (Fintype.card Fq ^ m) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have hQ : (G.cd.ψ lam).Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, G.cd.ψ_s lam, pow_one]
  have := summable_expCoeff ((G.cd.ψ lam).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)) z
  simp only [DrinfeldData.expCoeff_mapAlgHom, DrinfeldData.mapAlgHom_Q0, hQ] at this
  exact this

variable (G) in
theorem addConst_eC_surjective (lam : Fin G.cd.ℓ) :
    Function.Surjective (addConst (Fintype.card Fq) (FormalCriterion.eC (C := K) (G.cd.ψ lam))) := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  have hQ : (G.cd.ψ lam).Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, G.cd.ψ_s lam, pow_one]
  intro y
  obtain ⟨v, hv⟩ := expVal_surjective
    ((G.cd.ψ lam).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)) y
  refine ⟨v, ?_⟩
  rw [← hv]
  unfold DrinfeldData.expVal
  rw [DrinfeldData.mapAlgHom_Q0, hQ]
  congr 1
  funext m
  rw [DrinfeldData.expCoeff_mapAlgHom]
  rfl

variable (G) in
/-- **Cover data for `H_L`** (see the module docstring). -/
theorem exists_cover_data_of (R : G.RelSys) : ∃ (d : ℕ) (z : Fin G.n → MvPowerSeries (Fin d) K)
    (w : Fin d → MvPowerSeries (Fin d) K) (r : Fin G.n → MvPolynomial (Fin d) K)
    (N : Fin G.n → ℕ), (∀ i, ∃ a, N i = ringChar Fq ^ a) ∧
      (∀ i, z i ^ N i = MvPolynomial.aeval w (r i)) ∧
      (∀ k, ∃ p : Polynomial (MvPolynomial (Fin G.n) K), p.Monic ∧
        p.eval₂ (MvPolynomial.aeval z).toRingHom (w k) = 0) ∧
      RingHom.ker (MvPolynomial.aeval z : MvPolynomial (Fin G.n) K →ₐ[K] _) ≤ R.specialIdeal K ∧
      ∀ ω : Fin d → K, ∃ u ∈ R.lieSet K, ∀ i, G.expPt K u i ^ N i = MvPolynomial.aeval ω (r i) := by
  classical
  haveI : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  haveI : CompleteSpace K := CinfField.complete (Fq := Fq)
  haveI := charP_K (Fq := Fq) (K := K)
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have hQ2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hQp : ∃ s, Fintype.card Fq = ringChar Fq ^ s := by
    obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
    exact ⟨k, hk⟩
  set kf := freeIdx R with hkf
  choose a ρ ha hρ using fun i => ReverseIsogeny.exists_reverse_pow G K i
  choose γ hγcls hγE hγ using fun i => exists_free_comb R i
  set aθ : Fin G.n → Kb := fun i => ReverseIsogeny.polTheta (a i) with haθdef
  have haθ : ∀ i, aθ i ≠ 0 := by
    intro i
    simp only [haθdef, ReverseIsogeny.polTheta, ne_eq, map_eq_zero_iff _
      (algebraMap (RatFunc Fq) Kb).injective]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))]
    exact ha i
  have hden : ∀ lam : Fin G.cd.ℓ, ∃ D ∈ endDiffs (G.cd.ψ lam), D ≠ 0 ∧
      ∀ (i : {i : Fin G.n // G.cd.cls i = lam}) (j : Fin R.dim),
        D * (γ i.1 j / aθ i.1) ∈ endDiffs (G.cd.ψ lam) := by
    intro lam
    obtain ⟨D, hD, hD0, h⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam)
      (fun p : {i : Fin G.n // G.cd.cls i = lam} × Fin R.dim =>
        (⟨γ p.1.1 p.2 / aθ p.1.1, by
          refine div_mem ?_ (IntermediateField.algebraMap_mem _ _)
          have h1 := hγE p.1.1 p.2
          rwa [p.1.2] at h1⟩ : endField (G.cd.ψ lam)))
    exact ⟨D, hD, hD0, fun i j => h (i, j)⟩
  choose D hDmem hD0 hDγ using hden
  choose bb hbb hbb0 using fun i j => hDγ (G.cd.cls i) ⟨i, rfl⟩ j
  choose qq hqq using fun i j => SpecialGeneric.exists_morph_poly (C := K) (hbb i j)
  choose bD hbD hbD0 using hDmem
  choose qD hqD using fun lam => SpecialGeneric.exists_morph_poly (C := K) (hbD lam)
  choose π hπ using fun i => SpecialGeneric.exists_pi_poly (C := K) (G := G) (G.cd.cls i) ⟨i, rfl⟩
  have hx0 := genX_constantCoeff K R
  obtain ⟨h, hh⟩ : ∃ h : Fin R.dim → MvPowerSeries (Fin R.dim) K, ∀ j, h j =
      MvPowerSeries.C (algebraMap Kb K (G.β (kf j) / D (G.cd.cls (kf j)))) *
        genX K R (kf j) ^ G.m (kf j) := ⟨_, fun _ => rfl⟩
  have hh0 : ∀ j, MvPowerSeries.constantCoeff (h j) = 0 := fun j => by
    rw [hh, map_mul, map_pow, hx0, zero_pow (FormalCriterion.m_ne_zero' G _), mul_zero]
  obtain ⟨w, hw⟩ : ∃ w : Fin R.dim → MvPowerSeries (Fin R.dim) K, ∀ j, w j =
      DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.cd.ψ (G.cd.cls (kf j))))
        (h j) := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin G.n → MvPolynomial (Fin R.dim) K, ∀ i, r i = Polynomial.aeval
      (∑ j, if G.cd.cls (kf j) = G.cd.cls i then
        Polynomial.aeval (MvPolynomial.X j) (qq i j) else 0) (ρ i) := ⟨_, fun _ => rfl⟩
  -- the formal identity
  have hzr : ∀ i, genE K R i ^ G.m i = MvPolynomial.aeval w (r i) := by
    intro i
    have hnu := hγ i (A := MvPowerSeries (Fin R.dim) K) (genX K R) (sat_genX K R)
    simp only [ProdModule.nu, MvPowerSeries.algebraMap_apply] at hnu
    have key : MvPowerSeries.C (algebraMap Kb K (G.β i / aθ i)) * genX K R i ^ G.m i =
        ∑ j, if G.cd.cls (kf j) = G.cd.cls i then
          MvPowerSeries.C (algebraMap Kb K (D (G.cd.cls i) * (γ i j / aθ i))) * h j else 0 := by
      have e1 : MvPowerSeries.C (algebraMap Kb K (G.β i / aθ i)) * genX K R i ^ G.m i =
          MvPowerSeries.C (algebraMap Kb K (aθ i)⁻¹) *
            (MvPowerSeries.C (algebraMap Kb K (G.β i)) * genX K R i ^ G.m i) := by
        rw [← mul_assoc, ← map_mul, ← map_mul, div_eq_inv_mul]
      rw [e1, hnu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hc
      · rw [hh, hc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
          ← map_mul, ← map_mul, ← map_mul]
        congr 3
        field_simp [hD0 (G.cd.cls i), haθ i]
        rfl
      · have : γ i j = 0 := by
          by_contra hne
          exact hc (hγcls i j hne)
        simp [this]
    rw [genE, hρ i (genX K R i) (hx0 i), hr i, ← Polynomial.aeval_algHom_apply]
    refine congrArg (fun t => Polynomial.aeval t (ρ i)) ?_
    rw [key, addSubst_sum_arg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hc
    · rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, hw j, hc, hqq i j _ (hh0 j),
        hbb0 i j]
    · rw [map_zero]
      exact DenisAxSchanuel.addSubst_zero (by omega) _
  refine ⟨R.dim, genE K R, w, r, G.m, fun i => FormalCriterion.m_eq_pow G i, hzr, ?_, ?_, ?_⟩
  · -- integrality
    intro k
    have hgD := natDegree_pos_of_morph K (G.cd.ψ (G.cd.cls (kf k))) (G.cd.ψ (G.cd.cls (kf k)))
      (by rw [hbD0]; exact hD0 _) (qD (G.cd.cls (kf k))) (hqD _)
    refine SpecialGeneric.isIntegralElem_of_aeval_eq (MvPolynomial.aeval (genE K R))
      (qD (G.cd.cls (kf k))) hgD (Polynomial.aeval (MvPolynomial.X (kf k)) (π (kf k))) ?_
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, genE, hπ (kf k) _ (hx0 _), hw k,
      hqD _ _ (hh0 k), hbD0, hh, ← mul_assoc, ← map_mul, ← map_mul]
    congr 3
    field_simp [hD0 (G.cd.cls (kf k))]
  · -- genericity
    intro f hf
    rw [SpecialGeneric.specialIdeal_eq_ker K R]
    exact hf
  · -- the cover
    intro ω
    choose s hs using fun j => addConst_eC_surjective G (K := K) (G.cd.cls (kf j)) (ω j)
    choose y hy using fun j => IsAlgClosed.exists_pow_nat_eq
      (algebraMap Kb K (D (G.cd.cls (kf j)) / G.β (kf j)) * s j) (Mexp_pos (G := G))
    obtain ⟨c, hc⟩ := exists_lin_solution K R y
    refine ⟨fun i => (∑ j, algebraMap Kb K (avec R j i) * c j) ^ eexp G i, sat_pow_lin R c,
      fun i => ?_⟩
    have hMp : ∃ s, Mexp G = ringChar Fq ^ s := ⟨_, rfl⟩
    have hEp : ∀ i, ∃ s, eexp G i = ringChar Fq ^ s := fun i => ⟨_, rfl⟩
    -- the coordinates `z_i`
    have hzform : ∀ i, genE K R i = DenisAxSchanuel.addSubst (Fintype.card Fq)
        (FormalCriterion.eC (G.φ i)) (MvPowerSeries.C 1 *
          (∑ j, MvPowerSeries.C (algebraMap Kb K (avec R j i)) * MvPowerSeries.X j) ^ eexp G i) := by
      intro i
      rw [map_one, one_mul, genE, FormalCriterion.expSubst_eq]
      rfl
    have hsumφ : ∀ i (v : K), Summable fun m => FormalCriterion.eC (C := K) (G.φ i) m *
        v ^ (Fintype.card Fq ^ m) := by
      intro i v
      have := summable_expCoeffC G (K := K) i v
      rwa [FormalCriterion.Q0_eq] at this
    have hz := fun i => addSubst_linPow (Fintype.card Fq) hQp hQ2 _ (hsumφ i) 1
      (fun j => algebraMap Kb K (avec R j i)) (hEp i)
    have hzent : ∀ i, IsEntireSer (genE K R i) := fun i => by rw [hzform]; exact (hz i).1
    -- the coordinates `w_j`
    have hwform : ∀ j, w j = DenisAxSchanuel.addSubst (Fintype.card Fq)
        (FormalCriterion.eC (G.cd.ψ (G.cd.cls (kf j))))
        (MvPowerSeries.C (algebraMap Kb K (G.β (kf j) / D (G.cd.cls (kf j)))) *
          (∑ j', MvPowerSeries.C (algebraMap Kb K (avec R j' (kf j))) * MvPowerSeries.X j') ^
            Mexp G) := by
      intro j
      rw [hw, hh, genX, genLin, ← pow_mul, mul_comm (eexp G _), m_mul_eexp]
    have hwv := fun j => addSubst_linPow (Fintype.card Fq) hQp hQ2 _
      (summable_eC G (G.cd.cls (kf j))) (algebraMap Kb K (G.β (kf j) / D (G.cd.cls (kf j))))
      (fun j' => algebraMap Kb K (avec R j' (kf j))) hMp
    have hwent : ∀ j, IsEntireSer (w j) := fun j => by rw [hwform]; exact (hwv j).1
    have hwval : ∀ j, MvPowerSeries.constantCoeff (shiftSeries c (w j)) = ω j := by
      intro j
      have h1 : ∀ x y : Kb, x ≠ 0 → y ≠ 0 → x / y * (y / x) = 1 := fun x y hx hy => by
        field_simp
      rw [hwform, (hwv j).2, hc, hy, ← mul_assoc, ← map_mul, h1 _ _ (G.β_ne_zero _) (hD0 _),
        map_one, one_mul, hs]
    have hzval : ∀ i, MvPowerSeries.constantCoeff (shiftSeries c (genE K R i)) =
        G.expPt K (fun i => (∑ j, algebraMap Kb K (avec R j i) * c j) ^ eexp G i) i := by
      intro i
      rw [hzform, (hz i).2, one_mul, ProdModule.expPt, FormalCriterion.Q0_eq]
      rfl
    have hX : genE K R i ^ G.m i =
        MvPolynomial.aeval (genE K R) (MvPolynomial.X i ^ G.m i : MvPolynomial (Fin G.n) K) := by
      simp
    have e1 := congrArg (fun F => MvPowerSeries.constantCoeff (shiftSeries c F)) (hzr i)
    simp only [hX] at e1
    rw [cc_shift_aeval c _ hzent, cc_shift_aeval c _ hwent] at e1
    simpa [hzval, hwval] using e1

end SpecialExp

end

end WeakZilberPink
