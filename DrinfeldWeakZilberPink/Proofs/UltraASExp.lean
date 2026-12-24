module

public import DrinfeldWeakZilberPink.Proofs.FormalCriterion
public import DrinfeldWeakZilberPink.Infra.UltraHS
public import DrinfeldWeakZilberPink.Infra.AddSubstBasics

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Task A4: exponentials of `E`-linear combinations are integral (eq. `eq:N`)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, proofs of
`prop:multiscale` ("`e_ψ(κ_c)` is integral over `k̄[e_ψ(u)]`") and `thm:ultraAS` (eq. `eq:N`).

* `exists_monic_of_apE`: if `∑_{k ≤ d} β_k x^{q^k} = F(w)` with `β_d ≠ 0`, then `x` is a root of
  a monic polynomial over `Kb[w]` depending only on `β` and `F`.
* `exp_endo_integral`: for `b ∈ E_ψ^J`, `e_ψ(∑_j b_j f_j)` is integral over `Kb[e_ψ(f_j)]`
  (common denominator `B = dβ`, `β(e_ψ(g)) = e_ψ(B g)`, `apE_addSubst_morph`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule FormalCriterion

noncomputable section

/-- A root of an additive polynomial relation `∑_{k ≤ d} β_k x^{q^k} = F(w)` with `β_d ≠ 0` is a
root of a monic polynomial over `Kb[w]` depending only on `β` and `F`. -/
theorem exists_monic_of_apE {Kb : Type*} [Field Kb] {ι : Type*} (q : ℕ) (hq : 2 ≤ q)
    (β : ℕ → Kb) (d : ℕ) (hd : β d ≠ 0) (F : MvPolynomial ι Kb) :
    ∃ P : Polynomial (MvPolynomial ι Kb), P.Monic ∧
      ∀ (A : Type u) [CommRing A] [Algebra Kb A] (w : ι → A) (x : A),
        ∑ k ∈ Finset.range (d + 1), algebraMap Kb A (β k) * x ^ (q ^ k) =
          MvPolynomial.aeval w F →
        Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom x P = 0 := by
  classical
  let R : Polynomial (MvPolynomial ι Kb) :=
    ∑ k ∈ Finset.range d, Polynomial.C (MvPolynomial.C (β k * (β d)⁻¹)) * Polynomial.X ^ (q ^ k) -
      Polynomial.C (MvPolynomial.C (β d)⁻¹ * F)
  have hqpos : 0 < q := by omega
  have hR : R.degree < ((q ^ d : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k hk => ?_)
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast Nat.pow_lt_pow_right (by omega) (Finset.mem_range.1 hk)
    · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      exact_mod_cast pow_pos hqpos d
  refine ⟨Polynomial.X ^ (q ^ d) + R, ?_, ?_⟩
  · refine (Polynomial.monic_X_pow _).add_of_left ?_
    rwa [Polynomial.degree_X_pow]
  · intro A _ _ w x hx
    set a : Kb →+* A := algebraMap Kb A
    have hinv : a (β d)⁻¹ * a (β d) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd, map_one]
    rw [Finset.sum_range_succ] at hx
    have hsum : ∑ k ∈ Finset.range d, a (β k * (β d)⁻¹) * x ^ (q ^ k) =
        a (β d)⁻¹ * ∑ k ∈ Finset.range d, a (β k) * x ^ (q ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]; ring
    have hev : Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom x (Polynomial.X ^ (q ^ d) + R) =
        x ^ (q ^ d) + ∑ k ∈ Finset.range d, a (β k * (β d)⁻¹) * x ^ (q ^ k) -
          a (β d)⁻¹ * MvPolynomial.aeval w F := by
      simp only [R, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, map_mul, a]
      ring
    rw [hev, hsum]
    linear_combination a (β d)⁻¹ * hx - x ^ (q ^ d) * hinv

/-- The top nonzero coefficient of a nonzero finitely supported sequence. -/
theorem exists_top_coeff {K : Type*} [Field K] (β : ℕ → K) (N : ℕ) (hN : ∀ i, N < i → β i = 0)
    (h0 : β 0 ≠ 0) : ∃ d, β d ≠ 0 ∧ ∀ i, d < i → β i = 0 := by
  classical
  let S := (Finset.range (N + 1)).filter fun k => β k ≠ 0
  have hS : S.Nonempty := ⟨0, by simp [S, h0]⟩
  refine ⟨S.max' hS, (Finset.mem_filter.1 (S.max'_mem hS)).2, fun i hi => ?_⟩
  by_contra hne
  by_cases hiN : N < i
  · exact hne (hN i hiN)
  · have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hne⟩
    exact absurd (S.le_max' i this) (not_le.2 hi)

section Endo

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]

theorem apE_eq_sum {C : Type*} [Field C] [Algebra Kb C] (A : Type*) [CommRing A] [Algebra C A]
    [Algebra Kb A] [IsScalarTower Kb C A] (Q : ℕ) (b : ℕ → Kb) (B : ℕ) (z : A) :
    apE C A Q b B z = ∑ k ∈ Finset.range (B + 1), algebraMap Kb A (b k) * z ^ (Q ^ k) := by
  simp only [apE, ← IsScalarTower.algebraMap_apply]

/-- **Endomorphisms and the exponential.** For `b ∈ E_ψ^J`, `e_ψ(∑_j b_j f_j)` is integral over
`Kb[e_ψ(f_j)]`, by a monic polynomial over `Kb` independent of `C` and of the `f_j`. -/
theorem exp_endo_integral (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) {J : Type} [Fintype J]
    (b : J → endField ψ) :
    ∃ P : Polynomial (MvPolynomial J Kb), P.Monic ∧
      ∀ (C : Type u) [Field C] [Algebra Kb C] {M : ℕ} (f : J → MvPowerSeries (Fin M) C),
        (∀ j, MvPowerSeries.constantCoeff (f j) = 0) →
        Polynomial.eval₂ (MvPolynomial.aeval (fun j => DenisAxSchanuel.addSubst ψ.Q0
            (fun k => algebraMap Kb C (ψ.expCoeff k)) (f j))).toRingHom
          (DenisAxSchanuel.addSubst ψ.Q0 (fun k => algebraMap Kb C (ψ.expCoeff k))
            (∑ j, algebraMap Kb (MvPowerSeries (Fin M) C) (b j : Kb) * f j)) P = 0 := by
  classical
  obtain ⟨B, ⟨β, hβ, hβ0⟩, hB0, hBb⟩ := exists_common_denom hs b
  choose Pj hPj hPj0 using hBb
  obtain ⟨Nβ, hNβ⟩ := hβ.2.2.1
  choose NP hNP using fun j => (hPj j).2.2.1
  obtain ⟨d, hd, hd'⟩ := exists_top_coeff β Nβ hNβ (by rw [hβ0]; exact hB0)
  have hq : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  have hQ : ψ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  let F : MvPolynomial J Kb := ∑ j, apE Kb (MvPolynomial J Kb) (Fintype.card Fq) (Pj j) (NP j)
    (MvPolynomial.X j)
  obtain ⟨P, hP, hPev⟩ := exists_monic_of_apE.{u} (Fintype.card Fq) hq β d hd F
  refine ⟨P, hP, fun C _ _ M f hf => ?_⟩
  let : Algebra (RatFunc Fq) C := ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  rw [hQ]
  refine hPev _ _ _ ?_
  set g := ∑ j, algebraMap Kb (MvPowerSeries (Fin M) C) (b j : Kb) * f j with hg
  have hg0 : MvPowerSeries.constantCoeff g = 0 := by simp [g, map_sum, hf]
  rw [← apE_eq_sum (C := C), apE_addSubst_morph hβ hd' hg0]
  simp only [F, map_sum]
  have hterm : ∀ j, MvPolynomial.aeval (fun j => DenisAxSchanuel.addSubst (Fintype.card Fq)
      (fun k => algebraMap Kb C (ψ.expCoeff k)) (f j))
      (apE Kb (MvPolynomial J Kb) (Fintype.card Fq) (Pj j) (NP j) (MvPolynomial.X j)) =
      DenisAxSchanuel.addSubst (Fintype.card Fq) (eC ψ)
        (MvPowerSeries.C (algebraMap Kb C (Pj j 0)) * f j) := by
    intro j
    rw [apE_map, MvPolynomial.aeval_X, apE_eq_sum (C := Kb), ← apE_eq_sum (C := C)]
    exact apE_addSubst_morph (hPj j) (hNP j) (hf j)
  simp only [hterm]
  rw [hg, Finset.mul_sum, addSubst_sum_arg]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [hPj0, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul, ← map_mul, hβ0]

end Endo

section EqN

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]

/-- `e_G(X)` over `C` is the coefficientwise image of `e_G(X)` over `Kb`. -/
theorem map_expSeries (G : ProdModule Fq Kb) (C : Type*) [Field C] [Algebra Kb C] (i : Fin G.n) :
    MvPowerSeries.map (algebraMap Kb C) (G.expSeries Kb i) = G.expSeries C i := by
  rw [← FormalCriterion.expSubst_X G Kb i, ← FormalCriterion.expSubst_X G C i]
  simp only [ProdModule.expSubst]
  rw [← addSubst_eq_das, map_addSubst, MvPowerSeries.map_X]
  rfl

/-- **Eq. `eq:N`, integral form.** For `c ∈ E_l^{I_l}`, `e_{ψ_l}(ℓ_c(X))` is integral over
`Kb[e_G(X)]` by a monic polynomial over `Kb` independent of `C`. -/
theorem eqN_integral_proof (G : ProdModule Fq Kb) (l : Fin G.cd.ℓ) (c : G.Idx l → G.E l) :
    ∃ P : Polynomial (MvPolynomial (Fin G.n) Kb), P.Monic ∧
      ∀ (C : Type u) [Field C] [Algebra Kb C],
        Polynomial.eval₂ (MvPolynomial.aeval (G.expSeries C)).toRingHom
          (DenisAxSchanuel.addSubst (G.cd.ψ l).Q0
            (fun k => algebraMap Kb C ((G.cd.ψ l).expCoeff k))
            (G.form (MvPowerSeries (Fin G.n) C) l c (G.nu MvPowerSeries.X))) P = 0 := by
  classical
  obtain ⟨B, ⟨β, hβ, hβ0⟩, hB0, hBc⟩ := exists_common_denom (G.cd.ψ_s l) c
  obtain ⟨Nβ, hNβ⟩ := hβ.2.2.1
  obtain ⟨d, hd, hd'⟩ := exists_top_coeff β Nβ hNβ (by rw [hβ0]; exact hB0)
  have hq : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  have hQ : (G.cd.ψ l).Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, G.cd.ψ_s l, pow_one]
  obtain ⟨F, hF⟩ := exists_relation_poly G Kb l (fun i => B * (c i : Kb)) hBc
  have hFX := hF (N := G.n) MvPowerSeries.X (fun i => by simp)
  simp only [FormalCriterion.expSubst_X] at hFX
  obtain ⟨P, hP, hPev⟩ := exists_monic_of_apE.{u} (Fintype.card Fq) hq β d hd F
  refine ⟨P, hP, fun C _ _ => ?_⟩
  let : Algebra (RatFunc Fq) C := ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  rw [hQ]
  refine hPev _ _ _ ?_
  have hm : ∀ i, G.m i ≠ 0 := FormalCriterion.m_ne_zero' G
  set g := G.form (MvPowerSeries (Fin G.n) C) l c (G.nu MvPowerSeries.X) with hg
  have hgexp : g = ∑ i : G.Idx l, algebraMap Kb (MvPowerSeries (Fin G.n) C) (c i : Kb) *
      (algebraMap Kb (MvPowerSeries (Fin G.n) C) (G.β i.1) * MvPowerSeries.X i.1 ^ G.m i.1) := by
    rw [hg, FormalCriterion.form_apply]
    rfl
  have hg0 : MvPowerSeries.constantCoeff g = 0 := by
    rw [hgexp]
    simp [map_sum, hm]
  rw [← apE_eq_sum (C := C), apE_addSubst_morph hβ hd' hg0]
  -- map the identity over `Kb` to `C`
  have hmap := congrArg (MvPowerSeries.map (algebraMap Kb C)) hFX
  rw [← addSubst_eq_das, map_addSubst] at hmap
  have hlhs : MvPowerSeries.map (algebraMap Kb C) (MvPolynomial.aeval (G.expSeries Kb) F) =
      MvPolynomial.aeval (G.expSeries C) F := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom,
      ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext i
    exact map_expSeries G C i
  rw [hlhs] at hmap
  rw [hmap, addSubst_eq_das]
  congr 1
  rw [hgexp, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, MvPowerSeries.map_C, MvPowerSeries.map_X,
    MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hβ0]
  ring

end EqN

end

end WeakZilberPink
