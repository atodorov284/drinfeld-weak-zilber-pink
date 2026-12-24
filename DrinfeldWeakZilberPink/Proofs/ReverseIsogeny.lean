module

public import DrinfeldWeakZilberPink.Proofs.SpecialStructureAux2

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Reverse isogenies, formally (task S6 cover, step 2)

Helper of `Proofs/SpecialExpCover.lean` (`opus-wz-cov`). Manuscript: proof of `lem:structure`(b).

For each coordinate `i` of `G` there are `0 ≠ a_i ∈ A = 𝔽_q[T]` and a one-variable polynomial `ρ_i`
with `e_{φ_i}(g)^{m_i} = ρ_i(e_{ψ_λ}((β_i / a_i(θ)) g^{m_i}))` for every formal `g` without constant
term (`exists_reverse_pow`). Proof: compose the reverse isogenies of `P_i : φ_i → φ_i^*` (`dP_i = 1`)
and of `Q_i : φ_i^♮ → ψ_λ` (`dQ_i = β_i`) from `DenisAxSchanuel.exists_reverse_isogeny_phi`
(differentials `θ^j - θ^{j'}`, by `addCompPowG_zero`), the former with coefficients raised to the
`m_i`-th power, with `e_{φ^*}(h)^{m} = e_{φ^♮}(h^{m})` (`FormalCriterion.addSubst_nat`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

namespace ReverseIsogeny

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `a(θ) ∈ Kb` for `a ∈ 𝔽_q[T]`. -/
abbrev polTheta (a : Polynomial Fq) : Kb :=
  algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) a)

/-- **Reverse isogeny identity.** `e_{φ_i}(g)^{m_i} = ρ_i(e_{ψ_λ}((β_i / a_i(θ)) g^{m_i}))`. -/
theorem exists_reverse_pow (i : Fin G.n) :
    ∃ (a : Polynomial Fq) (ρ : Polynomial C), a ≠ 0 ∧ ∀ {N : ℕ} (g : MvPowerSeries (Fin N) C),
      MvPowerSeries.constantCoeff g = 0 →
      G.expSubst C i g ^ G.m i = Polynomial.aeval
        (DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.cd.ψ (G.cd.cls i)))
          (MvPowerSeries.C (algebraMap Kb C (G.β i / polTheta a)) * g ^ G.m i)) ρ := by
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  have hθ : ∀ (j : ℕ), polTheta (Kb := Kb) (Polynomial.X ^ j : Polynomial Fq) =
      DenisAxSchanuel.theta Fq Kb ^ j := by
    intro j
    simp [polTheta, DenisAxSchanuel.theta, RatFunc.algebraMap_X]
  have hinj : Function.Injective (polTheta (Fq := Fq) (Kb := Kb)) :=
    (algebraMap (RatFunc Fq) Kb).injective.comp (IsFractionRing.injective _ _)
  have hXne : ∀ {i j : ℕ}, i < j → (Polynomial.X ^ j - Polynomial.X ^ i : Polynomial Fq) ≠ 0 := by
    intro i j hij h
    have := congrArg (fun p : Polynomial Fq => p.coeff j) h
    simp [Polynomial.coeff_X_pow, hij.ne'] at this
  have hc0 : ∀ (b c : ℕ → Kb), addCompG (Fintype.card Fq) b c 0 = b 0 * c 0 := by
    intro b c; simp [addCompG]
  have hpow0 : ∀ (φ : DrinfeldData Fq Kb) (j : ℕ),
      addCompPowG (Fintype.card Fq) φ.phiCoeffsG j 0 = DenisAxSchanuel.theta Fq Kb ^ j := by
    intro φ j
    rw [DenisAxSchanuel.addCompPowG_zero]
    simp [DrinfeldData.phiCoeffsG]
  -- reverse isogeny of `P : φ → φ'`
  have hPne : (G.N i).P ≠ 0 := fun h => by
    have := (G.N i).P_zero; rw [h] at this; exact zero_ne_one this
  obtain ⟨P', i1, j1, hij1, hP'm, -, hP'c⟩ :=
    DenisAxSchanuel.exists_reverse_isogeny_phi (G.N i).P_morph hPne
  -- reverse isogeny of `Q : φ^♮ → ψ`
  obtain ⟨Q', i2, j2, hij2, hQ'm, -, hQ'c⟩ :=
    DenisAxSchanuel.exists_reverse_isogeny_phi (G.cd.iso_morph i) (G.cd.iso_ne i)
  set a1 : Polynomial Fq := Polynomial.X ^ j1 - Polynomial.X ^ i1
  set a2 : Polynomial Fq := Polynomial.X ^ j2 - Polynomial.X ^ i2
  have ha1 : a1 ≠ 0 := hXne hij1
  have ha2 : a2 ≠ 0 := hXne hij2
  have hpa : ∀ a b : Polynomial Fq, polTheta (Kb := Kb) (a * b) = polTheta a * polTheta b := by
    intro a b; simp [polTheta]
  have hps : ∀ a b : Polynomial Fq, polTheta (Kb := Kb) (a - b) = polTheta a - polTheta b := by
    intro a b; simp [polTheta]
  have hpp : ∀ (a : Polynomial Fq) (k : ℕ), polTheta (Kb := Kb) (a ^ k) = polTheta a ^ k := by
    intro a k; simp [polTheta]
  have hne0 : ∀ a : Polynomial Fq, a ≠ 0 → polTheta (Kb := Kb) a ≠ 0 := by
    intro a ha h; exact ha (hinj (h.trans (by simp [polTheta])))
  have hP'0 : P' 0 = polTheta a1 := by
    have := congrFun hP'c 0
    rw [hc0, (G.N i).P_zero, mul_one, Pi.sub_apply, hpow0, hpow0] at this
    rw [this, hps, hθ, hθ]
  have hQ'0 : Q' 0 * G.β i = polTheta a2 := by
    have := congrFun hQ'c 0
    rw [hc0, Pi.sub_apply, hpow0, hpow0] at this
    rw [ProdModule.β, this, hps, hθ, hθ]
  have hc1 : P' 0 ≠ 0 := hP'0 ▸ hne0 a1 ha1
  have hβ : G.β i ≠ 0 := fun h => hne0 a2 ha2 (by rw [← hQ'0, h, mul_zero])
  have hQ'0ne : Q' 0 ≠ 0 := fun h => hne0 a2 ha2 (by rw [← hQ'0, h, zero_mul])
  obtain ⟨qP, hqP⟩ := SpecialGeneric.exists_morph_poly C hP'm
  obtain ⟨qQ, hqQ⟩ := SpecialGeneric.exists_morph_poly C hQ'm
  obtain ⟨km, hkm⟩ := FormalCriterion.m_eq_pow G i
  have hm0 : G.m i ≠ 0 := FormalCriterion.m_ne_zero' G i
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  refine ⟨a1 ^ G.m i * a2, (qP.map (iterateFrobenius C (ringChar Fq) km)).comp qQ,
    mul_ne_zero (pow_ne_zero _ ha1) ha2, ?_⟩
  intro N g hg
  let A := MvPowerSeries (Fin N) C
  have : CharP A (ringChar Fq) :=
    charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin N) (R := C)) _
  set h : A := MvPowerSeries.C (algebraMap Kb C (P' 0)⁻¹) * g with hh
  have hh0 : MvPowerSeries.constantCoeff h = 0 := by simp [hh, hg]
  have hhm0 : MvPowerSeries.constantCoeff (h ^ G.m i) = 0 := by
    rw [map_pow, hh0, zero_pow hm0]
  -- `e_φ(g) = P'(e_{φ'}(h))`
  have h1 : G.expSubst C i g = Polynomial.aeval
      (DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.N i).φ') h) qP := by
    rw [hqP h hh0, FormalCriterion.expSubst_eq, hh, ← mul_assoc, ← map_mul, ← map_mul,
      mul_inv_cancel₀ hc1, map_one, map_one, one_mul]
  -- Frobenius twist
  have hfrob : ∀ (f : Polynomial C) (z : A), Polynomial.aeval z f ^ (ringChar Fq ^ km) =
      Polynomial.aeval (z ^ (ringChar Fq ^ km)) (f.map (iterateFrobenius C (ringChar Fq) km)) := by
    intro f z
    rw [← iterateFrobenius_def (R := A), Polynomial.aeval_def, Polynomial.hom_eval₂,
      Polynomial.aeval_def, Polynomial.eval₂_map, iterateFrobenius_def]
    congr 1
    ext c
    simp [iterateFrobenius_def, map_pow]
  have hn := FormalCriterion.addSubst_nat (C := C) (G.N i) hkm hh0
  -- `e_{φ^♮}(h^m) = Q'(e_ψ(w))`
  have h2 := hqQ (MvPowerSeries.C (algebraMap Kb C (Q' 0)⁻¹) * h ^ G.m i)
    (by rw [map_mul, hhm0, mul_zero])
  rw [← mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ hQ'0ne, map_one, map_one, one_mul] at h2
  have hn' : DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.N i).φ') h ^ G.m i =
      DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.N i).φnat) (h ^ G.m i) :=
    hn
  have harg : MvPowerSeries.C (algebraMap Kb C (G.β i / polTheta (a1 ^ G.m i * a2))) * g ^ G.m i =
      MvPowerSeries.C (algebraMap Kb C (Q' 0)⁻¹) * h ^ G.m i := by
    rw [hh, mul_pow, ← map_pow, ← map_pow, ← mul_assoc, ← map_mul, ← map_mul]
    congr 3
    rw [hpa, hpp, ← hP'0, ← hQ'0, inv_pow]
    field_simp
  calc G.expSubst C i g ^ G.m i
      = Polynomial.aeval (DenisAxSchanuel.addSubst (Fintype.card Fq)
          (FormalCriterion.eC (G.N i).φ') h) qP ^ (ringChar Fq ^ km) := by rw [h1, hkm]
    _ = Polynomial.aeval (DenisAxSchanuel.addSubst (Fintype.card Fq)
          (FormalCriterion.eC (G.N i).φ') h ^ (ringChar Fq ^ km))
          (qP.map (iterateFrobenius C (ringChar Fq) km)) := hfrob _ _
    _ = _ := by rw [← hkm, hn', Polynomial.aeval_comp, harg, h2]

end ReverseIsogeny

end

end WeakZilberPink
