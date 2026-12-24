module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Infra.HSExist
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Bridge.Normalization
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Core.Skeleton

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Manuscript `lem:HSformal` for formal families (route R3, no Nagata)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section 5.3,
`lem:HSformal`. This file is not a module file, because it uses the lab's power-series and
`p`-basis lemmas from `Verified/CarlitzAxSchanuel` (non-module files):

* `CarlitzAxSchanuel.Bridge.exists_finite_injective_of_dim` (Noether normalization
  `C⟦w_1..w_h⟧ → S`, finite and injective),
* `CarlitzAxSchanuel.Bridge.finrank_frobenius_of_finite` (`[K : K^p] = p^h`),
* `CarlitzAxSchanuel.Core.exists_pBasis_of_finrank`, `finrank_of_pBasis` (a `p`-basis of length
  `h`),
* `CarlitzAxSchanuel.Bridge.exists_frobenius_decomposition` (`C⟦X⟧ = ⊕_β C⟦X⟧^p X^β`, so
  `K = K^p(x)`),
* `CarlitzAxSchanuel.Bridge.mem_range_of_forall_pow_of_finite` (`⋂_e K^{p^e} = C`).

The Hasse-Schmidt structure itself is `WeakZilberPink.hsOfPBasis` (module file `Infra/HSExist`):
no separable Noether normalization, no Hensel lemma and no integral closure are needed.

Main result: `WeakZilberPink.HSformal_proof`, with literally the statement of the frozen
`WeakZilberPink.HSformal` (`StatementAux.lean`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel MvPowerSeries

noncomputable section

/-- A derivation of `Frac(C⟦X⟧/𝔭)` (over any base) that kills the images of the `X_i` is zero
(`K = K^p(x)`, from `C⟦X⟧ = ⊕_β C⟦X⟧^p X^β`). -/
theorem derivation_eq_zero_of_X {C : Type*} [Field C] (p : ℕ) [Fact p.Prime] [CharP C p]
    [PerfectRing C p] {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]
    [CharP (LL C n 𝔭) p] {R : Type*} [CommRing R] [Algebra R (LL C n 𝔭)]
    (δ : Derivation R (LL C n 𝔭) (LL C n 𝔭))
    (hδ : ∀ i, δ (algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 (X i))) = 0)
    (f : LL C n 𝔭) : δ f = 0 := by
  classical
  let ψ : MvPowerSeries (Fin n) C →+* LL C n 𝔭 :=
    (algebraMap (SS C n 𝔭) (LL C n 𝔭)).comp (Ideal.Quotient.mk 𝔭)
  have hpow : ∀ y : LL C n 𝔭, δ (y ^ p) = 0 := fun y =>
    HSStructure.derivation_pow_char (p := p) δ y
  have hring : ∀ g : MvPowerSeries (Fin n) C, δ (ψ g) = 0 := by
    intro g
    obtain ⟨G, hG⟩ := CarlitzAxSchanuel.Bridge.exists_frobenius_decomposition p g
    rw [hG, map_sum ψ, map_sum δ]
    refine Finset.sum_eq_zero fun ε _ => ?_
    rw [CarlitzAxSchanuel.Bridge.monomial_eq_prod_X, map_mul, map_pow, Derivation.leibniz,
      hpow, smul_zero, zero_add, map_prod]
    have : δ (∏ i, ψ (X i ^ (ε i : ℕ))) = 0 := by
      refine Finset.prod_induction _ (fun y => δ y = 0) ?_ ?_ ?_
      · intro a b ha hb
        rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      · exact δ.map_one_eq_zero
      · intro i _
        rw [map_pow, Derivation.leibniz_pow, show δ (ψ (X i)) = 0 from hδ i]; simp
    rw [this, smul_zero]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := SS C n 𝔭) f
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  have hb0 : algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 b') ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  set A := algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 a')
  set B := algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 b')
  have hA : δ A = 0 := hring a'
  have hB : δ B = 0 := hring b'
  have hAB : A = (A / B) * B := by rw [div_mul_cancel₀ _ hb0]
  have h1 : δ A = (A / B) • δ B + B • δ (A / B) := by
    conv_lhs => rw [hAB]
    rw [Derivation.leibniz]
  rw [hA, hB, smul_zero, zero_add, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hb0

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Manuscript `lem:HSformal`** (statement of the frozen `WeakZilberPink.HSformal`). For a formal
family `S = C⟦X_1..X_n⟧/𝔭` of dimension `h ≥ 1` over an algebraically closed `C ⊇ k̄` there is a
`C`-linear Hasse-Schmidt structure of rank `h` on `K = Frac S` with (i) Jacobian rank of `x`
equal to `h`, (ii) `⋂_k ker δ_k = K^p`, (iii) `K^D = C`. -/
theorem HSformal_proof {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {n h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (hh : ringKrullDim (SS C n 𝔭) = h)
    (h1 : 1 ≤ h) :
    ∃ H : HSField Kb (LL C n 𝔭) h,
      (∀ c : C, H (algebraMap C (LL C n 𝔭) c) =
        algebraMap (LL C n 𝔭) _ (algebraMap C (LL C n 𝔭) c)) ∧
      H.jacRank (fun i => algebraMap (SS C n 𝔭) (LL C n 𝔭)
        (Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i))) = h ∧
      (∀ f : LL C n 𝔭, (∀ k, H.delta k f = 0) ↔ ∃ g : LL C n 𝔭, f = g ^ ringChar Fq) ∧
      (H.constField : Set (LL C n 𝔭)) = Set.range (algebraMap C (LL C n 𝔭)) := by
  classical
  set p := ringChar Fq with hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  haveI : CharP (RatFunc Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  haveI : CharP Kb p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Kb).injective p
  haveI : CharP C p := charP_of_injective_algebraMap (algebraMap Kb C).injective p
  haveI : CharP (LL C n 𝔭) p :=
    charP_of_injective_algebraMap (algebraMap C (LL C n 𝔭)).injective p
  obtain ⟨φ, hinj, hfin⟩ := CarlitzAxSchanuel.Bridge.exists_finite_injective_of_dim (C := C) 𝔭 h hh
  have hfr := CarlitzAxSchanuel.Bridge.finrank_frobenius_of_finite (C := C) p φ hinj hfin
  obtain ⟨d, t, ht⟩ := CarlitzAxSchanuel.Core.exists_pBasis_of_finrank p hfr
  have hd : d = h := by
    have := CarlitzAxSchanuel.Core.finrank_of_pBasis p ht
    rw [hfr] at this
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le this.symm
  subst hd
  have ht' : WeakZilberPink.IsPBasis p t := ht
  have hC : ∀ c : C, ∃ c' : C, algebraMap C (LL C n 𝔭) c = algebraMap C (LL C n 𝔭) c' ^ p := by
    intro c
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    exact ⟨z, by rw [← map_pow, hz]⟩
  have hKb : ∀ c : Kb, ∃ c' : Kb,
      algebraMap Kb (LL C n 𝔭) c = algebraMap Kb (LL C n 𝔭) c' ^ p := by
    intro c
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    exact ⟨z, by rw [← map_pow, hz]⟩
  -- the same ring map `hsMap ht'` is `C`-linear and `Kb`-linear
  let D := hsOfPBasis p ht' C hC
  let H : HSField Kb (LL C n 𝔭) d := hsOfPBasis p ht' Kb hKb
  have hδ := delta_hsOfPBasis ht' Kb hKb
  have hDC : ∀ c : C, H (algebraMap C (LL C n 𝔭) c) = MvPowerSeries.C (algebraMap C (LL C n 𝔭) c) :=
    fun c => D.map_algebraMap' c
  have hii : ∀ f : LL C n 𝔭, (∀ k, H.delta k f = 0) ↔ ∃ g : LL C n 𝔭, f = g ^ p :=
    HSStructure.forall_delta_eq_zero_iff ht' H hδ
  refine ⟨H, hDC, ?_, hii, ?_⟩
  · refine HSStructure.jacRank_eq_of_derivation H hδ _ fun δ hx f => ?_
    exact derivation_eq_zero_of_X p 𝔭 δ hx f
  · ext f
    constructor
    · intro hf
      have hpow := HSStructure.exists_eq_pow_of_mem_constField H (fun f hf => (hii f).1 hf)
      obtain ⟨c, hc⟩ := CarlitzAxSchanuel.Bridge.mem_range_of_forall_pow_of_finite (C := C) p φ
        hinj hfin f (fun b => hpow b f hf)
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      exact hDC c

end

end WeakZilberPink

namespace WeakZilberPink

open DenisAxSchanuel MvPowerSeries

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- Elements of a proper ideal of `C⟦X⟧` have no constant term. -/
theorem constantCoeff_eq_zero_of_mem {C : Type*} [Field C] {n : ℕ}
    {𝔭 : Ideal (MvPowerSeries (Fin n) C)} (h𝔭 : 𝔭 ≠ ⊤) {a : MvPowerSeries (Fin n) C}
    (ha : a ∈ 𝔭) : constantCoeff a = 0 := by
  by_contra h0
  have hu : IsUnit a := (MvPowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 h0)
  exact h𝔭 (Ideal.eq_top_of_isUnit_mem _ ha hu)

/-- **Manuscript `lem:HSformal`(iii), finiteness of `p`-divisibility** (statement audit 1, P1(a);
the manuscript derives it from `𝔪_{S'} ∩ ⋂_e K^{p^e} = 0`). A nonzero `u ∈ 𝔪_S` is not a
`p^e`-th power in `K` for some `e`. Proof without Nagata: `⋂_e K^{p^e} = C`
(`mem_range_of_forall_pow_of_finite`), and `C ∩ 𝔪_S = 0`. -/
theorem HSformal_frob_a {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {n : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] :
    ∀ f : MvPowerSeries (Fin n) C, MvPowerSeries.constantCoeff f = 0 →
      Ideal.Quotient.mk 𝔭 f ≠ 0 →
      ∃ e : ℕ, ∀ g : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 f) ≠ g ^ (ringChar Fq ^ e) := by
  classical
  intro f hf0 hfne
  set p := ringChar Fq with hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  haveI : CharP (RatFunc Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  haveI : CharP Kb p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Kb).injective p
  haveI : CharP C p := charP_of_injective_algebraMap (algebraMap Kb C).injective p
  by_contra hall
  push_neg at hall
  obtain ⟨h₀, φ, hinj, hfin⟩ := CarlitzAxSchanuel.Bridge.exists_finite_injective_powerSeries
    (C := C) 𝔭
  obtain ⟨c, hc⟩ := CarlitzAxSchanuel.Bridge.mem_range_of_forall_pow_of_finite (C := C) p φ
    hinj hfin _ hall
  rw [IsScalarTower.algebraMap_apply C (SS C n 𝔭) (LL C n 𝔭)] at hc
  have hc' := IsFractionRing.injective (SS C n 𝔭) (LL C n 𝔭) hc
  have hmem : f - MvPowerSeries.C c ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq]
    exact hc'
  have h1 := constantCoeff_eq_zero_of_mem (Ideal.IsPrime.ne_top ‹_›) hmem
  rw [map_sub, hf0, constantCoeff_C, zero_sub, neg_eq_zero] at h1
  apply hfne
  rw [hc', h1, map_zero]

end WeakZilberPink
