module

public import DrinfeldWeakZilberPink.Bridge
public import DrinfeldWeakZilberPink.Proofs.Supporting

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError false

/-!
# Supporting statements

Every hypothesis of the statements in `Main.lean` can be satisfied. The statements use only the
definitions of `Defs.lean` and are proved from the development through `Bridge.lean`.

* (a) `exists_prodModule_of`, `exists_prodModule_ranks`: a `ProdModule` (normalization and class
  data included) exists for every finite family of Drinfeld modules over `𝔽_q[T]`, so for every
  rank pattern, and `exists_prodModule_nonisogenous`: one with two non-isogenous factors.
* (b) `exists_family_fibre_dim`, `weakCIT_family_nonvacuous`: algebraic families with nonempty
  irreducible fibres of every dimension, in the form of the hypothesis `hirr` of `weakCIT`.
* (c) `exists_formalFamily_dim`: formal families of every dimension `h ≤ n`.
* (d) `exists_prodModule_bns`: the module `χ × C` of Example 3.7 (one class, `m = (q, 1)`,
  `β = (1, 1)`), which has a special subgroup that is not a sub-`Φ`-module over every
  algebraically closed `C ⊇ k̄`.
* (e) `specialChar_hyps_nonvacuous`: the hypotheses of Proposition 7.4 (Theorem E).
* (f) `exists_cinfField_kb`, `summable_expPt`, `isRestricted_expSeries`: a `C_∞`-like field
  containing `k̄` exists, `e_G(u)` converges at every point, and `e_{φ_i}(U_i)` is entire.
-/

universe u v w

namespace DrinfeldWeakZilberPink

open UnifiedDrinfeldSchanuel ProdModule
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **(c) Formal families of every dimension.** For `h ≤ n` there is a prime `𝔭` of
`C⟦X_1, …, X_n⟧` with `dim C⟦X⟧ ⧸ 𝔭 = h`. -/
theorem exists_formalFamily_dim (C : Type*) [Field C] (n h : ℕ) (hh : h ≤ n) :
    ∃ 𝔭 : Ideal (MvPowerSeries (Fin n) C), 𝔭.IsPrime ∧ ringKrullDim (SS C n 𝔭) = h :=
  WeakZilberPink.Supporting.exists_formalFamily_dim C n h hh

section Prod

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]

/-- **(a) Existence of the data of every theorem.** Every finite family of Drinfeld modules over
`𝔽_q[T]` with coefficients in `k̄` underlies a `ProdModule`. -/
theorem exists_prodModule_of {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) (hs : ∀ i, (φ i).s = 1) :
    ∃ (G : ProdModule Fq Kb) (e : Fin G.n ≃ Fin n), ∀ i, G.φ i = φ (e i) := by
  obtain ⟨G, e, he⟩ :=
    WeakZilberPink.Supporting.exists_prodModule_of (fun i => Bridge.ddToLab (φ i)) hs
  refine ⟨ProdModule.ofLab G, e, fun i => ?_⟩
  show Bridge.ddOfLab (G.φ i) = φ (e i)
  rw [he i]

/-- **(a)** A `ProdModule` with any prescribed ranks. -/
theorem exists_prodModule_ranks (n : ℕ) (r : Fin n → ℕ) (hr : ∀ i, 0 < r i) :
    ∃ (G : ProdModule Fq Kb) (e : Fin G.n ≃ Fin n), ∀ i, (G.φ i).r = r (e i) :=
  ProdModule.exists_toLab (WeakZilberPink.Supporting.exists_prodModule_ranks (Kb := Kb) n r hr)

/-- **(a)** A `ProdModule` with two non-isogenous factors (two classes). -/
theorem exists_prodModule_nonisogenous [Algebra.IsAlgebraic (RatFunc Fq) Kb] :
    ∃ G : ProdModule Fq Kb, G.n = 2 ∧ ∃ i j : Fin G.n, (G.φ i).r = 1 ∧
      (G.φ j).r = Fintype.card Fq + 1 ∧ G.cd.cls i ≠ G.cd.cls j ∧
      ¬ ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b :=
  ProdModule.exists_toLab (WeakZilberPink.Supporting.exists_prodModule_nonisogenous (Kb := Kb))

end Prod

/-- **(f) `C_∞`-like fields containing `k̄` exist.** -/
theorem exists_cinfField_kb (Fq : Type w) [Field Fq] [Fintype Fq] (Kb : Type v) [Field Kb]
    [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] :
    ∃ (K : Type (max w u)) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K) (_ : CinfField Fq K)
      (_ : Algebra Kb K), IsUltrametricDist K ∧ IsScalarTower (RatFunc Fq) Kb K := by
  obtain ⟨K, i1, i2, hC, i3, h1, h2⟩ := WeakZilberPink.Supporting.exists_cinfField_kb.{u} Fq Kb
  exact ⟨K, i1, i2, ⟨hC.ultrametric, hC.complete, hC.algClosed, hC.norm_theta, hC.norm_const⟩,
    i3, h1, h2⟩

section Analytic

variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
variable {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- **(f) Summability in `expPt`.** -/
theorem summable_expPt (u : Fin G.n → K) (i : Fin G.n) :
    Summable fun j => G.expCoeffC K i j * u i ^ ((G.φ i).Q0 ^ j) := by
  have h := WeakZilberPink.Supporting.summable_expPt G.toLab (K := K) u i
  rw [expCoeffC_toLab] at h
  exact h

/-- **(f) `e_{φ_i}(U_i)` is entire.** -/
theorem isRestricted_expSeries [IsUltrametricDist K] (i : Fin G.n) (r : Fin G.n → ℝ) :
    MvPowerSeries.IsRestricted r (G.expSeries K i) := by
  have h := WeakZilberPink.Supporting.isRestricted_expSeries G.toLab (K := K) i r
  rw [expSeries_toLab] at h
  exact h

end Analytic

section BNS

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **(d) Example 3.7.** The module `G = χ × C` with one class, `m = (q, 1)` and
`β = (1, 1)`; over every algebraically closed `C ⊇ k̄` it has a special subgroup that is not a
sub-`Φ`-module. -/
theorem exists_prodModule_bns :
    ∃ G : ProdModule Fq Kb, G.n = 2 ∧ ∃ i j : Fin G.n, i ≠ j ∧
      (G.φ i).r = Fintype.card Fq ∧ (G.φ j).r = 1 ∧
      (¬ ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b) ∧
      G.cd.cls i = G.cd.cls j ∧ G.m i = Fintype.card Fq ∧ 1 < G.m i ∧ G.m j = 1 ∧
      G.β i = 1 ∧ G.β j = 1 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
        ∃ H : Set (Fin G.n → C), G.IsSpecial C H ∧ ¬ G.IsSubModule C H := by
  obtain ⟨G, hG⟩ := ProdModule.exists_toLab (WeakZilberPink.Supporting.exists_prodModule_bns.{u}
    (Fq := Fq) (Kb := Kb))
  refine ⟨G, ?_⟩
  wzp_bridge
  exact hG

end BNS

section Families

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **(b) Algebraic families with nonempty irreducible fibres of every dimension.** -/
theorem exists_family_fibre_dim (K₀ : Type*) [Field K₀] (m d : ℕ) (hd : d ≤ Fintype.card ι) :
    ∃ I : Ideal (MvPolynomial (ι ⊕ Fin m) K₀), ∀ (C : Type u) [Field C] [IsAlgClosed C]
      [Algebra K₀ C] (c : Fin m → C),
      (fibre I c).Nonempty ∧ IsIrred (fibre I c) ∧ varDim (fibre I c) = (d : WithBot ℕ∞) :=
  WeakZilberPink.Supporting.exists_family_fibre_dim.{u} K₀ m d hd

/-- **(b) The hypothesis `hirr` of `weakCIT` and `optimal` is satisfiable** for every `G`, every
parameter space and every fibre dimension `d ≤ n`. -/
theorem weakCIT_family_nonvacuous {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) {m : ℕ} (IP : Ideal (MvPolynomial (Fin m) Kb)) (d : ℕ)
    (hd : d ≤ G.n) :
    ∃ IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb),
      (∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        varDim (fibre IU p) = (d : WithBot ℕ∞) :=
  WeakZilberPink.Supporting.weakCIT_family_nonvacuous.{u} G.toLab IP d hd

end Families

/-- **(e) The hypotheses of Proposition 7.4 are satisfiable.** -/
theorem specialChar_hyps_nonvacuous (Fq : Type w) [Field Fq] [Fintype Fq] :
    (∃ (K : Type w) (_ : Field K) (_ : IsAlgClosed K), Nonempty (Algebra Fq K)) ∧
    ∀ (K : Type*) [Field K] [IsAlgClosed K] [Algebra Fq K],
      (hyperbolaSq K).Nonempty ∧
      ∃ J X : ℕ → Set (Fin 4 → K), Function.Injective J ∧
        ∀ j, IsSubModSpecialChar (Fq := Fq) (J j) ∧ J j ≠ Set.univ ∧
          IsComponentOf (X j) (hyperbolaSq K ∩ transl 0 (J j)) ∧
          (![1, 1, 1, 1] : Fin 4 → K) ∈ X j ∧
          varDim (hyperbolaSq K) + varDim (J j) < varDim (X j) + 4 := by
  refine ⟨(WeakZilberPink.Supporting.specialChar_hyps_nonvacuous.{w, 0} Fq).1, fun K _ _ _ => ?_⟩
  have h := (WeakZilberPink.Supporting.specialChar_hyps_nonvacuous Fq).2 K
  wzp_bridge
  exact h

end

end DrinfeldWeakZilberPink
