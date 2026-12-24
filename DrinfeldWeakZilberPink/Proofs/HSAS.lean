module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Infra.AddTail
public import DrinfeldWeakZilberPink.Foundations.FormalASProof

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `thm:HSAS`: Ax-Schanuel for Hasse-Schmidt fields

Manuscript `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:HSAS` and its
proof (Section "Ax-Schanuel for Hasse-Schmidt fields"). Task A3 of
`goals/weak-zilber-pink/STATEMENTS.md` §4.

The proof follows the manuscript. Let `(K, D)` be a Hasse-Schmidt field, `Ω` an algebraic closure
of `K`, `ξ = D(x) - x ∈ t Ω⟦t⟧^n` and `S = Ω⟦X⟧ / 𝔭` with `𝔭` the kernel of the substitution
`X ↦ ξ`, a formal family over `Ω`.

* `rank_le_ringKrullDim_quot`: `dim S ≥ ρ`, the rank of the linear parts of `ξ`. The manuscript
  counts lengths. Here: Krull's height theorem for `S → Ω⟦t⟧` (`Ideal.height_le_height_add_of_liesOver`)
  and Nakayama, which shows that the maximal ideal of `Ω⟦t⟧` is generated, modulo the image of the
  maximal ideal of `S`, by `h - ρ` linear forms.
* `relSysModConst_dim_le`: every relation `c` of `ξ` gives `ℓ_c(x) ∈ F`, since the `m_i` are powers
  of `p` (or `0`) and the coefficients of `ℓ_c` are constants. So `dim L_F(x) ≤ dim L_ξ`. (The
  manuscript proves equality; one inclusion suffices.)
* `algIndep_transfer`: an algebraic relation over `F` among the `(x, z)` gives, after applying `D`,
  a nonzero algebraic relation over `Ω` among `(ξ, e_G(ξ))`, because `D(z) = z + e_G(ξ)` (the
  exponential pair condition) and `D(f) = f` on `F`.

The formal Ax-Schanuel theorem `thm:formalAS` is used as a black box: `HSAS_of` takes it as a
hypothesis (its statement is the frozen `formalAS G hP hT`, partially applied), and `HSAS_proof`
(the frozen type of `HSAS`) supplies `formalAS_proof`. The lemmas `lem:HSE` and `lem:HSformal`
are not needed for `thm:HSAS` itself (the exponential pair is a hypothesis).
-/

namespace WeakZilberPink

open DenisAxSchanuel MvPowerSeries

noncomputable section

universe u v

/-! ### 1. Power series over a field -/

section PowerSeries

variable {k : Type*} [Field k] {h : ℕ}

/-- A power series without constant term is `∑ X_i g_i`, with `g_i(0)` the coefficient of `X_i`. -/
theorem exists_sum_X_mul (f : MvPowerSeries (Fin h) k) (hf : constantCoeff f = 0) :
    ∃ g : Fin h → MvPowerSeries (Fin h) k, f = ∑ i, X i * g i ∧
      ∀ i, constantCoeff (g i) = coeff (Finsupp.single i 1) f := by
  classical
  let P : Fin h → (Fin h →₀ ℕ) → Prop := fun i d => d i ≠ 0 ∧ ∀ j < i, d j = 0
  let g : Fin h → MvPowerSeries (Fin h) k := fun i e =>
    if P i (e + Finsupp.single i 1) then coeff (e + Finsupp.single i 1) f else 0
  have hcoef : ∀ i d, coeff d (X i * g i) = if P i d then coeff d f else 0 := by
    intro i d
    rw [show (X i : MvPowerSeries (Fin h) k) = monomial (Finsupp.single i 1) 1 from rfl,
      coeff_monomial_mul]
    by_cases hd : Finsupp.single i 1 ≤ d
    · rw [if_pos hd, one_mul]
      have : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le hd
      show (if P i (d - Finsupp.single i 1 + Finsupp.single i 1) then
        coeff (d - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
      rw [this]
    · rw [if_neg hd]
      have : ¬ P i d := fun h => hd (by
        intro j
        by_cases hj : j = i
        · subst hj; simpa using Nat.one_le_iff_ne_zero.mpr h.1
        · simp [Finsupp.single_apply, Ne.symm hj])
      rw [if_neg this]
  refine ⟨g, ?_, fun i => ?_⟩
  · ext d
    rw [map_sum]
    simp only [hcoef]
    by_cases hd : d = 0
    · subst hd
      simp only [P]
      rw [Finset.sum_eq_zero (fun i _ => if_neg (fun h => h.1 rfl))]
      simpa using hf
    · have hne : (Finset.univ.filter fun i => d i ≠ 0).Nonempty := by
        by_contra h
        apply hd
        ext i
        by_contra hi
        exact h ⟨i, by simpa using hi⟩
      set i0 := (Finset.univ.filter fun i => d i ≠ 0).min' hne with hi0
      have hP : P i0 d := by
        refine ⟨?_, fun j hj => ?_⟩
        · have := Finset.min'_mem _ hne
          simpa [hi0] using this
        · by_contra hj0
          have : j ∈ (Finset.univ.filter fun i => d i ≠ 0) := by simpa using hj0
          exact absurd (Finset.min'_le _ _ this) (by simpa [hi0] using hj)
      rw [Finset.sum_eq_single i0]
      · rw [if_pos hP]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨hj1, hj2⟩
        rcases lt_or_gt_of_ne hj with h | h
        · exact hj1 (hP.2 j h)
        · exact hP.1 (hj2 i0 h)
      · intro h; exact absurd (Finset.mem_univ i0) h
  · have hPi : P i (0 + Finsupp.single i 1) := by
      refine ⟨by simp, fun j hj => ?_⟩
      simp [Finsupp.single_apply, (ne_of_lt hj).symm]
    rw [← coeff_zero_eq_constantCoeff_apply]
    show (if P i (0 + Finsupp.single i 1) then coeff (0 + Finsupp.single i 1) f else 0) = _
    rw [if_pos hPi, zero_add]

/-- The maximal ideal of `k⟦t⟧` is generated by the variables. -/
theorem maximalIdeal_mvPowerSeries :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin h) k) = Ideal.span (Set.range X) := by
  apply le_antisymm
  · intro f hf
    have hf0 : constantCoeff f = 0 := by
      by_contra h0
      exact hf (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0))
    obtain ⟨g, hg, -⟩ := exists_sum_X_mul f hf0
    rw [hg]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff]
    simp

/-- `h ≤ dim k⟦t_1, …, t_h⟧`. -/
theorem le_ringKrullDim_mvPowerSeries :
    (h : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin h) k) := by
  induction h with
  | zero => simpa using (ringKrullDim_nonneg_of_nontrivial (R := MvPowerSeries (Fin 0) k))
  | succ m ih =>
    have h1 := ringKrullDim_succ_le_ringKrullDim_powerseries (R := MvPowerSeries (Fin m) k)
    have h2 : ringKrullDim (MvPowerSeries (Fin (m + 1)) k) =
        ringKrullDim (PowerSeries (MvPowerSeries (Fin m) k)) :=
      ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv k m).toRingEquiv
    rw [h2]
    refine le_trans ?_ h1
    push_cast
    exact add_le_add_left ih 1

end PowerSeries

/-! ### 2. The dimension of the formal family of `ξ` -/

/-- **Linear algebra and Nakayama.** If `J ⊆ Ω⟦t⟧` contains the images `ξ_i` of the `w_i`, the
maximal ideal of `Ω⟦t⟧` is generated modulo `J` by `h - ρ` elements of it, with `ρ` the rank of
the linear parts of the `w_i`. -/
theorem exists_maximalIdeal_le_sup {K Ω : Type*} [Field K] [Field Ω] (φ : K →+* Ω) {n h : ℕ}
    (w : Fin n → MvPowerSeries (Fin h) K) (hw : ∀ i, constantCoeff (w i) = 0)
    (J : Ideal (MvPowerSeries (Fin h) Ω)) (hJ : ∀ i, MvPowerSeries.map φ (w i) ∈ J) :
    ∃ T : Set (MvPowerSeries (Fin h) Ω), T.Finite ∧
      T.ncard + (Matrix.of fun (i : Fin n) (k : Fin h) => coeff (Finsupp.single k 1) (w i)).rank
        ≤ h ∧
      T ⊆ (IsLocalRing.maximalIdeal (MvPowerSeries (Fin h) Ω) : Set _) ∧
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin h) Ω) ≤ J ⊔ Ideal.span T := by
  classical
  set M := Matrix.of fun (i : Fin n) (k : Fin h) => coeff (Finsupp.single k 1) (w i) with hM
  set V : Submodule K (Fin h → K) := Submodule.span K (Set.range M.row) with hV
  obtain ⟨V', hVV'⟩ := Submodule.exists_isCompl V
  have hfr : Module.finrank K V + Module.finrank K V' = h := by
    rw [Submodule.finrank_add_eq_of_isCompl hVV', Module.finrank_fin_fun]
  set b := Module.finBasis K V' with hb
  let lin : (Fin h → Ω) → MvPowerSeries (Fin h) Ω := fun u => ∑ k, MvPowerSeries.C (u k) * X k
  have coeff_lin : ∀ u l, coeff (Finsupp.single l 1) (lin u) = u l := by
    intro u l
    simp only [lin, map_sum, coeff_C_mul, coeff_X]
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      rw [if_neg (fun h => hk ((Finsupp.single_left_inj one_ne_zero).1 h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  have cc_lin : ∀ u, constantCoeff (lin u) = 0 := by
    intro u
    simp [lin, map_sum]
  set lv : Fin (Module.finrank K V') → MvPowerSeries (Fin h) Ω :=
    fun j => lin (fun k => φ ((b j : Fin h → K) k)) with hlv
  have hmax : ∀ f : MvPowerSeries (Fin h) Ω, constantCoeff f = 0 →
      f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin h) Ω) := by
    intro f hf
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, hf]
    exact not_isUnit_zero
  refine ⟨Set.range lv, Set.finite_range _, ?_, ?_, ?_⟩
  · have h1 : (Set.range lv).ncard ≤ Module.finrank K V' := by
      have := Set.ncard_image_le (f := lv) (Set.finite_univ (α := Fin (Module.finrank K V')))
      simpa [Set.image_univ] using this
    rw [Matrix.rank_eq_finrank_span_row, ← hV]
    omega
  · rintro _ ⟨j, rfl⟩
    exact hmax _ (cc_lin _)
  · set P := IsLocalRing.maximalIdeal (MvPowerSeries (Fin h) Ω)
    have hPfg : (P : Submodule (MvPowerSeries (Fin h) Ω) (MvPowerSeries (Fin h) Ω)).FG :=
      IsNoetherian.noetherian _
    refine Submodule.le_of_le_smul_of_le_jacobson (I := P) hPfg ?_ ?_
    · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    · have hPs : P = Ideal.span (Set.range X) := maximalIdeal_mvPowerSeries
      conv_lhs => rw [hPs]
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      -- decompose the unit vector `e_k`
      have hek : (Pi.single k 1 : Fin h → K) ∈ V ⊔ V' := by rw [hVV'.sup_eq_top]; trivial
      obtain ⟨v, hv, v', hv', hvv'⟩ := Submodule.mem_sup.1 hek
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hv
      have hv'b := b.sum_repr ⟨v', hv'⟩
      set β := b.repr ⟨v', hv'⟩
      set E : MvPowerSeries (Fin h) Ω := X k -
        ∑ i, MvPowerSeries.C (φ (a i)) * MvPowerSeries.map φ (w i) -
        ∑ j, MvPowerSeries.C (φ (β j)) * lv j with hE
      have hcoef : ∀ l : Fin h, (Pi.single k 1 : Fin h → K) l =
          ∑ i, a i * M i l + ∑ j, β j * (b j : Fin h → K) l := by
        intro l
        rw [← hvv', Pi.add_apply, ← ha]
        have h2 := congrArg (fun u : V' => (u : Fin h → K) l) hv'b
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at h2
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row]
        rw [h2]
      have hE0 : constantCoeff E = 0 := by
        simp [hE, map_sum, MvPowerSeries.constantCoeff_map, hw, hlv, cc_lin]
      have hE1 : ∀ l, coeff (Finsupp.single l 1) E = 0 := by
        intro l
        have hl := congrArg φ (hcoef l)
        simp only [hE, map_sub, map_sum, coeff_C_mul, coeff_map, hlv, coeff_lin, coeff_X] at hl ⊢
        rw [map_add, map_sum, map_sum] at hl
        simp only [map_mul, hM, Matrix.of_apply] at hl
        rw [sub_sub, ← hl, sub_eq_zero]
        by_cases hlk : l = k
        · subst hlk; simp
        · rw [if_neg (fun h => hlk ((Finsupp.single_left_inj one_ne_zero).1 h)),
            Pi.single_eq_of_ne hlk, map_zero]
      obtain ⟨g, hg, hg0⟩ := exists_sum_X_mul E hE0
      have hEP : E ∈ P • P := by
        rw [hg, Ideal.smul_eq_mul]
        refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul ?_ ?_
        · exact hmax _ (by simp)
        · exact hmax _ (by rw [hg0, hE1])
      have hXk : X k = (∑ i, MvPowerSeries.C (φ (a i)) * MvPowerSeries.map φ (w i) +
          ∑ j, MvPowerSeries.C (φ (β j)) * lv j) + E := by
        rw [hE]; ring
      rw [hXk]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
        (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))) (Submodule.mem_sup_right hEP)
      · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hJ i)
      · exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- **Dimension bound.** Let `w ∈ K⟦t_1,…,t_h⟧^n` be without constant terms, `ξ` its image over a
field `Ω ⊇ K` and `S = Ω⟦X⟧ / ker(X ↦ ξ)`. Then `dim S` is at least the rank of the matrix of the
linear parts of `w`. -/
theorem rank_le_ringKrullDim_quot {K Ω : Type*} [Field K] [Field Ω] (φ : K →+* Ω) {n h : ℕ}
    (w : Fin n → MvPowerSeries (Fin h) K) (hw : ∀ i, constantCoeff (w i) = 0)
    (hξ : HasSubst (fun i => MvPowerSeries.map φ (w i))) :
    ((Matrix.of fun (i : Fin n) (k : Fin h) => coeff (Finsupp.single k 1) (w i)).rank :
        WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin n) Ω ⧸ RingHom.ker (substAlgHom (R := Ω) hξ)) := by
  classical
  set ρ := (Matrix.of fun (i : Fin n) (k : Fin h) => coeff (Finsupp.single k 1) (w i)).rank
  set Φ := substAlgHom (R := Ω) hξ with hΦ
  set 𝔭 : Ideal (MvPowerSeries (Fin n) Ω) := RingHom.ker Φ with h𝔭
  let ι' : (MvPowerSeries (Fin n) Ω ⧸ 𝔭) →ₐ[Ω] MvPowerSeries (Fin h) Ω :=
    Ideal.Quotient.liftₐ 𝔭 Φ (fun a ha => ha)
  letI : Algebra (MvPowerSeries (Fin n) Ω ⧸ 𝔭) (MvPowerSeries (Fin h) Ω) :=
    ι'.toRingHom.toAlgebra
  set P := IsLocalRing.maximalIdeal (MvPowerSeries (Fin h) Ω) with hP
  set p := P.comap (algebraMap (MvPowerSeries (Fin n) Ω ⧸ 𝔭) (MvPowerSeries (Fin h) Ω)) with hp
  have : P.LiesOver p := ⟨rfl⟩
  have hmain := Ideal.height_le_height_add_of_liesOver p P
  set J := p.map (algebraMap (MvPowerSeries (Fin n) Ω ⧸ 𝔭) (MvPowerSeries (Fin h) Ω)) with hJdef
  have hJ : ∀ i, MvPowerSeries.map φ (w i) ∈ J := by
    intro i
    have h1 : algebraMap (MvPowerSeries (Fin n) Ω ⧸ 𝔭) (MvPowerSeries (Fin h) Ω)
        (Ideal.Quotient.mk 𝔭 (X i)) = MvPowerSeries.map φ (w i) := by
      show Φ (X i) = _
      rw [hΦ, substAlgHom_X]
    rw [← h1]
    apply Ideal.mem_map_of_mem
    show algebraMap (MvPowerSeries (Fin n) Ω ⧸ 𝔭) (MvPowerSeries (Fin h) Ω) _ ∈ P
    rw [h1, hP, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_map, hw, map_zero]
    exact not_isUnit_zero
  obtain ⟨Ts, hTfin, hTcard, hTP, hPle⟩ := exists_maximalIdeal_le_sup φ w hw J hJ
  set P' := P.map (Ideal.Quotient.mk J) with hP'def
  have hJP : J ≤ P := Ideal.map_le_iff_le_comap.2 le_rfl
  have hP'prime : P'.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hJP)
  have hP'le : P' ≤ Ideal.span (Ideal.Quotient.mk J '' Ts) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hPle hf)
    rw [Ideal.mem_comap, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add]
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) hz
    rwa [Ideal.map_span] at this
  have hspan_ne : Ideal.span (Ideal.Quotient.mk J '' Ts) ≠ ⊤ := by
    intro htop
    apply hP'prime.ne_top
    rw [eq_top_iff, ← htop, Ideal.span_le]
    rintro _ ⟨t, ht, rfl⟩
    exact Ideal.mem_map_of_mem _ (hTP ht)
  have hP'h : P'.height ≤ Ts.ncard := by
    calc P'.height ≤ (Ideal.span (Ideal.Quotient.mk J '' Ts)).height := Ideal.height_mono hP'le
      _ ≤ (Ideal.span (Ideal.Quotient.mk J '' Ts)).spanFinrank :=
          Ideal.height_le_spanFinrank _ hspan_ne
      _ ≤ (Ideal.Quotient.mk J '' Ts).ncard := by
          exact_mod_cast Submodule.spanFinrank_span_le_ncard_of_finite (hTfin.image _)
      _ ≤ Ts.ncard := by exact_mod_cast Set.ncard_image_le hTfin
  have hPh : (h : ℕ∞) ≤ P.height := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := MvPowerSeries (Fin h) Ω)
    have h2 := le_ringKrullDim_mvPowerSeries (k := Ω) (h := h)
    rw [← h1] at h2
    exact_mod_cast h2
  have hρ : (ρ : ℕ∞) ≤ p.height := by
    have h3 : ((ρ : ℕ∞) + Ts.ncard) ≤ p.height + Ts.ncard := by
      calc ((ρ : ℕ∞) + Ts.ncard) ≤ (h : ℕ∞) := by exact_mod_cast (by omega : ρ + Ts.ncard ≤ h)
        _ ≤ P.height := hPh
        _ ≤ p.height + P'.height := hmain
        _ ≤ p.height + Ts.ncard := add_le_add_right hP'h _
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h3
  calc (ρ : WithBot ℕ∞) ≤ (p.height : WithBot ℕ∞) := by exact_mod_cast hρ
    _ ≤ ringKrullDim (MvPowerSeries (Fin n) Ω ⧸ 𝔭) := Ideal.height_le_ringKrullDim_of_isPrime

/-! ### 3. Substituting into the exponential -/

/-- Substitution of `ξ` (without constant terms) into `e(X_i)` is `e(ξ_i)`. -/
theorem subst_addX {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] [PerfectRing Ω p]
    {s : ℕ} (hs : 1 ≤ s) {n h : ℕ} (a : ℕ → Ω) (i : Fin n)
    (ξ : Fin n → MvPowerSeries (Fin h) Ω) (hξ : HasSubst ξ) (hξ0 : ∀ i, constantCoeff (ξ i) = 0) :
    subst ξ (DenisAxSchanuel.addX (p ^ s) a i) = WeakZilberPink.addSubst (p ^ s) a (ξ i) := by
  classical
  have hp : p.Prime := Fact.out
  have hQ : 2 ≤ p ^ s := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
  have hadd : DenisAxSchanuel.addX (p ^ s) a i = addVar (p ^ s) a i := by
    funext m
    unfold DenisAxSchanuel.addX addVar
    congr
  ext α
  set N := α.degree + 1 with hN
  set a' : ℕ → Ω := fun j => (iterateFrobeniusEquiv Ω p (s * N)).symm (a (j + N))
  have h0 : constantCoeff (addVar (p ^ s) a' i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    refine coeff_addVar_of_not a' i ?_
    rintro ⟨k, hk⟩
    have := congrArg (fun d : Fin n →₀ ℕ => d i) hk
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at this
    exact (pow_ne_zero k (by omega : p ^ s ≠ 0)) this.symm
  have hT : constantCoeff (subst ξ (addVar (p ^ s) a' i)) = 0 :=
    constantCoeff_subst_eq_zero hξ hξ0 h0
  have hlt : α.degree < (p ^ s) ^ N := by
    calc α.degree < N := by omega
      _ < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ (p ^ s) ^ N := Nat.pow_le_pow_left hQ N
  rw [hadd, addVar_eq_head_add_pow p hs a i N, ← substAlgHom_apply hξ, map_add, map_sum, map_pow,
    substAlgHom_apply, map_add, coeff_pow_eq_zero_of_degree_lt hT _ α hlt, add_zero,
    coeff_addSubst_eq_sum_range hQ a (hξ0 i) α (le_refl N), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hC : (MvPowerSeries.C (a j) : MvPowerSeries (Fin n) Ω) = algebraMap Ω _ (a j) := rfl
  rw [map_mul, map_pow, substAlgHom_X, hC, AlgHom.commutes]
  exact coeff_C_mul _ _ _

/-- `map` commutes with additive substitution. -/
theorem map_addSubst_hs {K Ω : Type*} [Field K] [Field Ω] (φ : K →+* Ω) {h : ℕ} (Q : ℕ) (c : ℕ → K)
    (w : MvPowerSeries (Fin h) K) :
    MvPowerSeries.map φ (WeakZilberPink.addSubst Q c w) =
      WeakZilberPink.addSubst Q (fun j => φ (c j)) (MvPowerSeries.map φ w) := by
  ext α
  simp only [coeff_map, coeff_addSubst, map_sum, map_mul, ← map_pow]

/-! ### 4. Transfer of algebraic independence -/

/-- An algebraic relation over `F` among the `y_j` gives one over `Ω` among the `g_j`, when a
ring map `Θ : K → Ω⟦t⟧` fixes `F` and sends `y_j` to `y_j + ι'(g_j)` for an injective
`ι' : S → Ω⟦t⟧`. -/
theorem algIndep_transfer {K Ω S : Type*} [Field K] [Field Ω] [CommRing S] [IsDomain S]
    [Algebra Ω S] {h : ℕ} {ι : Type*} (F : Subfield K) (φ : K →+* Ω)
    (Θ : K →+* MvPowerSeries (Fin h) Ω) (ι' : S →ₐ[Ω] MvPowerSeries (Fin h) Ω)
    (hι' : Function.Injective ι') (hΘF : ∀ f ∈ F, Θ f = MvPowerSeries.C (φ f))
    (y : ι → K) (g : ι → S) (hy : ∀ j, Θ (y j) = MvPowerSeries.C (φ (y j)) + ι' (g j))
    (hind : AlgebraicIndependent Ω (fun j => algebraMap S (FractionRing S) (g j))) :
    AlgebraicIndependent F y := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  set φF : F →+* Ω := φ.comp F.subtype with hφF
  set G : ι → MvPolynomial ι Ω :=
    fun j => MvPolynomial.C (φ (y j)) + MvPolynomial.X j with hG
  set Q : MvPolynomial ι Ω := MvPolynomial.aeval G (MvPolynomial.map φF P) with hQdef
  have hcompF : Θ.comp (algebraMap F K) = (algebraMap Ω (MvPowerSeries (Fin h) Ω)).comp φF := by
    refine RingHom.ext fun f => ?_
    simp only [RingHom.comp_apply]
    exact hΘF f f.2
  have h1 : ι' (MvPolynomial.aeval g Q) = Θ (MvPolynomial.aeval y P) := by
    rw [hQdef, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    have hj : (fun j => (MvPolynomial.aeval fun i => ι' (g i)) (G j)) = fun j => Θ (y j) := by
      funext j
      rw [hy j, hG]
      simp only [map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      rfl
    rw [hj, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def,
      MvPolynomial.hom_eval₂, hcompF]
  have h2 : MvPolynomial.aeval g Q = 0 := hι' (by rw [h1, hP, map_zero, map_zero])
  have h3 : Q = 0 := by
    apply (algebraicIndependent_iff.1 hind) Q
    rw [show (fun j => algebraMap S (FractionRing S) (g j)) = algebraMap S (FractionRing S) ∘ g
      from rfl, MvPolynomial.aeval_algebraMap_apply, h2, map_zero]
  have h4 : MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (φ (y j))) Q =
      MvPolynomial.map φF P := by
    rw [hQdef, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hj : (fun j => (MvPolynomial.aeval
        (fun j => MvPolynomial.X j - MvPolynomial.C (φ (y j)))) (G j)) =
        fun j => (MvPolynomial.X j : MvPolynomial ι Ω) := by
      funext j
      simp only [hG, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      ring
    rw [hj, MvPolynomial.aeval_X_left_apply]
  rw [h3, map_zero] at h4
  exact MvPolynomial.map_injective φF φF.injective (by rw [← h4, map_zero])

/-! ### 5. The theorem -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace ProdModule

variable (G : ProdModule Fq Kb)

omit [IsAlgClosed Kb] in
/-- The inseparable degrees `m_i` are `0` or powers of the characteristic. -/
theorem m_eq_zero_or_pow (i : Fin G.n) : G.m i = 0 ∨ ∃ k : ℕ, G.m i = ringChar Fq ^ k := by
  classical
  rw [ProdModule.m, (G.N i).m_eq]
  set E := endField (G.φ i)
  set p := ringChar Fq
  obtain ⟨k, hp, -⟩ := FiniteField.card Fq p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (RatFunc Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  set L := separableClosure (RatFunc Fq) E
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) L).injective p
  have : ExpChar L p := ExpChar.prime hp
  have : Algebra.IsAlgebraic (RatFunc Fq) E := inferInstance
  have : IsPurelyInseparable L E := separableClosure.isPurelyInseparable _ _
  show Module.finrank L E = 0 ∨ ∃ k : ℕ, Module.finrank L E = p ^ k
  by_cases hfin : FiniteDimensional L E
  · exact Or.inr (IsPurelyInseparable.finrank_eq_pow L E p)
  · have : Module.Free L E := Module.Free.of_divisionRing L E
    exact Or.inl (Module.finrank_of_not_finite hfin)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A relation system with larger relation spaces has smaller `L`. -/
theorem RelSys.dim_le_of_le (R R' : G.RelSys) (hle : ∀ lam, R.R lam ≤ R'.R lam) :
    R'.dim ≤ R.dim := by
  unfold RelSys.dim
  apply Submodule.finrank_mono
  unfold RelSys.subspace
  exact iInf_mono fun lam => biInf_mono fun c hc => hle lam hc

/-- `ξ = D(x) - x` over `Ω`. -/
def xi {K : Type*} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h) (Ω : Type*) [Field Ω]
    [Algebra K Ω] (x : Fin G.n → K) : Fin G.n → MvPowerSeries (Fin h) Ω :=
  fun i => MvPowerSeries.map (algebraMap K Ω) (H (x i) - MvPowerSeries.C (x i))

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem constantCoeff_xi {K : Type*} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (Ω : Type*) [Field Ω] [Algebra K Ω] (x : Fin G.n → K) (i : Fin G.n) :
    constantCoeff (G.xi H Ω x i) = 0 := by
  rw [ProdModule.xi, MvPowerSeries.constantCoeff_map, H.constantCoeff_sub_C, map_zero]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem hasSubst_xi {K : Type*} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (Ω : Type*) [Field Ω] [Algebra K Ω] (x : Fin G.n → K) : HasSubst (G.xi H Ω x) :=
  ⟨fun i => by rw [G.constantCoeff_xi]; exact IsNilpotent.zero, fun _ => Set.toFinite _⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem form_apply_hsas {A : Type*} [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    G.form A lam c v = ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) * v i.1 := by
  simp [form, LinearMap.sum_apply, Algebra.smul_def]

omit [IsAlgClosed Kb] in
/-- **Relations of `ξ` are relations of `x` modulo constants.** -/
theorem relSysModConst_dim_le {K : Type*} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra Kb Ω] [IsScalarTower Kb K Ω] (x : Fin G.n → K) :
    (G.relSysModConst H x).dim ≤
      (G.relSysOf (G.xS Ω (RingHom.ker (substAlgHom (R := Ω) (G.hasSubst_xi H Ω x))))).dim := by
  classical
  set p := ringChar Fq with hpdef
  obtain ⟨k, hp, -⟩ := FiniteField.card Fq p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (RatFunc Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  have : CharP Kb p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Kb).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Kb K).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP (MvPowerSeries (Fin h) Ω) p :=
    charP_of_injective_algebraMap (algebraMap Ω (MvPowerSeries (Fin h) Ω)).injective p
  have hξ := G.hasSubst_xi H Ω x
  set Φ := substAlgHom (R := Ω) hξ with hΦ
  set 𝔭 : Ideal (MvPowerSeries (Fin G.n) Ω) := RingHom.ker Φ with h𝔭
  let ι' : SS Ω G.n 𝔭 →ₐ[Ω] MvPowerSeries (Fin h) Ω :=
    Ideal.Quotient.liftₐ 𝔭 Φ (fun a ha => ha)
  have hι'mk : ∀ a, ι' (Ideal.Quotient.mk 𝔭 a) = Φ a := fun a => rfl
  let Ψ : K →+* MvPowerSeries (Fin h) Ω :=
    (MvPowerSeries.map (algebraMap K Ω)).comp H.toRingHom
  have hΨ : ∀ f, Ψ f = MvPowerSeries.map (algebraMap K Ω) (H f) := fun f => rfl
  have hΨx : ∀ i, Ψ (x i) = MvPowerSeries.C (algebraMap K Ω (x i)) + G.xi H Ω x i := by
    intro i
    rw [hΨ, ProdModule.xi, ← map_C, ← map_add, add_sub_cancel]
  have hΨb : ∀ r : Kb, Ψ (algebraMap Kb K r) = MvPowerSeries.C (algebraMap Kb Ω r) := by
    intro r
    rw [hΨ, H.map_algebraMap, map_C, ← IsScalarTower.algebraMap_apply]
  have hι'b : ∀ r : Kb, ι' (algebraMap Kb (SS Ω G.n 𝔭) r) =
      MvPowerSeries.C (algebraMap Kb Ω r) := by
    intro r
    rw [IsScalarTower.algebraMap_apply Kb Ω (SS Ω G.n 𝔭), AlgHom.commutes]
    rfl
  have hι'x : ∀ i, ι' (G.xS Ω 𝔭 i) = G.xi H Ω x i := by
    intro i
    rw [ProdModule.xS, hι'mk, hΦ, substAlgHom_apply, subst_X hξ]
  -- `(b + ξ)^m - ξ^m` is constant
  have key : ∀ i, ∃ κ : Ω, (MvPowerSeries.C (algebraMap K Ω (x i)) + G.xi H Ω x i) ^ G.m i =
      G.xi H Ω x i ^ G.m i + MvPowerSeries.C κ := by
    intro i
    rcases G.m_eq_zero_or_pow i with h0 | ⟨e, he⟩
    · exact ⟨0, by rw [h0, pow_zero, pow_zero, map_zero, add_zero]⟩
    · refine ⟨algebraMap K Ω (x i) ^ G.m i, ?_⟩
      rw [he, add_pow_char_pow, map_pow, add_comm]
  choose κ hκ using key
  apply RelSys.dim_le_of_le
  intro lam
  apply Submodule.span_mono
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  rw [H.mem_constField]
  set ℓ := G.form K lam c (G.nu x) with hℓ
  have hY : ι' (G.form (SS Ω G.n 𝔭) lam c (G.nu (G.xS Ω 𝔭))) = 0 := by rw [hc, map_zero]
  have hΨℓ : Ψ ℓ = ι' (G.form (SS Ω G.n 𝔭) lam c (G.nu (G.xS Ω 𝔭))) +
      MvPowerSeries.C (∑ i : G.Idx lam, algebraMap Kb Ω (c i : Kb) *
        (algebraMap Kb Ω (G.β i.1) * κ i.1)) := by
    rw [hℓ, form_apply_hsas, form_apply_hsas, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ProdModule.nu, map_mul, map_pow, hΨb, hι'b, hΨx, hι'x, hκ]
    ring
  rw [hY, zero_add] at hΨℓ
  have hc0 : algebraMap K Ω ℓ = ∑ i : G.Idx lam, algebraMap Kb Ω (c i : Kb) *
      (algebraMap Kb Ω (G.β i.1) * κ i.1) := by
    have := congrArg MvPowerSeries.constantCoeff hΨℓ
    rwa [hΨ, MvPowerSeries.constantCoeff_map, H.constantCoeff_apply, constantCoeff_C] at this
  rw [← hc0, hΨ, ← map_C] at hΨℓ
  ext α
  have := congrArg (coeff α) hΨℓ
  rw [coeff_map, coeff_map] at this
  exact (algebraMap K Ω).injective this

/-- The type of `thm:formalAS` (frozen `formalAS hP hT G`), as a hypothesis. -/
def FormalASHyp : Prop :=
  ∀ {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (h : ℕ), (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.relSysOf (G.xS C 𝔭)).dim ∧
      AlgebraicIndependent C (fun j : s => G.graphL C 𝔭 j.1)

omit [IsAlgClosed Kb] in
/-- **`thm:HSAS`**, from the formal Ax-Schanuel theorem `thm:formalAS`. -/
theorem HSAS_of (hAS : FormalASHyp.{u} G)
    {K : Type u} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (x z : Fin G.n → K) (hxz : G.IsExpPair H x z) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = H.jacRank x + (G.relSysModConst H x).dim ∧
      AlgebraicIndependent H.constField (fun j : s => Sum.elim x z j.1) := by
  classical
  let Ω := AlgebraicClosure K
  -- characteristic
  set p := ringChar Fq with hpdef
  obtain ⟨k, hp, hcard⟩ := FiniteField.card Fq p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (RatFunc Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  have : CharP Kb p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Kb).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Kb K).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hξ := G.hasSubst_xi H Ω x
  set Φ := substAlgHom (R := Ω) hξ with hΦ
  set 𝔭 : Ideal (MvPowerSeries (Fin G.n) Ω) := RingHom.ker Φ with h𝔭
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  -- the dimension
  have hdim : (H.jacRank x : WithBot ℕ∞) ≤ ringKrullDim (SS Ω G.n 𝔭) := by
    have h1 := rank_le_ringKrullDim_quot (algebraMap K Ω)
      (fun i => H (x i) - MvPowerSeries.C (x i)) (fun i => H.constantCoeff_sub_C _) hξ
    have h2 : H.jacRank x = (Matrix.of fun (i : Fin G.n) (k : Fin h) =>
        coeff (Finsupp.single k 1) (H (x i) - MvPowerSeries.C (x i))).rank := by
      unfold HSStructure.jacRank
      congr 1
      ext i k
      simp only [Matrix.of_apply, HSStructure.delta_apply, map_sub, coeff_C,
        Finsupp.single_ne_zero.2 one_ne_zero, ite_false, sub_zero]
    rw [h2]
    exact h1
  obtain ⟨s, hs, hind⟩ := hAS 𝔭 (H.jacRank x) hdim
  have hle : (G.relSysModConst H x).dim ≤ (G.relSysOf (G.xS Ω 𝔭)).dim :=
    G.relSysModConst_dim_le H Ω x
  obtain ⟨s', hs's, hs'card⟩ := Finset.exists_subset_card_eq
    (show H.jacRank x + (G.relSysModConst H x).dim ≤ s.card by rw [hs]; omega)
  refine ⟨s', hs'card, ?_⟩
  -- the transfer
  let ι' : SS Ω G.n 𝔭 →ₐ[Ω] MvPowerSeries (Fin h) Ω :=
    Ideal.Quotient.liftₐ 𝔭 Φ (fun a ha => ha)
  have hι'mk : ∀ a, ι' (Ideal.Quotient.mk 𝔭 a) = Φ a := fun a => rfl
  have hι' : Function.Injective ι' := by
    intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hι'mk, hι'mk] at hab
    rw [Ideal.Quotient.eq]
    show Φ (a - b) = 0
    rw [map_sub, hab, sub_self]
  let Θ : K →+* MvPowerSeries (Fin h) Ω :=
    (MvPowerSeries.map (algebraMap K Ω)).comp H.toRingHom
  have hΘ : ∀ f, Θ f = MvPowerSeries.map (algebraMap K Ω) (H f) := fun f => rfl
  have hΘx : ∀ i, Θ (x i) = MvPowerSeries.C (algebraMap K Ω (x i)) + G.xi H Ω x i := by
    intro i
    rw [hΘ, ProdModule.xi, ← map_C, ← map_add, add_sub_cancel]
  have hξ0 := G.constantCoeff_xi H Ω x
  have hkey : AlgebraicIndependent H.constField (fun j : s => Sum.elim x z j.1) := by
    refine algIndep_transfer H.constField (algebraMap K Ω) Θ ι' hι' ?_ _
      (fun j : s => Sum.elim (G.xS Ω 𝔭) (G.eS Ω 𝔭) j.1) ?_ ?_
    · intro f hf
      rw [hΘ, (H.mem_constField).1 hf, map_C]
    · rintro ⟨j | j, hj⟩
      · show Θ (x j) = _ + ι' (Ideal.Quotient.mk 𝔭 (MvPowerSeries.X j))
        rw [hι'mk, hΘx, hΦ, substAlgHom_apply, subst_X hξ]
        rfl
      · show Θ (z j) = _ + ι' (Ideal.Quotient.mk 𝔭 (G.expSeries Ω j))
        rw [hι'mk, hΘ, hxz j, map_add, map_C, map_addSubst_hs, hΦ, substAlgHom_apply]
        congr 1
        have hQ : (G.φ j).Q0 = p ^ ((k : ℕ) * (G.φ j).s) := by
          rw [DrinfeldData.Q0, hcard, pow_mul]
        have hs1 : 1 ≤ (k : ℕ) * (G.φ j).s := Nat.one_le_iff_ne_zero.2
          (Nat.mul_ne_zero k.ne_zero (G.φ j).s_pos.ne')
        rw [ProdModule.expSeries, hQ, subst_addX p hs1 _ j _ hξ hξ0]
        congr 1
    · convert hind using 1
      funext j
      rcases j with ⟨j | j, hj⟩ <;> rfl
  exact hkey.comp (fun j : s' => (⟨j.1, hs's j.2⟩ : s)) (fun a b hab => by
    apply Subtype.ext
    have := congrArg Subtype.val hab
    exact this)

end ProdModule

/-- **`thm:HSAS`, frozen form** (`WeakZilberPink.HSAS` of `StatementAux.lean`, same type), from
`formalAS_proof` (`FormalASProof.lean`). -/
theorem HSAS_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    {K : Type u} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (x z : Fin G.n → K) (hxz : G.IsExpPair H x z) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = H.jacRank x + (G.relSysModConst H x).dim ∧
      AlgebraicIndependent H.constField (fun j : s => Sum.elim x z j.1) :=
  ProdModule.HSAS_of G (fun 𝔭 _ h hh => formalAS_proof G hP hT 𝔭 h hh) H x z hxz

end

end WeakZilberPink
