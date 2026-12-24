module

public import DrinfeldWeakZilberPink.Unified.Consequences.Single
public import DrinfeldWeakZilberPink.Unified.Drinfeld.PhaseCReshapeObs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Formal Ax-Schanuel for products of Drinfeld modules (`thm:formalAS`)

Manuscript: *Uniform Ax-Schanuel and weak Zilber-Pink for Drinfeld modules*
(`~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`), Theorem `thm:formalAS`, first
assertion: for a formal family `(S, x)` of dimension `h` over an algebraically closed field
`C ⊇ k̄` and a product `G = φ_1 × ⋯ × φ_n` of Drinfeld modules with coefficients in `k̄`,
`trdeg_C C(x, e_G(x)) ≥ h + dim L_x`.

The transcendence input is Theorem 1(a), setting (F), of the earlier preprint (`thm:main` of the
manuscript), formalized as `DenisAxSchanuel.mainA_drinfeld_rel_assembly`. This file proves
`thm:formalAS` from it. The statement uses the `DenisAxSchanuel` definitions: a `Family` with
`S = C⟦X_1, …, X_n⟧/𝔭` and `x_i = X_i mod 𝔭`, the normalization data `NormData` and the
isogeny classes `ClassData` (§`ssec:norm`), the vectors `u_i = β_i x_i^{m_i} = cd.u 0 𝔭 i`.

## Formalization choices

* `dim L_x` is taken in the form of eq. `(dimLx)` of the manuscript,
  `∑_λ dim_{E_λ} span_{E_λ} {β_i x_i^{m_i} : i ∈ I_λ}` (`dimLx`). The manuscript derives this
  formula from the definition of `L_x` as the smallest `E`-rational subspace with
  `ν(x) ∈ L ⊗ Frac S`, by taking annihilators.
* The conclusion `trdeg_C C(x, e_G(x)) ≥ h + dim L_x` is stated as in the `DenisAxSchanuel`
  statements: there are `h + dim L_x` algebraically independent elements over `C` among the
  `x_i` and `e_{φ_i}(x_i)` (`formalAS`). The transcendence-degree form is `formalAS_trdeg`.
* The lengths `F.l i` of the family play no role (only `x_i` and `e_{φ_i}(x_i)` occur).
* As in `mainA_drinfeld_rel`, Pink's open image theorem `H_Pink` and the Tate conjecture
  `H_Tate` are hypotheses.

## Proof (manuscript, proof of `thm:formalAS`)

In each class `λ` select indices by decreasing `m_i` (`exists_adapted_subfamily`), so that the
selected `u_i` are `E_λ`-independent and every `u_i` is an `E_λ`-combination of selected `u_j`
with `m_j ≥ m_i`. Their number is `dim L_x`. The manuscript then passes to the subfamily of
selected coordinates. We stay with the whole family (all lengths one) instead: Theorem 1(a) gives
`h + Δ` independent observations with `Δ ≥ ∑_{selected} r_i` (`sum_len_le_of_linearIndepOn`,
`r_i = n_λ m_i`); the observations at a selected `i` are algebraic over `x_i, e_{φ_i}(x_i)` and
`r_i - 1` quasi-logarithms (eq. `tel`); the observations at an unselected `i` are algebraic over
those at the selected `j` by Lemma `reshape` and Lemma `isog` (setting (F), proved here as
`reshape_obs_rel`, `isog_obs_rel`, `obs_equiv_normArg_rel`) together with
`isog_lincomb_obs_rel`. The counting principle `exists_algIndep_of_isAlgebraic` concludes.
-/

namespace WeakZilberPink

open DenisAxSchanuel

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Lemma `isog` and Lemma `reshape` for observations, setting (F) -/

section ObsRel

variable {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C] {n : ℕ}
variable (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime]

/-- **Lemma `isog`, observations, setting (F).** For a nonzero morphism `P : φ → ψ`, the
observations of length `len` of `φ` at `x` and of `ψ` at `(dP) x` generate algebraically
equivalent fields over `k`. Port of `isog_obs` (setting (N)) with `TotR` for `Tot`. -/
theorem isog_obs_rel {φ ψ : DrinfeldData Fq C} {P : ℕ → C} (hP : IsMorphG φ ψ P) (hne : P ≠ 0)
    (len : ℕ) (x : FormalArg C n) :
    AlgEquivalent (RatFunc Fq) (obsAt relEv1 𝔭 φ len x)
      (obsAt relEv1 𝔭 ψ len (x.smul (P 0))) := by
  have hPalg := isMorphG_coeff_isAlgebraic hP
  refine ⟨fun idx => mem_algebraicClosure_iff.1 ?_,
    fun idx => mem_algebraicClosure_iff.1 (obsR_forward 𝔭 hP hPalg len x idx)⟩
  set T := Set.range (obsAt relEv1 𝔭 ψ len (x.smul (P 0)))
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL C n 𝔭)
  have hT : ∀ idx, obsAt relEv1 𝔭 ψ len (x.smul (P 0)) idx ∈ M :=
    fun idx => acl_of_mem_adjoin (IntermediateField.subset_adjoin _ _ ⟨idx, rfl⟩)
  have halg : ∀ c : C, IsAlgebraic (RatFunc Fq) c → ιL 𝔭 (MvPowerSeries.C c) ∈ M :=
    fun c hc => acl_of_isAlgebraic_R 𝔭 T (isAlgebraic_ιL_C_R 𝔭 hc)
  have hP0 := IsMorphG.coeff_zero_ne_zero hP hne
  obtain ⟨A, hA⟩ := hP.2.2.1
  have hφs := hP.1
  have hψs := hP.2.1
  have he : ιL 𝔭 (TotR Fq φ.expCoeff x) ∈ M := by
    have h := hT (Sum.inr (Sum.inl ()))
    simp only [obsAt, valAt_rel_eq 𝔭 _ hψs] at h
    rw [TotR_expCoeff_isog hP hA] at h
    refine mem_algClosure_of_addRoot (fun i => ιL 𝔭 (MvPowerSeries.C (P i))) A
      (fun i => halg _ (hPalg i)) (ιL_C_ne_zero_R 𝔭 hP0) (two_le_card_G (Fq := Fq)) h ?_
    simp only [map_sum, map_mul, map_pow]
  rcases idx with _ | _ | ⟨a, jj⟩
  · have h := hT (Sum.inl ())
    simp only [obsAt, valAt_rel_eq 𝔭 _ hψs, valAt_rel_eq 𝔭 _ hφs] at h ⊢
    rw [TotR_input_smul, map_mul] at h
    have hc := ιL_C_ne_zero_R 𝔭 hP0
    have : ιL 𝔭 (TotR Fq DrinfeldData.inputCoeff x) =
        ιL 𝔭 (MvPowerSeries.C (P 0)) * ιL 𝔭 (TotR Fq DrinfeldData.inputCoeff x) /
          ιL 𝔭 (MvPowerSeries.C (P 0)) := by field_simp
    rw [this]
    exact div_mem h (halg _ (hPalg 0))
  · simp only [obsAt, valAt_rel_eq 𝔭 _ hφs]
    exact he
  · obtain ⟨Q, i, j, hij, hQ, -, hQP⟩ := exists_reverse_isogeny_phi hP hne
    have hα : Q 0 * P 0 = theta Fq C ^ j - theta Fq C ^ i := by
      have := congrFun hQP 0
      rw [addCompG_zero_apply, Pi.sub_apply, addCompPowG_zero, addCompPowG_zero] at this
      rw [this]; simp [DrinfeldData.phiCoeffsG]
    have hxα : (x.smul (P 0)).smul (Q 0) = x.smul (theta Fq C ^ j - theta Fq C ^ i) := by
      rw [← hα]
      simp only [FormalArg.smul, map_mul, mul_assoc]
    have hT' : ∀ idx, obsAt relEv1 𝔭 φ len (x.smul (theta Fq C ^ j - theta Fq C ^ i)) idx ∈ M := by
      intro idx
      have := obsR_forward 𝔭 hQ (isMorphG_coeff_isAlgebraic hQ) len (x.smul (P 0)) idx
      rwa [hxα] at this
    simp only [obsAt, valAt_rel_eq 𝔭 φ hφs]
    exact obsR_shift_col 𝔭 φ hφs len x hij T hT' he a a.2 jj jj.2

omit [IsAlgClosed C] in
/-- `TotR` commutes with `x ↦ x^m` for `m` a power of `p`. -/
theorem TotR_pow_char {a : ℕ → C} {m κ : ℕ} (hmk : m = ringChar Fq ^ κ) (hm : m ≠ 0)
    (x : FormalArg C n) :
    TotR Fq (fun j => a j ^ m) (x.pow m hm) = TotR Fq a x ^ m := by
  subst hmk
  exact addSubst_pow_char κ a x.f_zero

omit [IsAlgClosed C] in
/-- `(ξ^m)·θ^k = (D_0^k ξ)^m` (setting (F) copy of `FormalArg.pow_smul_theta`). -/
theorem FormalArg.pow_smul_theta_R {φ : DrinfeldData Fq C} (N : NormData φ) (x : FormalArg C n)
    (k : ℕ) :
    (x.pow N.m N.m_ne_zero).smul (theta Fq C ^ k) = (x.smul (N.D 0 ^ k)).pow N.m N.m_ne_zero := by
  have hθ : theta Fq C ^ k = (N.D 0 ^ k) ^ N.m := by
    rw [← pow_mul, mul_comm, pow_mul, N.D0_pow]
  simp only [FormalArg.smul, FormalArg.pow, hθ, mul_pow, map_pow]

omit [IsAlgClosed C] in
/-- **The evaluated block identity, setting (F)** (`Tot_colCoeff_nat` with `TotR`). -/
theorem TotR_colCoeff_nat {φ : DrinfeldData Fq C} (N : NormData φ) {κ : ℕ}
    (hmk : N.m = ringChar Fq ^ κ) (x : FormalArg C n) (b i' j : ℕ) (hi : i' < N.m) :
    TotR Fq (N.φnat.colCoeff (N.m * b + i') j) (x.pow N.m N.m_ne_zero) =
      ∑ k ∈ Finset.range (N.m - i'),
        MvPowerSeries.C (((N.m - 1 - i').choose k : C) * (-theta Fq C) ^ (N.m - 1 - i' - k)) *
          (∑ i ∈ Finset.range (k * N.φnat.r + 1),
            MvPowerSeries.C (addCompPowG (Fintype.card Fq) N.D k i ^ (Fintype.card Fq ^ (j + 1))) *
              TotR Fq (N.φ'.colCoeff b (i + j)) x) ^ N.m := by
  have hm0 : N.m ≠ 0 := N.m_ne_zero
  obtain ⟨hD, hDt⟩ := N.D_supp hm0
  rw [show N.φnat.colCoeff (N.m * b + i') j = fun t => ∑ k ∈ Finset.range (N.m - i'),
      ((N.m - 1 - i').choose k : C) * (-theta Fq C) ^ (N.m - 1 - i' - k) *
        (N.φnat.colCoeff (N.m * b + (N.m - 1)) j t * (theta Fq C ^ k) ^ (Fintype.card Fq ^ t)) from
      funext fun t => colCoeff_split N.φnat N.φnat_s N.m b i' j t hi, TotR_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TotR_const_mul]
  congr 1
  rw [← TotR_smul_arg, FormalArg.pow_smul_theta_R N x k,
    show N.φnat.colCoeff (N.m * b + (N.m - 1)) j = fun t => N.φ'.colCoeff b j t ^ N.m from
      funext fun t => colCoeff_nat_top N hmk b j t,
    TotR_pow_char hmk hm0]
  congr 1
  have hsupp := (addCompPowG_support_top (Fq := Fq) N.D hD hDt k).1
  have h := TotR_colCoeff_isog (isMorphG_addCompPowG N k)
    (A := k * N.φnat.r) (fun i hi => hsupp i (by rw [mul_comm]; exact hi)) x b j
  rw [addCompPowG_zero] at h
  exact h

/-- **Lemma `reshape`, observations, `φ'` and `φ^♮`, setting (F).** Port of
`reshape_obs_nat`. -/
theorem reshape_obs_nat_rel {φ : DrinfeldData Fq C} (N : NormData φ) (len : ℕ)
    (x : FormalArg C n) :
    AlgEquivalent (RatFunc Fq) (obsAt relEv1 𝔭 N.φ' len x)
      (obsAt relEv1 𝔭 N.φnat (N.m * len) (x.pow N.m N.m_ne_zero)) := by
  have hm0 : N.m ≠ 0 := N.m_ne_zero
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : ExpChar (RatFunc Fq) (ringChar Fq) := ExpChar.prime hp
  obtain ⟨κ, hk⟩ := finInsepDegree_pow_of_ne_zero (F := RatFunc Fq) (E := endField φ)
    (ringChar Fq) (N.m_eq ▸ hm0)
  have hmk : N.m = ringChar Fq ^ κ := N.m_eq.trans hk
  have hs' : N.φ'.s = 1 := N.D_morph.1
  have := charP_LL (C := C) Fq 𝔭
  obtain ⟨hD, hDt⟩ := N.D_supp hm0
  have hr : N.φ'.r = N.m * N.φnat.r := N.rank_eq (Nat.pos_of_ne_zero hm0)
  set X := x.pow N.m hm0 with hX
  set Y : ℕ → ℕ → LL C n 𝔭 := fun b s => ιL 𝔭 (TotR Fq (N.φ'.colCoeff b s) x) with hY
  set V : ℕ → ℕ → LL C n 𝔭 := fun a j => ιL 𝔭 (TotR Fq (N.φnat.colCoeff a j) X) with hVdef
  set d : ℕ → ℕ → LL C n 𝔭 := fun k i =>
    ιL 𝔭 (MvPowerSeries.C (addCompPowG (Fintype.card Fq) N.D k i)) with hd
  set θL : LL C n 𝔭 := ιL 𝔭 (MvPowerSeries.C (theta Fq C)) with hθL
  have hV : ∀ b i' j, i' < N.m → V (N.m * b + i') j =
      ∑ k ∈ Finset.range (N.m - i'), ((N.m - 1 - i').choose k : LL C n 𝔭) *
        (-θL) ^ (N.m - 1 - i' - k) *
        (∑ i ∈ Finset.range (k * N.φnat.r + 1),
          d k i ^ (Fintype.card Fq) ^ (j + 1) * Y b (i + j)) ^ N.m := by
    intro b i' j hi
    simp only [hVdef, hY, hd, hθL]
    rw [TotR_colCoeff_nat N hmk x b i' j hi]
    simp only [map_sum, map_mul, map_pow, map_neg, map_natCast]
  have hdtop : ∀ k < N.m, d k (k * N.φnat.r) ≠ 0 := by
    intro k _ h
    apply (addCompPowG_support_top (Fq := Fq) N.D hD hDt k).2
    have hinj : Function.Injective ((ιL 𝔭).comp (MvPowerSeries.C (σ := Fin n) (R := C))) :=
      RingHom.injective _
    apply hinj
    simp only [hd] at h
    simpa [mul_comm] using h
  have core := fun (M : Subfield (LL C n 𝔭)) (hθ : θL ∈ M) (hdM : ∀ k i, d k i ∈ M) =>
    reshape_obs_core (ringChar Fq) (len := len) hmk Y V d θL hdtop hV M hθ hdM
  have hθalg : IsAlgebraic (RatFunc Fq) θL :=
    isAlgebraic_ιL_C_R 𝔭 (isAlgebraic_algebraMap (R := RatFunc Fq) (A := C) RatFunc.X)
  have hdalg : ∀ k i, IsAlgebraic (RatFunc Fq) (d k i) := fun k i =>
    isAlgebraic_ιL_C_R 𝔭 (isMorphG_coeff_isAlgebraic (isMorphG_addCompPowG N k) i)
  have hin : (fun j => (DrinfeldData.inputCoeff j : C) ^ N.m) = DrinfeldData.inputCoeff := by
    funext j; by_cases hj : j = 0 <;> simp [DrinfeldData.inputCoeff, hj, hm0]
  have hinput : ιL 𝔭 (TotR Fq DrinfeldData.inputCoeff X) =
      ιL 𝔭 (TotR Fq DrinfeldData.inputCoeff x) ^ N.m := by
    rw [← map_pow, ← TotR_pow_char hmk hm0 x, hin]
  have hexp : ιL 𝔭 (TotR Fq N.φnat.expCoeff X) = ιL 𝔭 (TotR Fq N.φ'.expCoeff x) ^ N.m := by
    rw [← map_pow, ← TotR_pow_char hmk hm0 x]
    congr 2
    funext j; exact midentity_expCoeff_of_pow N hmk j
  constructor
  · intro idx
    set T := Set.range (obsAt relEv1 𝔭 N.φnat (N.m * len) X)
    set Mi := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL C n 𝔭)
    refine mem_algebraicClosure_iff.1 (?_ : _ ∈ Mi)
    have hroot : ∀ y : LL C n 𝔭, y ^ N.m ∈ Mi → y ∈ Mi := fun y h =>
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).of_pow (Nat.pos_of_ne_zero hm0))
    have hT : ∀ idx', obsAt relEv1 𝔭 N.φnat (N.m * len) X idx' ∈ Mi :=
      fun idx' => acl_of_mem_adjoin (IntermediateField.subset_adjoin _ _ ⟨idx', rfl⟩)
    rcases idx with _ | _ | ⟨a, j⟩
    · apply hroot
      have := hT (Sum.inl ())
      simp only [obsAt, valAt_rel_eq 𝔭 _ N.φnat_s, hinput] at this
      simpa only [obsAt, valAt_rel_eq 𝔭 _ hs'] using this
    · apply hroot
      have := hT (Sum.inr (Sum.inl ()))
      simp only [obsAt, valAt_rel_eq 𝔭 _ N.φnat_s, hexp] at this
      simpa only [obsAt, valAt_rel_eq 𝔭 _ hs'] using this
    · have hVM : ∀ a < N.m * len, ∀ j < N.φnat.r, V a j ∈ Mi := by
        intro a ha j hj
        have := hT (Sum.inr (Sum.inr (⟨a, ha⟩, ⟨j, hj⟩)))
        simpa only [obsAt, valAt_rel_eq 𝔭 _ N.φnat_s] using this
      have h := (core Mi.toSubfield (acl_of_isAlgebraic_R 𝔭 T hθalg)
        (fun k i => acl_of_isAlgebraic_R 𝔭 T (hdalg k i))).1 hVM hroot a.1 a.2 j.1
        (by rw [← hr]; exact j.2)
      simp only [obsAt, valAt_rel_eq 𝔭 _ hs']
      exact h
  · intro idx
    set T := Set.range (obsAt relEv1 𝔭 N.φ' len x)
    set Mi := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) T) (LL C n 𝔭)
    refine mem_algebraicClosure_iff.1 (?_ : _ ∈ Mi)
    have hT : ∀ idx', obsAt relEv1 𝔭 N.φ' len x idx' ∈ Mi :=
      fun idx' => acl_of_mem_adjoin (IntermediateField.subset_adjoin _ _ ⟨idx', rfl⟩)
    rcases idx with _ | _ | ⟨a, j⟩
    · have := hT (Sum.inl ())
      simp only [obsAt, valAt_rel_eq 𝔭 _ hs'] at this
      simp only [obsAt, valAt_rel_eq 𝔭 _ N.φnat_s, hinput]
      exact pow_mem this N.m
    · have := hT (Sum.inr (Sum.inl ()))
      simp only [obsAt, valAt_rel_eq 𝔭 _ hs'] at this
      simp only [obsAt, valAt_rel_eq 𝔭 _ N.φnat_s, hexp]
      exact pow_mem this N.m
    · have hYM : ∀ b < len, ∀ s < N.m * N.φnat.r, Y b s ∈ Mi := by
        intro b hb s hs
        have := hT (Sum.inr (Sum.inr (⟨b, hb⟩, ⟨s, by rw [hr]; exact hs⟩)))
        simpa only [obsAt, valAt_rel_eq 𝔭 _ hs'] using this
      have h := (core Mi.toSubfield (acl_of_isAlgebraic_R 𝔭 T hθalg)
        (fun k i => acl_of_isAlgebraic_R 𝔭 T (hdalg k i))).2 hYM a.1 a.2 j.1 j.2
      simp only [obsAt, valAt_rel_eq 𝔭 _ N.φnat_s]
      exact h

/-- **Lemma `reshape`, observations, setting (F).** The observations of length `len` of `φ` at
`x` and those of length `m len` of `φ^♮` at `x^m` generate algebraically equivalent fields over
`k`. -/
theorem reshape_obs_rel {φ : DrinfeldData Fq C} (N : NormData φ) (len : ℕ) (x : FormalArg C n) :
    AlgEquivalent (RatFunc Fq) (obsAt relEv1 𝔭 φ len x)
      (obsAt relEv1 𝔭 N.φnat (N.m * len) (x.pow N.m N.m_ne_zero)) := by
  have hPne : N.P ≠ 0 := fun h => by simpa [h] using N.P_zero
  have h1 := isog_obs_rel 𝔭 N.P_morph hPne len x
  rw [N.P_zero, FormalArg.smul_one_rsh] at h1
  exact h1.trans (reshape_obs_nat_rel 𝔭 N len x)

end ObsRel

/-- **Lemmas `reshape` and `isog`, setting (F).** The observations of `φ_i` of length `len` at
`x_i` and those of `ψ_{λ(i)}` of length `m_i len` at `u_i = β_i x_i^{m_i}` generate
algebraically equivalent fields over `k`. -/
theorem obs_equiv_normArg_rel {C : Type*} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime] (len : ℕ) (i : Fin F.n) :
    AlgEquivalent (RatFunc Fq) (obsAt relEv1 𝔭 (F.φ i) len (F.arg (fun _ => 0) i))
      (obsAt relEv1 𝔭 (cd.ψ (cd.cls i)) ((N i).m * len) (normArg cd (fun _ => 0) i)) :=
  (reshape_obs_rel 𝔭 (N i) len (F.arg _ i)).trans
    (isog_obs_rel 𝔭 (cd.iso_morph i) (cd.iso_ne i) _ _)

/-! ### `dim L_x`, the coordinates `(x, e_G(x))` and the selection of indices -/

section Main

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- **`dim L_x`** (manuscript, eq. `(dimLx)`): `∑_λ dim_{E_λ} span_{E_λ} {β_i x_i^{m_i} : i ∈ I_λ}`,
the dimension of the smallest `E`-rational subspace `L_x` with `ν(x) ∈ L_x ⊗ Frac S`. -/
def dimLx {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : ℕ :=
  ∑ lam, Module.finrank (endField (cd.ψ lam))
    (Submodule.span (endField (cd.ψ lam)) {y | ∃ i, cd.cls i = lam ∧ y = cd.u (fun _ => 0) 𝔭 i})

/-- The coordinates of `(x, e_G(x))` in `L = Frac S`: `inl i ↦ x_i`, `inr i ↦ e_{φ_i}(x_i)`. -/
def expObs (F : Family Fq C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) :
    Fin F.n ⊕ Fin F.n → F.L 𝔭
  | Sum.inl i => F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩
  | Sum.inr i => F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩

/-- **Selection of indices** (proof of `thm:formalAS`). In each class `λ` there is a set
`J_λ ⊆ I_λ` of indices whose `u_i` are `E_λ`-independent, such that every `u_i` is an
`E_λ`-combination of the `u_j`, `j ∈ J_{λ(i)}`, with `m_j ≥ m_i`. -/
theorem exists_selection {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) :
    ∃ J : Fin cd.ℓ → Finset (Fin F.n),
      (∀ lam, ∀ i ∈ J lam, cd.cls i = lam) ∧
      (∀ lam, LinearIndepOn (endField (cd.ψ lam)) (cd.u (fun _ => 0) 𝔭) (J lam : Set (Fin F.n))) ∧
      (∀ i, cd.u (fun _ => 0) 𝔭 i ∈ Submodule.span (endField (cd.ψ (cd.cls i)))
        (cd.u (fun _ => 0) 𝔭 '' {i' | i' ∈ J (cd.cls i) ∧ (N i).m ≤ (N i').m})) := by
  classical
  have key : ∀ lam : Fin cd.ℓ, ∃ J : Finset (Fin F.n),
      (∀ i ∈ J, cd.cls i = lam) ∧
      LinearIndepOn (endField (cd.ψ lam)) (cd.u (fun _ => 0) 𝔭) (J : Set (Fin F.n)) ∧
      (∀ i, cd.cls i = lam → cd.u (fun _ => 0) 𝔭 i ∈ Submodule.span (endField (cd.ψ lam))
        (cd.u (fun _ => 0) 𝔭 '' {i' | i' ∈ J ∧ (N i).m ≤ (N i').m})) := by
    intro lam
    set v : Fin F.n → F.S 𝔭 := fun i => if cd.cls i = lam then cd.u (fun _ => 0) 𝔭 i else 0
    obtain ⟨J, hli, hspan⟩ := exists_adapted_subfamily (E := endField (cd.ψ lam)) v
      (fun i => (N i).m)
    have hJ : ∀ i ∈ J, cd.cls i = lam := by
      intro i hi
      by_contra hne
      have h0 := hli.ne_zero (Finset.mem_coe.2 hi)
      exact h0 (by simp [v, hne])
    have heq : Set.EqOn v (cd.u (fun _ => 0) 𝔭) (J : Set (Fin F.n)) := by
      intro i hi
      simp [v, hJ i hi]
    refine ⟨J, hJ, hli.congr heq, fun i hi => ?_⟩
    have h1 := hspan i
    have hvi : v i = cd.u (fun _ => 0) 𝔭 i := by simp [v, hi]
    rw [hvi] at h1
    rwa [Set.image_congr (fun i' (hi' : i' ∈ {i' | i' ∈ J ∧ (N i).m ≤ (N i').m}) => heq hi'.1)] at h1
  choose J hJ hli hspan using key
  exact ⟨J, hJ, hli, fun i => hspan (cd.cls i) i rfl⟩

end Main

/-! ### Formal Ax-Schanuel -/

universe w

/-- **Theorem `thm:formalAS` (formal Ax-Schanuel for products), first assertion.** Let `C ⊇ k`
be algebraically closed, `φ_1, …, φ_n` Drinfeld modules over `𝔽_q[T]` with coefficients in `C`
algebraic over `k` (`DrinfeldData`), `S = C⟦X⟧/𝔭` a formal family with `x_i = X_i mod 𝔭` and
`h ≤ dim S`. For every choice of normalizations `N` and isogeny classes `cd` (§`ssec:norm`),
some `h + dim L_x` of the elements `x_i`, `e_{φ_i}(x_i)` of `Frac S` are algebraically
independent over `C`, that is, `trdeg_C C(x, e_G(x)) ≥ h + dim L_x`. Assumes `H_Pink` and
`H_Tate`, as `mainA_drinfeld_rel`. -/
theorem formalAS_das {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ∃ s : Finset (Fin F.n ⊕ Fin F.n), s.card = h + dimLx cd 𝔭 ∧
      AlgebraicIndependent C (fun j : s => expObs F 𝔭 j.1) := by
  classical
  obtain ⟨Jl, hJcls, hJli, hJspan⟩ := exists_selection cd 𝔭
  set u := cd.u (fun _ => (0 : C)) 𝔭 with hu
  set J : Finset (Fin F.n) := Finset.univ.filter (fun i => i ∈ Jl (cd.cls i)) with hJdef
  have hJfib : ∀ lam, J.filter (fun i => cd.cls i = lam) = Jl lam := by
    intro lam; ext i
    simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, rfl⟩; exact h1
    · intro h1; have := hJcls lam i h1; subst this; exact ⟨h1, rfl⟩
  have hmemJ : ∀ i, i ∈ J ↔ i ∈ Jl (cd.cls i) := by
    intro i; simp [hJdef]
  -- (a) `#J = dim L_x`
  have hJcard : J.card = dimLx cd 𝔭 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cd.cls) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    unfold dimLx
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hJfib lam]
    have hsp : Submodule.span (endField (cd.ψ lam)) (u '' (Jl lam : Set (Fin F.n))) =
        Submodule.span (endField (cd.ψ lam)) {y | ∃ i, cd.cls i = lam ∧ y = u i} := by
      apply le_antisymm
      · refine Submodule.span_mono ?_
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i, hJcls lam i hi, rfl⟩
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨i, hcls, rfl⟩
        subst hcls
        exact Submodule.span_mono (Set.image_mono (by intro i' hi'; exact hi'.1)) (hJspan i)
    rw [← hsp, Set.image_eq_range, finrank_span_eq_card (hJli lam)]
    simp
  -- (b) `∑_{i ∈ J} r_i ≤ Δ` for the family with all lengths one
  let F1 : Family Fq C := F.lenOne
  let cd1 : ClassData F1 N :=
    ⟨cd.ℓ, cd.cls, cd.cls_surj, cd.ψ, cd.ψ_s, cd.iso, cd.iso_morph, cd.iso_ne, cd.sep⟩
  have hΔ : cd1.DeltaF (fun _ => (0 : C)) 𝔭 = ∑ lam, (cd.ψ lam).r *
      ∑ j ∈ Finset.Icc 1 (Finset.univ.sup (fun i => (N i).m * 1)),
        dCount (Submodule.span (endField (cd.ψ lam))
          {y | ∃ i, cd.cls i = lam ∧ j ≤ (N i).m * 1 ∧ y = u i}) ⊥ := rfl
  have hrank : ∀ i, (F.φ i).r = (cd.ψ (cd.cls i)).r * (N i).m := by
    intro i
    rw [← normData_rank (F.φ i) (hs i) (N i), isMorphG_rank_eq (cd.iso_morph i) (cd.iso_ne i)]
  have hsumr : ∑ i ∈ J, (F.φ i).r ≤ cd1.DeltaF (fun _ => (0 : C)) 𝔭 := by
    rw [hΔ, ← Finset.sum_fiberwise J cd.cls]
    refine Finset.sum_le_sum fun lam _ => ?_
    rw [hJfib lam]
    have h1 : ∑ i ∈ Jl lam, (F.φ i).r = (cd.ψ lam).r * ∑ i ∈ Jl lam, (N i).m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hrank i, hJcls lam i hi]
    rw [h1]
    refine Nat.mul_le_mul_left _ ?_
    set l : Fin F.n → ℕ := fun i => if cd.cls i = lam then (N i).m else 0 with hl
    have h2 := sum_len_le_of_linearIndepOn (E := endField (cd.ψ lam)) u l (Jl lam) (hJli lam)
    have h3 : ∑ i ∈ Jl lam, l i = ∑ i ∈ Jl lam, (N i).m :=
      Finset.sum_congr rfl fun i hi => by simp [hl, hJcls lam i hi]
    rw [h3] at h2
    refine h2.trans ?_
    have h4 : ∀ j ∈ Finset.Icc 1 (Finset.univ.sup l),
        Module.finrank (endField (cd.ψ lam)) (Submodule.span (endField (cd.ψ lam)) (u '' {i | j ≤ l i})) =
        dCount (Submodule.span (endField (cd.ψ lam))
          {y | ∃ i, cd.cls i = lam ∧ j ≤ (N i).m * 1 ∧ y = u i}) ⊥ := by
      intro j hj
      rw [dCount_bot]
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      have hset : u '' {i | j ≤ l i} = {y | ∃ i, cd.cls i = lam ∧ j ≤ (N i).m * 1 ∧ y = u i} := by
        ext y
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases hc : cd.cls i = lam
          · simp only [Set.mem_ofPred_eq, hl, hc, ite_true] at hi
            exact ⟨i, hc, by omega, rfl⟩
          · simp only [Set.mem_ofPred_eq, hl, hc, ite_false] at hi
            omega
        · rintro ⟨i, hc, hji, rfl⟩
          exact ⟨i, by simp only [Set.mem_ofPred_eq, hl, hc, ite_true]; omega, rfl⟩
      rw [hset]
    rw [Finset.sum_congr rfl h4]
    refine Finset.sum_le_sum_of_subset ?_
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    refine ⟨hj.1, hj.2.trans (Finset.sup_le fun i _ => ?_)⟩
    refine le_trans ?_ (Finset.le_sup (f := fun i => (N i).m * 1) (Finset.mem_univ i))
    simp only [hl]
    split_ifs <;> omega
  -- (c) algebraicity of all observations of length one
  have hr1 : ∀ i, (F.φ i).r - 1 < (F.φ i).r := fun i => Nat.sub_lt (F.φ i).r_pos Nat.one_pos
  let col : ∀ i : Fin F.n, Fin (F.φ i).r → F.L 𝔭 := fun i j =>
    obsAt relEv1 𝔭 (F.φ i) 1 (F.arg (fun _ => 0) i) (Sum.inr (Sum.inr (⟨0, Nat.one_pos⟩, j)))
  let T : Finset (F.L 𝔭) := (J.sigma (fun i => (Finset.univ : Finset (Fin ((F.φ i).r - 1))))).image
    (fun p => col p.1 ⟨p.2.1, lt_of_lt_of_le p.2.2 (Nat.sub_le _ _)⟩)
  have hTcard : T.card ≤ ∑ i ∈ J, ((F.φ i).r - 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sigma]
    simp
  set G : Set (F.L 𝔭) := Set.range (expObs F 𝔭) ∪ (T : Set (F.L 𝔭)) with hG
  set M := algebraicClosure (IntermediateField.adjoin (RatFunc Fq) G) (F.L 𝔭)
  have hgen : ∀ z ∈ G, z ∈ M := fun z hz =>
    acl_of_mem_adjoin (IntermediateField.subset_adjoin _ _ hz)
  have halgM : ∀ z : F.L 𝔭, IsAlgebraic (RatFunc Fq) z → z ∈ M := fun z hz =>
    mem_algebraicClosure_iff.2 (hz.tower_top _)
  have hev : ∀ (Q : ℕ) (a : ℕ → C) (i : Fin F.n),
      (relEv Q a i : C) = relEv1 Q a ((fun _ => (0 : C)) i) := fun _ _ _ => rfl
  have hin : ∀ i, obsAt relEv1 𝔭 (F.φ i) 1 (F.arg (fun _ => 0) i) (Sum.inl ()) ∈ M := by
    intro i
    refine hgen _ (Or.inl ⟨Sum.inl i, ?_⟩)
    show F.obs relEv 𝔭 ⟨i, Sum.inl ()⟩ = _
    rw [F.obs_eq_obsAt relEv relEv1 (fun _ => 0) hev 𝔭 i (Sum.inl ())]
    rfl
  have hex : ∀ i, obsAt relEv1 𝔭 (F.φ i) 1 (F.arg (fun _ => 0) i) (Sum.inr (Sum.inl ())) ∈ M := by
    intro i
    refine hgen _ (Or.inl ⟨Sum.inr i, ?_⟩)
    show F.obs relEv 𝔭 ⟨i, Sum.inr (Sum.inl ())⟩ = _
    rw [F.obs_eq_obsAt relEv relEv1 (fun _ => 0) hev 𝔭 i (Sum.inr (Sum.inl ()))]
    rfl
  have hcolT : ∀ i ∈ J, ∀ j : Fin (F.φ i).r, j.1 < (F.φ i).r - 1 → col i j ∈ M := by
    intro i hi j hj
    refine hgen _ (Or.inr ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨⟨i, ⟨j.1, hj⟩⟩, Finset.mem_sigma.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  -- selected inputs: eq. `tel`
  have hA : ∀ i ∈ J, ∀ idx : ObsIdxAt (F.φ i) 1,
      obsAt relEv1 𝔭 (F.φ i) 1 (F.arg (fun _ => 0) i) idx ∈ M := by
    intro i hi idx
    rcases idx with ⟨⟩ | ⟨⟩ | ⟨a, j⟩
    · exact hin i
    · exact hex i
    obtain rfl : a = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
    show col i j ∈ M
    by_cases hj : j.1 < (F.φ i).r - 1
    · exact hcolT i hi j hj
    have hjl : j = ⟨(F.φ i).r - 1, hr1 i⟩ := by
      have h4 := j.2
      exact Fin.ext (by simp only; omega)
    subst hjl
    set jl : Fin (F.φ i).r := ⟨(F.φ i).r - 1, hr1 i⟩
    set κ' : Fin (F.φ i).r → F.L 𝔭 := fun j => algebraMap C (LL C F.n 𝔭) ((F.φ i).κ (j.1 + 1))
    have htel' := obsAt_tel_rel 𝔭 (F.φ i) (hs i) (F.arg (fun _ => 0) i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jl)] at htel'
    have hκ0 : κ' jl ≠ 0 := by
      simp only [κ', jl, Nat.sub_add_cancel (F.φ i).r_pos]
      exact (map_ne_zero _).2 (F.φ i).κ_top
    have hκM : ∀ j, κ' j ∈ M := fun j => halgM _ (((F.φ i).κ_alg _).algebraMap)
    have heq : col i jl = (κ' jl)⁻¹ *
        ((obsAt relEv1 𝔭 (F.φ i) 1 (F.arg (fun _ => 0) i) (Sum.inr (Sum.inl ())) -
          obsAt relEv1 𝔭 (F.φ i) 1 (F.arg (fun _ => 0) i) (Sum.inl ())) -
        ∑ j ∈ Finset.univ.erase jl, κ' j * col i j) := by
      rw [← htel']
      field_simp
      ring
    rw [heq]
    refine mul_mem (inv_mem (hκM _)) (sub_mem (sub_mem (hex i) (hin i)) (sum_mem fun j hj => ?_))
    refine mul_mem (hκM _) (hcolT i hi j ?_)
    have := Finset.ne_of_mem_erase hj
    have h3 : j.1 ≠ (F.φ i).r - 1 := fun h => this (Fin.ext h)
    have h4 := j.2
    omega
  -- selected inputs: normalized observations
  have hN : ∀ i ∈ J, ∀ ψ' : DrinfeldData Fq C, ψ' = cd.ψ (cd.cls i) →
      ∀ idx : ObsIdxAt ψ' ((N i).m * 1),
        obsAt relEv1 𝔭 ψ' ((N i).m * 1) (normArg cd (fun _ => 0) i) idx ∈ M := by
    rintro i hi ψ' rfl idx
    refine mem_acl_of_isAlgebraic_adjoin ?_ ((obs_equiv_normArg_rel cd 𝔭 1 i).2 idx)
    rintro _ ⟨j, rfl⟩
    exact hA i hi j
  -- all inputs: normalized observations (Lemma `isog`)
  have hB : ∀ i, ∀ idx : ObsIdxAt (cd.ψ (cd.cls i)) ((N i).m * 1),
      obsAt relEv1 𝔭 (cd.ψ (cd.cls i)) ((N i).m * 1) (normArg cd (fun _ => 0) i) idx ∈ M := by
    intro i idx
    set E := endField (cd.ψ (cd.cls i))
    obtain ⟨t, htJ, cf, hcf⟩ := (Submodule.mem_span_image_iff_exists_fun E).1 (hJspan i)
    let σ := t.equivFin.symm
    let e : Fin t.card → C := fun s => (cf (σ s) : C)
    let x : Fin t.card → FormalArg C F.n := fun s => normArg cd (fun _ => 0) (σ s)
    have hσ : ∀ s, (σ s).1 ∈ Jl (cd.cls i) ∧ (N i).m ≤ (N (σ s).1).m := fun s => htJ (σ s).2
    have hσcls : ∀ s, cd.cls (σ s).1 = cd.cls i := fun s => hJcls _ _ (hσ s).1
    have hlin : (FormalArg.lin e x).toS 𝔭 = (normArg cd (fun _ => 0) i).toS 𝔭 := by
      rw [FormalArg.toS_lin, normArg_toS_zero]
      change _ = u i
      rw [← hcf, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun s _ => ?_
      show algebraMap C _ (e s) * (x s).toS 𝔭 = (cf (σ s) : C) • u (σ s)
      rw [normArg_toS_zero]
      exact (Algebra.smul_def (cf (σ s) : C) (u (σ s))).symm
    rw [obsAt_congr_toS relEv1 𝔭 _ _ (normArg cd (fun _ => 0) i) (FormalArg.lin e x) hlin.symm]
    refine mem_acl_of_isAlgebraic_adjoin ?_ (isog_lincomb_obs_rel (cd.ψ_s (cd.cls i)) 𝔭 e
      (fun s => (cf (σ s)).2) x (fun s => (N (σ s).1).m * 1) ((N i).m * 1)
      (fun s => by have := (hσ s).2; omega) idx)
    rintro _ ⟨s, j, rfl⟩
    have hsJ : (σ s).1 ∈ J := (hmemJ _).2 (by rw [hσcls s]; exact (hσ s).1)
    exact hN (σ s).1 hsJ (cd.ψ (cd.cls i)) (by rw [hσcls s]) j
  -- all inputs: observations of length one (Lemmas `reshape`, `isog`)
  have hC : ∀ i, ∀ idx : ObsIdxAt (F.φ i) 1,
      obsAt relEv1 𝔭 (F.φ i) 1 (F.arg (fun _ => 0) i) idx ∈ M := by
    intro i idx
    refine mem_acl_of_isAlgebraic_adjoin ?_ ((obs_equiv_normArg_rel cd 𝔭 1 i).1 idx)
    rintro _ ⟨j, rfl⟩
    exact hB i j
  have hall : ∀ j : F1.ObsIdx, (show F.L 𝔭 from F1.obs relEv 𝔭 j) ∈ M := by
    rintro ⟨i, idx⟩
    show F1.obs relEv 𝔭 ⟨i, idx⟩ ∈ M
    rw [F1.obs_eq_obsAt relEv relEv1 (fun _ => 0) hev 𝔭 i idx]
    exact hC i idx
  -- (d) Theorem 1(a) and counting
  obtain ⟨s, hscard, hind⟩ := @mainA_drinfeld_rel_assembly Fq _ _ C _ _ _ hP hT F1 hs N cd1 𝔭
    ‹𝔭.IsPrime› h hh
  have hind' : AlgebraicIndependent C (fun j : s => (show F.L 𝔭 from F1.obs relEv 𝔭 j.1)) := hind
  have hcount : h + dimLx cd 𝔭 + ∑ i ∈ J, ((F.φ i).r - 1) ≤ s.card := by
    rw [hscard, ← hJcard, Finset.card_eq_sum_ones, add_assoc, ← Finset.sum_add_distrib]
    have : ∑ i ∈ J, (1 + ((F.φ i).r - 1)) = ∑ i ∈ J, (F.φ i).r :=
      Finset.sum_congr rfl fun i _ => by have := (F.φ i).r_pos; omega
    rw [this]
    exact Nat.add_le_add_left hsumr h
  obtain ⟨t, htcard, htind⟩ := exists_algIndep_of_isAlgebraic (B := C) (L := F.L 𝔭)
    (fun j => (show F.L 𝔭 from F1.obs relEv 𝔭 j)) s hind' (expObs F 𝔭) T _ hTcard
    (fun j _ => isAlgebraic_adjoin_base_change (mem_algebraicClosure_iff.1 (hall j))) _ hcount
  exact ⟨t, htcard, htind⟩

/-- **Theorem `thm:formalAS`, transcendence-degree form:**
`trdeg_C C(x, e_G(x)) ≥ h + dim L_x`, with `C(x, e_G(x)) ⊆ Frac S`. -/
theorem formalAS_trdeg {C : Type w} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (hP : H_Pink.{w} Fq) (hT : H_Tate.{w} Fq)
    (F : Family Fq C) (hs : ∀ i, (F.φ i).s = 1) (N : ∀ i, NormData (F.φ i))
    (cd : ClassData F N)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (F.S 𝔭)) :
    ((h + dimLx cd 𝔭 : ℕ) : Cardinal) ≤
      Algebra.trdeg C (IntermediateField.adjoin C (Set.range (expObs F 𝔭))) := by
  obtain ⟨s, hscard, hind⟩ := formalAS_das hP hT F hs N cd 𝔭 h hh
  set K := IntermediateField.adjoin C (Set.range (expObs F 𝔭))
  let y : s → K := fun j => ⟨expObs F 𝔭 j.1, IntermediateField.subset_adjoin _ _ ⟨j.1, rfl⟩⟩
  have hy : AlgebraicIndependent C y := AlgebraicIndependent.of_comp K.val hind
  have := hy.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_coe_finset, hscard, Cardinal.lift_natCast, Cardinal.lift_id'] at this
  exact this

end

end WeakZilberPink
