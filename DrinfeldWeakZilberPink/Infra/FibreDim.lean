module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Infra.VarDim
public import DrinfeldWeakZilberPink.Infra.FibreDimAux
public import DrinfeldWeakZilberPink.Unified.Varieties.DegreeFacts

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Fibre dimension and bounded complexity of families (task I5, route R4)

Goal document `goals/weak-zilber-pink/INFRA.md` (route R4) and `STATEMENTS.md` §4 (I5).
Manuscript `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`: paragraph on parametric
families in §2 (Stacks 05F7/05F8/05F9, EGA IV 9.2.6.1, 9.7.7), proof of `thm:UAS` ("each set
`{c : dim W_c = d}` is defined by a quantifier-free formula over `k̄`"), proof of `thm:UASgeneral`
(closure of a constructible family with the same fibre dimension), proofs of `thm:weakCIT` and
`thm:optimal` (families of irreducible components of `U_p ∩ (x_0 + H)`).

## Main results

* `fibreDim_lt_qf` (Stacks 05F9 + 05F8, quantifier-free and uniform form): for an ideal `I` over
  `Kb` in variables `ι ⊕ Fin m` and `k : ℕ` there is a quantifier-free formula `Φ` over `Kb` in the
  parameters such that for every algebraically closed `C ⊇ Kb` and `c ∈ C^m`,
  `Φ(c) ↔ varDim (fibre I c) < k`. Corollaries `fibreDim_le_qf`, `fibreDim_eq_qf`, `fibre_empty_qf`.
* `component_cutOutDeg_fin` (minimal form of EGA IV 9.7.7 used by the paper): every irreducible
  component of a zero set of polynomials of degree `≤ D` in `N` variables is cut out by polynomials
  of degree `≤ max D 1 ^ N` (`G = 𝔾_a^n` has coordinates `Fin n`, so `Fin N` suffices). So the components of the fibres of a family (e.g. of
  `U_p ∩ (x_0 + H)`) are fibres of the single *universal family* of zero sets of polynomials of
  bounded degree, with the coefficients as parameters. This replaces the stratification into pieces
  with irreducible fibres.
* `constr_closure_cutOutDeg` (the input of `thm:UASgeneral`): for a constructible `W` over `K₀`,
  the Zariski closures of the fibres `W_c` are cut out by polynomials of degree `≤ δ`, with `δ`
  independent of `C` and `c`. Applying `thm:UAS` to the universal family of bounded degree gives
  `thm:UASgeneral` without the reduction from `K₀` to `k̄` and without stratification
  (`WeakZilberPink.varDim_closure` says the closure has the same dimension).

## Method

`dim Z < k` iff for every injection `T : Fin k ↪ Fin N` some nonzero polynomial in the variables
`x_T` lies in `I(Z)` (`exists_indep_coords`, lab `Var.v5cw_card_le_dim`). The closure of the
projection of `Z` has degree `≤ deg Z ≤ D^N` (lab `Var.deg_closure_image_le`, `Var.deg_le_pow`) and is
cut out in degree `≤ D^N` (`Var.eq_zeroLocus_deg_le`), and the effective Nullstellensatz
(`Var.effective_nullstellensatz`) gives a certificate `∑ h_j F_j ∈ C[x_T] ∖ 0` of bounded degree
(`dim_lt_iff_certificate`). Such a certificate is a rank drop of a coefficient matrix polynomial in
`c` (`FibreDimAux`), which is quantifier-free.
-/

namespace WeakZilberPink.FibreDim

open MvPolynomial Matrix WeakZilberPink.Ultraproduct DenisAxSchanuel

noncomputable section

/-! ### 0. Renaming and closures: `WeakZilberPink.varDim_reindex`, `WeakZilberPink.varDim_closure`
(`Infra/VarDim.lean`, task I1). -/

/-! ### 1. Bounded complexity of components (minimal form of EGA IV 9.7.7) -/

/-- `X` is cut out by the polynomials of degree `≤ δ` vanishing on it. -/
def CutOutDeg {σ C : Type*} [Field C] (δ : ℕ) (X : Set (σ → C)) : Prop :=
  X = zeroLocus C (Ideal.span {f ∈ vanishingIdeal C X | f.totalDegree ≤ δ})

/-- A member of `Var.components` of a zero set of polynomials of degree `≤ D` is cut out in degree
`≤ (max D 1)^N`. -/
theorem cutOutDeg_of_mem_components {N D : ℕ} {C : Type*} [Field C] [IsAlgClosed C]
    (S : Set (MvPolynomial (Fin N) C)) (hS : ∀ f ∈ S, f.totalDegree ≤ D)
    {V : Set (Fin N → C)} (hVcomp : V ∈ Var.components (zeroLocus C (Ideal.span S))) :
    CutOutDeg (max D 1 ^ N) V := by
  classical
  have hZ : Var.IsClosedOver C C (zeroLocus C (Ideal.span S)) := ⟨_, rfl⟩
  have hdegV : Var.deg V ≤ ((max D 1 ^ N : ℕ) : ℕ∞) :=
    ((Var.ncard_components_le hZ).2 V hVcomp).trans
      (Var.deg_le_pow (le_max_right D 1) S (fun f hf => (hS f hf).trans (le_max_left D 1)) rfl)
  have hVcl : Var.IsClosedOver C C V := hVcomp.2.1.1
  have hcut := Var.eq_zeroLocus_deg_le hVcl (Var.deg_ne_top hVcl)
  unfold CutOutDeg
  apply le_antisymm
  · intro y hy
    rw [mem_zeroLocus_iff]
    intro f hf
    exact (mem_vanishingIdeal_iff.mp ((Ideal.span_le.mpr (Set.sep_subset _ _)) hf)) y hy
  · conv_rhs => rw [hcut]
    apply zeroLocus_anti_mono
    apply Ideal.span_mono
    intro f hf
    refine ⟨hf.1, ?_⟩
    exact_mod_cast hf.2.trans hdegV

/-- Every irreducible component of a zero set of polynomials of degree `≤ D` in `N` variables is
cut out in degree `≤ (max D 1)^N`. -/
theorem component_cutOutDeg_fin {N D : ℕ} {C : Type*} [Field C] [IsAlgClosed C]
    (S : Set (MvPolynomial (Fin N) C)) (hS : ∀ f ∈ S, f.totalDegree ≤ D)
    (V : Set (Fin N → C)) (hV : IsComponentOf V (zeroLocus C (Ideal.span S))) :
    CutOutDeg (max D 1 ^ N) V := by
  obtain ⟨⟨⟨J, hJ⟩, hprime⟩, hVZ, hmax⟩ := hV
  have hVne : V.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hprime.ne_top (vanishingIdeal_empty)
  refine cutOutDeg_of_mem_components S hS ⟨hVZ, ⟨⟨J, hJ⟩, hVne, hprime⟩, fun C' hVC' hC'Z hC' => ?_⟩
  exact hmax C' ⟨hC'.1, hC'.2.2⟩ hVC' hC'Z

/-- The low-degree part of `I(X)` determines the closure of `X`. -/
def LowDegDet {σ C : Type*} [Field C] (δ : ℕ) (X : Set (σ → C)) : Prop :=
  ∀ y : σ → C, (∀ f ∈ vanishingIdeal C X, f.totalDegree ≤ δ → aeval y f = 0) →
    ∀ f ∈ vanishingIdeal C X, aeval y f = 0

theorem cutOutDeg_closure_iff {σ C : Type*} [Field C] (δ : ℕ) (X : Set (σ → C)) :
    CutOutDeg δ (zeroLocus C (vanishingIdeal C X)) ↔ LowDegDet δ X := by
  have hIX : vanishingIdeal C (zeroLocus C (vanishingIdeal C X)) = vanishingIdeal C X :=
    le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X))
      (le_vanishingIdeal_zeroLocus _)
  unfold CutOutDeg LowDegDet
  rw [hIX, zeroLocus_span]
  constructor
  · intro h y hy
    have : y ∈ zeroLocus C (vanishingIdeal C X) := by
      rw [h]; exact fun f hf => hy f hf.1 hf.2
    exact this
  · intro h
    ext y
    constructor
    · intro hy f hf
      exact hy f hf.1
    · intro hy
      exact h y fun f hf hdeg => hy f ⟨hf, hdeg⟩

/-- The core of `constr_closure_cutOutDeg`: a finite union of sets `Z_j ∖ V(g_j)`, with `Z_j` cut
out by polynomials of degree `≤ D`, has closure cut out in degree `≤ r (max D 1)^N (max D 1)^N`. -/
theorem lowDegDet_union {N D r : ℕ} {C : Type*} [Field C] [IsAlgClosed C]
    (S : Fin r → Set (MvPolynomial (Fin N) C)) (hS : ∀ j, ∀ f ∈ S j, f.totalDegree ≤ D)
    (g : Fin r → MvPolynomial (Fin N) C) :
    LowDegDet (r * max D 1 ^ N * max D 1 ^ N)
      {y | ∃ j, y ∈ zeroLocus C (Ideal.span (S j)) ∧ aeval y (g j) ≠ 0} := by
  classical
  set X := {y | ∃ j, y ∈ zeroLocus C (Ideal.span (S j)) ∧ aeval y (g j) ≠ 0} with hXdef
  set D1 := max D 1 ^ N with hD1
  let Z : Fin r → Set (Fin N → C) := fun j => zeroLocus C (Ideal.span (S j))
  have hZcl : ∀ j, Var.IsClosedOver C C (Z j) := fun j => ⟨_, rfl⟩
  have hfin : ∀ j, (Var.components (Z j)).Finite := fun j => (Var.components_finite (hZcl j)).1
  let good : Fin r → Finset (Set (Fin N → C)) := fun j =>
    (hfin j).toFinset.filter fun V => ∃ x ∈ V, aeval x (g j) ≠ 0
  intro y hy f0 hf0
  by_contra hf0y
  -- good components contain no point where `f0` is nonzero
  have hnot : ∀ j, ∀ V ∈ good j, y ∉ V := by
    intro j V hV hyV
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hV
    obtain ⟨hVc, x0, hx0V, hx0g⟩ := hV
    have hprime : (vanishingIdeal C V).IsPrime := hVc.2.1.2.2
    have hmul : f0 * g j ∈ vanishingIdeal C V := by
      rw [mem_vanishingIdeal_iff]
      intro x hxV
      by_cases hgx : aeval x (g j) = 0
      · rw [map_mul, hgx, mul_zero]
      · rw [map_mul, (mem_vanishingIdeal_iff.mp hf0) x ⟨j, hVc.1 hxV, hgx⟩, zero_mul]
    rcases hprime.mem_or_mem hmul with h | h
    · exact hf0y ((mem_vanishingIdeal_iff.mp h) y hyV)
    · exact hx0g ((mem_vanishingIdeal_iff.mp h) x0 hx0V)
  -- separating equations of low degree
  have hsep : ∀ j, ∀ V ∈ good j, ∃ f ∈ vanishingIdeal C V, f.totalDegree ≤ D1 ∧ aeval y f ≠ 0 := by
    intro j V hV
    have hV' := hV
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hV'
    have hcut := cutOutDeg_of_mem_components (S j) (hS j) hV'.1
    have hyV := hnot j V hV
    rw [hcut, zeroLocus_span] at hyV
    simp only [Set.mem_ofPred_eq, not_forall] at hyV
    obtain ⟨f, ⟨hf, hfdeg⟩, hfy⟩ := hyV
    exact ⟨f, hf, hfdeg, hfy⟩
  choose! F hFI hFdeg hFy using hsep
  let G : Finset (Σ _ : Fin r, Set (Fin N → C)) := Finset.univ.sigma good
  let P : MvPolynomial (Fin N) C := ∏ x ∈ G, F x.1 x.2
  have hPy : aeval y P ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun x hx =>
      hFy x.1 x.2 (Finset.mem_sigma.mp hx).2
  have hPX : P ∈ vanishingIdeal C X := by
    rw [mem_vanishingIdeal_iff]
    rintro x ⟨j, hxZ, hxg⟩
    have hxU : x ∈ ⋃₀ Var.components (Z j) := (Var.components_finite (hZcl j)).2 ▸ hxZ
    obtain ⟨V, hVc, hxV⟩ := hxU
    have hVg : V ∈ good j := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hVc, x, hxV, hxg⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (i := ⟨j, V⟩) (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hVg⟩)
      ((mem_vanishingIdeal_iff.mp (hFI j V hVg)) x hxV)
  have hcardG : G.card ≤ r * D1 := by
    rw [Finset.card_sigma]
    calc ∑ j, (good j).card ≤ ∑ _j : Fin r, D1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : (good j).card ≤ (hfin j).toFinset.card := Finset.card_filter_le _ _
          have h2 : (((hfin j).toFinset.card : ℕ) : ℕ∞) ≤ (D1 : ℕ∞) := by
            rw [← Set.ncard_eq_toFinset_card _ (hfin j)]
            exact (Var.ncard_components_le (hZcl j)).1.trans
              (Var.deg_le_pow (le_max_right D 1) (S j)
                (fun f hf => (hS j f hf).trans (le_max_left D 1)) rfl)
          exact h1.trans (by exact_mod_cast h2)
      _ = r * D1 := by simp
  have hPdeg : P.totalDegree ≤ r * D1 * D1 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ x ∈ G, (F x.1 x.2).totalDegree ≤ ∑ _x ∈ G, D1 :=
          Finset.sum_le_sum fun x hx => hFdeg x.1 x.2 (Finset.mem_sigma.mp hx).2
      _ = G.card * D1 := by simp
      _ ≤ r * D1 * D1 := Nat.mul_le_mul_right _ hcardG
  exact hPy (hy P hPX hPdeg)

/-! ### 2. Closures of constructible fibres (input of `thm:UASgeneral`) -/

/-! `constr_closure_cutOutDeg` is proved in §5 below, after the specialization lemmas. -/

/-! ### 3. The dimension criterion -/

/-- If `k ≤ dim Z`, then some `k` coordinates are algebraically independent on `Z`. -/
theorem exists_indep_coords {N : ℕ} {C : Type*} [Field C] [IsAlgClosed C] {Z : Set (Fin N → C)}
    {k : ℕ} (hk : (k : WithBot ℕ∞) ≤ varDim Z) :
    ∃ T : Fin k ↪ Fin N, ∀ p : MvPolynomial (Fin k) C, rename T p ∈ vanishingIdeal C Z → p = 0 := by
  classical
  let R := MvPolynomial (Fin N) C
  set Z' : Set (Fin N → C) := zeroLocus C (vanishingIdeal C Z) with hZ'
  have hIZ' : vanishingIdeal C Z' = vanishingIdeal C Z :=
    le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le Z))
      (le_vanishingIdeal_zeroLocus _)
  have hZne : Z'.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    have htop : vanishingIdeal C Z = ⊤ := by rw [← hIZ', h0, vanishingIdeal_empty]
    have : varDim Z = ⊥ := by
      unfold varDim
      rw [htop]
      exact ringKrullDim_eq_bot_of_subsingleton
    rw [this] at hk
    exact absurd hk (by simp)
  obtain ⟨V, hVcomp, hdimV⟩ := Var.exists_component_dim_eq (Ω := C) ⟨_, rfl⟩ hZne
  have hVZ : V ⊆ Z' := hVcomp.1
  let P : Ideal R := vanishingIdeal C V
  have hP : P.IsPrime := hVcomp.2.1.2.2
  have hIP : vanishingIdeal C Z ≤ P := hIZ' ▸ vanishingIdeal_anti_mono hVZ
  let A := R ⧸ P
  have : IsDomain A := Ideal.Quotient.isDomain P
  have hlt : Algebra.trdeg C A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  have hD : ringKrullDim A = n := (Var.ringKrullDim_eq_trdeg_of_fg (F := C) n).mpr hn
  have hkn : k ≤ n := by
    have h1 : (k : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      calc (k : WithBot ℕ∞) ≤ varDim Z := hk
        _ = Var.dim Z' := (WeakZilberPink.varDim_closure Z).symm
        _ = Var.dim V := hdimV.symm
        _ = n := hD
    exact_mod_cast h1
  let xb : Fin N → A := fun i => Ideal.Quotient.mk P (X i)
  have hadj : Algebra.adjoin C (Set.range xb) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, eq_top_iff]
    rintro a -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨f, ?_⟩
    change aeval xb f = Ideal.Quotient.mkₐ C P f
    rw [show (Ideal.Quotient.mkₐ C P : R →ₐ[C] A) = aeval xb from
      MvPolynomial.algHom_ext fun i => by simp [xb]]
  have : Algebra.IsAlgebraic (Algebra.adjoin C (Set.range xb)) A := by
    rw [hadj]
    refine ⟨fun a => ⟨Polynomial.X - Polynomial.C ⟨a, trivial⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩⟩
    simp
  have : FaithfulSMul C A := (faithfulSMul_iff_algebraMap_injective C A).2
    (algebraMap C A).injective
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := C) (Set.range xb)
  have hcard : Cardinal.mk t = n := by rw [htb.cardinalMk_eq_trdeg, hn]
  have hemb : Nonempty (Fin k ↪ t) := by
    rw [← Cardinal.lift_mk_le']
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast, hcard, Cardinal.lift_natCast]
    exact_mod_cast hkn
  obtain ⟨emb⟩ := hemb
  choose f hf using fun y : t => hts y.2
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← hf a, ← hf b, hab]
  refine ⟨emb.trans ⟨f, hfinj⟩, fun p hp => ?_⟩
  have hind : AlgebraicIndependent C (fun i : Fin k => ((emb i : t) : A)) :=
    htb.1.comp _ emb.injective
  have hxb : (fun i : Fin k => ((emb i : t) : A)) = fun i => xb (f (emb i)) := by
    funext i; exact (hf (emb i)).symm
  rw [hxb, algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hind
  apply hind
  have h0 : Ideal.Quotient.mk P (rename (emb.trans ⟨f, hfinj⟩) p) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hp)
  rw [← h0]
  change aeval _ p = Ideal.Quotient.mkₐ C P (rename _ p)
  rw [← AlgHom.comp_apply]
  have hcomp : (Ideal.Quotient.mkₐ C P).comp (rename (emb.trans ⟨f, hfinj⟩)) =
      aeval (fun i => xb (f (emb i))) :=
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, rename_X, aeval_X]
      rfl
  rw [hcomp]

/-- `dim Z < k` iff for every choice of `k` coordinates there is a certificate `∑ h_j F_j`, a
nonzero polynomial in these coordinates, with exponents of the `h_j` bounded by `B(N, D)`. -/
theorem dim_lt_iff_certificate.{u} (N D k : ℕ) : ∃ B : ℕ, ∀ (C : Type u) [Field C] [IsAlgClosed C]
    {s : ℕ} (F : Fin s → MvPolynomial (Fin N) C), (∀ j, (F j).totalDegree ≤ D) →
    (varDim (zeroLocus C (Ideal.span (Set.range F))) < k ↔
      ∀ T : Fin k ↪ Fin N, ∃ h : Fin s → MvPolynomial (Fin N) C,
        (∀ j, ∀ μ ∈ (h j).support, ∀ i, μ i ≤ B) ∧
        (∑ j, h j * F j) ≠ 0 ∧ (∑ j, h j * F j) ∈ Set.range (rename T)) := by
  classical
  obtain ⟨Cn, hCn⟩ := Var.effective_nullstellensatz.{u, u} N
  set D1 := max D 1 with hD1
  set D2 := D1 ^ N with hD2
  set D' := max D1 D2 with hD'
  refine ⟨D' ^ Cn, fun C _ _ s F hF => ?_⟩
  set Z := zeroLocus C (Ideal.span (Set.range F)) with hZdef
  have hZcl : Var.IsClosedOver C C Z := ⟨_, rfl⟩
  have hspanI : Ideal.span (Set.range F) ≤ vanishingIdeal C Z := le_vanishingIdeal_zeroLocus _
  constructor
  · intro hlt T
    -- the projection to the coordinates `T`
    let π : (Fin N → C) →ᵃ[C] (Fin k → C) := (LinearMap.funLeft C C T).toAffineMap
    have hπ : ∀ x, π x = x ∘ T := fun x => rfl
    set W := zeroLocus C (vanishingIdeal C (π '' Z)) with hWdef
    have hWcl : Var.IsClosedOver C C W := ⟨_, rfl⟩
    have hIW : vanishingIdeal C W = vanishingIdeal C (π '' Z) :=
      le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _))
        (le_vanishingIdeal_zeroLocus _)
    have hdegZ : Var.deg Z ≤ (D2 : ℕ∞) :=
      Var.deg_le_pow (le_max_right D 1) (Set.range F)
        (by rintro _ ⟨j, rfl⟩; exact (hF j).trans (le_max_left D 1)) rfl
    have hdegW : Var.deg W ≤ (D2 : ℕ∞) := (Var.deg_closure_image_le hZcl π).trans hdegZ
    have hrenZ : ∀ p : MvPolynomial (Fin k) C,
        rename T p ∈ vanishingIdeal C Z → p ∈ vanishingIdeal C (π '' Z) := by
      intro p hp
      rw [mem_vanishingIdeal_iff] at hp ⊢
      rintro _ ⟨x, hx, rfl⟩
      rw [hπ, ← hp x hx, aeval_rename]
    -- a nonzero equation of low degree for the projection
    obtain ⟨p₁, hp₁I, hp₁0, hp₁deg⟩ : ∃ p₁ ∈ vanishingIdeal C (π '' Z), p₁ ≠ 0 ∧
        p₁.totalDegree ≤ D2 := by
      by_contra hno
      push Not at hno
      have hcut := Var.eq_zeroLocus_deg_le hWcl (Var.deg_ne_top hWcl)
      have hbot : Ideal.span {f ∈ vanishingIdeal C W | (f.totalDegree : ℕ∞) ≤ Var.deg W} = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro f ⟨hfW, hfdeg⟩
        rw [hIW] at hfW
        by_contra hf0
        have := hno f hfW hf0
        have h2 : (f.totalDegree : ℕ∞) ≤ D2 := hfdeg.trans hdegW
        exact absurd (by exact_mod_cast h2) (not_le.mpr this)
      rw [hbot, zeroLocus_bot] at hcut
      have hall : ∀ p : MvPolynomial (Fin k) C, p ∈ vanishingIdeal C (π '' Z) → p = 0 := by
        intro p hp
        rw [← hIW, hcut] at hp
        apply MvPolynomial.funext
        intro x
        simpa using (mem_vanishingIdeal_iff.mp hp) x trivial
      have hk : ((k : ℕ) : WithBot ℕ∞) ≤ Var.dim Z :=
        Var.v5cw_card_le_dim T fun p hp => hall p (hrenZ p hp)
      exact absurd hlt (not_lt.mpr hk)
    set g := rename T p₁ with hg
    have hgdeg : g.totalDegree ≤ D2 := (totalDegree_rename_le _ _).trans hp₁deg
    have hgZ : g ∈ vanishingIdeal C Z := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [hg, aeval_rename]
      exact (mem_vanishingIdeal_iff.mp hp₁I) _ ⟨x, hx, rfl⟩
    have hD'1 : 1 ≤ D' := (le_max_right D 1).trans (le_max_left D1 D2)
    obtain ⟨e, he1, -, h, hhdeg, hgeq⟩ := hCn C C s D' hD'1 F g
      (fun j => (hF j).trans ((le_max_left D 1).trans (le_max_left D1 D2)))
      (hgdeg.trans (le_max_right D1 D2))
      (fun x hx => (mem_vanishingIdeal_iff.mp hgZ) x (by
        rw [hZdef, zeroLocus_span]
        rintro _ ⟨j, rfl⟩
        exact hx j))
    refine ⟨h, fun j μ hμ i => ?_, ?_, ?_⟩
    · exact (monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree _ i).trans (hhdeg j))
    · rw [← hgeq]
      exact pow_ne_zero _ (fun h0 => hp₁0 (rename_injective T T.injective (by simpa [hg] using h0)))
    · exact ⟨p₁ ^ e, by rw [map_pow, ← hg, hgeq]⟩
  · intro hcert
    by_contra hge
    have hk : ((k : ℕ) : WithBot ℕ∞) ≤ varDim Z := not_lt.mp hge
    obtain ⟨T, hT⟩ := exists_indep_coords hk
    obtain ⟨h, -, hne, q, hq⟩ := hcert T
    have hmem : (∑ j, h j * F j) ∈ vanishingIdeal C Z :=
      hspanI (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
    rw [← hq] at hmem hne
    exact hne (by rw [hT q hmem, map_zero])

/-! ### 4. Fibre dimension is quantifier-free (Stacks 05F9, 05F8) -/

section QFDim

universe v

variable {Kb : Type*} [Field Kb]

/-- Specialization of a polynomial in `y, c` at the parameter `c`. -/
def spec {N m : ℕ} {C : Type*} [Field C] [Algebra Kb C] (c : Fin m → C)
    (f : MvPolynomial (Fin N ⊕ Fin m) Kb) : MvPolynomial (Fin N) C :=
  aeval (Sum.elim X (fun i => MvPolynomial.C (c i))) (map (algebraMap Kb C) f)

theorem aeval_spec {N m : ℕ} {C : Type*} [Field C] [Algebra Kb C] (c : Fin m → C)
    (f : MvPolynomial (Fin N ⊕ Fin m) Kb) (y : Fin N → C) :
    aeval y (spec c f) = aeval (Sum.elim y c) f := by
  have h : ((aeval y).toRingHom.comp ((aeval (Sum.elim X (fun i => MvPolynomial.C (c i)))).toRingHom.comp
      (MvPolynomial.map (algebraMap Kb C)))) = (aeval (Sum.elim y c)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [MvPolynomial.algebraMap_eq]
    · intro i; cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin N ⊕ Fin m) Kb →+* C => φ f) h

theorem spec_eq_map {N m : ℕ} {C : Type*} [Field C] [Algebra Kb C] (c : Fin m → C)
    (f : MvPolynomial (Fin N ⊕ Fin m) Kb) :
    spec c f = MvPolynomial.map (aeval c).toRingHom (sumAlgEquiv Kb (Fin N) (Fin m) f) := by
  have h : ((aeval (Sum.elim X (fun i => MvPolynomial.C (c i)))).toRingHom.comp
      (MvPolynomial.map (algebraMap Kb C))) = (MvPolynomial.map (aeval c).toRingHom).comp
        (sumAlgEquiv Kb (Fin N) (Fin m)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sumAlgEquiv_C_inl, MvPolynomial.algebraMap_eq]
    · intro i; cases i <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact congrArg (fun φ : MvPolynomial (Fin N ⊕ Fin m) Kb →+* MvPolynomial (Fin N) C => φ f) h

theorem totalDegree_spec_le {N m : ℕ} {C : Type*} [Field C] [Algebra Kb C] (c : Fin m → C)
    (f : MvPolynomial (Fin N ⊕ Fin m) Kb) : (spec c f).totalDegree ≤ f.totalDegree := by
  refine (DenisAxSchanuel.Var.totalDegree_aeval_le_one (Ω := C) _ ?_ _).trans ?_
  · intro i
    cases i with
    | inl i => simp
    | inr i => simp
  · unfold totalDegree
    exact Finset.sup_mono (support_map_subset _ _)

theorem fibre_eq_zeroLocus_spec {N m s : ℕ} {C : Type*} [Field C] [Algebra Kb C]
    (fs : Fin s → MvPolynomial (Fin N ⊕ Fin m) Kb) (c : Fin m → C) :
    fibre (Ideal.span (Set.range fs)) c =
      zeroLocus C (Ideal.span (Set.range fun j => spec c (fs j))) := by
  ext y
  rw [zeroLocus_span]
  simp only [fibre, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_spec]
  constructor
  · intro h j
    exact h _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h f hf
    have hle : Ideal.span (Set.range fs) ≤ RingHom.ker (aeval (Sum.elim y c)).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact h j
    exact hle hf

/-- `fibreDim_lt_qf` for `ι = Fin N`. -/
theorem fibreDim_lt_qf_fin {N m : ℕ} (I : Ideal (MvPolynomial (Fin N ⊕ Fin m) Kb)) (k : ℕ) :
    ∃ Φ : QFFormula Kb (Fin m), ∀ (C : Type v) [Field C] [IsAlgClosed C] [Algebra Kb C]
      (c : Fin m → C), Φ.Holds c ↔ varDim (fibre I c) < k := by
  classical
  obtain ⟨s, fs, hfs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Ideal.fg_of_isNoetherianRing I)
  have hI : I = Ideal.span (Set.range fs) := hfs.symm
  subst hI
  set D := Finset.univ.sup fun j => (fs j).totalDegree with hD
  have hdeg : ∀ j, (fs j).totalDegree ≤ D := fun j => Finset.le_sup (f := fun j => (fs j).totalDegree)
    (Finset.mem_univ j)
  obtain ⟨B, hB⟩ := dim_lt_iff_certificate.{v} N D k
  let Fp : Fin s → MvPolynomial (Fin N) (MvPolynomial (Fin m) Kb) :=
    fun j => sumAlgEquiv Kb (Fin N) (Fin m) (fs j)
  let Mp := coefMat B (B + D) Fp
  choose Φ hΦ using fun T : Fin k ↪ Fin N =>
    rankLt_qf (Mp.submatrix (Subtype.val : OffRows (E := B + D) T → _) id) Mp
  refine ⟨finAnd Φ, fun C _ _ _ c => ?_⟩
  have hM : Mp.map (aeval c) = coefMat B (B + D) (fun j => spec c (fs j)) := by
    rw [show (Mp.map (aeval c)) = Mp.map (aeval c).toRingHom from rfl, coefMat_map]
    simp only [spec_eq_map, Fp]
  rw [holds_finAnd, fibre_eq_zeroLocus_spec,
    hB C (fun j => spec c (fs j)) fun j => (totalDegree_spec_le c (fs j)).trans (hdeg j)]
  refine forall_congr' fun T => ?_
  rw [hΦ, ← Matrix.submatrix_map, hM, ← exists_ker_diff_iff,
    certificate_iff_ker B _ (fun j => (totalDegree_spec_le c (fs j)).trans (hdeg j))]

theorem withBot_lt_succ_iff (x : WithBot ℕ∞) (d : ℕ) :
    x < ((d + 1 : ℕ) : WithBot ℕ∞) ↔ x ≤ (d : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      simp
      intro h
      exact ENat.natCast_ne_top d (WithBot.coe_injective h)
    | coe y =>
      have h1 : (((y : ℕ∞)) : WithBot ℕ∞) = ((y : ℕ) : WithBot ℕ∞) := rfl
      rw [h1, Nat.cast_lt, Nat.cast_le]
      omega

theorem withBot_eq_iff (x : WithBot ℕ∞) (d : ℕ) :
    x = (d : WithBot ℕ∞) ↔ x < ((d + 1 : ℕ) : WithBot ℕ∞) ∧ ¬ x < (d : WithBot ℕ∞) := by
  rw [withBot_lt_succ_iff, not_lt]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem varDim_lt_zero_iff {σ C : Type*} [Field C] (X : Set (σ → C)) :
    varDim X < ((0 : ℕ) : WithBot ℕ∞) ↔ X = ∅ := by
  have hb : varDim X < ((0 : ℕ) : WithBot ℕ∞) ↔ varDim X = ⊥ := by
    induction (varDim X) using WithBot.recBotCoe with
    | bot => simp
    | coe y =>
      simp only [WithBot.coe_ne_bot, iff_false, not_lt]
      exact_mod_cast (zero_le (a := y))
  rw [hb, varDim, ringKrullDim_eq_bot_iff_subsingleton, Ideal.Quotient.subsingleton_iff]
  constructor
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 : (1 : MvPolynomial σ C) ∈ vanishingIdeal C X := h ▸ Submodule.mem_top
    have := (mem_vanishingIdeal_iff.mp h1) x hx
    simp at this
  · rintro rfl
    exact vanishingIdeal_empty

/-- **Fibre dimension is quantifier-free, uniformly in `C`.** -/
theorem fibreDim_lt_qf {ι : Type*} [Fintype ι] {m : ℕ} (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb))
    (k : ℕ) : ∃ Φ : QFFormula Kb (Fin m), ∀ (C : Type v) [Field C] [IsAlgClosed C] [Algebra Kb C]
      (c : Fin m → C), Φ.Holds c ↔ varDim (fibre I c) < k := by
  classical
  let e := Fintype.equivFin ι
  let I' : Ideal (MvPolynomial (Fin (Fintype.card ι) ⊕ Fin m) Kb) :=
    I.map (rename (Sum.map e id))
  obtain ⟨Φ, hΦ⟩ := fibreDim_lt_qf_fin I' k
  refine ⟨Φ, fun C _ _ _ c => ?_⟩
  rw [hΦ]
  have hfib : fibre I' c = (fun y => y ∘ e.symm) '' fibre I c := by
    ext z
    have hz : ∀ g : MvPolynomial (ι ⊕ Fin m) Kb,
        aeval (Sum.elim z c) (rename (Sum.map e id) g) = aeval (Sum.elim (z ∘ e) c) g := by
      intro g
      rw [aeval_rename, Sum.elim_comp_map]
      rfl
    constructor
    · intro hzI
      refine ⟨z ∘ e, fun g hg => ?_, by funext i; simp⟩
      rw [← hz]
      exact hzI _ (Ideal.mem_map_of_mem _ hg)
    · rintro ⟨y, hy, rfl⟩ f hf
      have hle : I' ≤ RingHom.ker (aeval (Sum.elim (y ∘ e.symm) c)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro g hg
        change aeval (Sum.elim (y ∘ e.symm) c) (rename (Sum.map e id) g) = 0
        rw [hz]
        have : (y ∘ e.symm) ∘ e = y := by funext i; simp
        rw [this]
        exact hy g hg
      exact hle hf
  rw [hfib, WeakZilberPink.varDim_reindex]

theorem fibreDim_le_qf {ι : Type*} [Fintype ι] {m : ℕ} (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb))
    (d : ℕ) : ∃ Φ : QFFormula Kb (Fin m), ∀ (C : Type v) [Field C] [IsAlgClosed C] [Algebra Kb C]
      (c : Fin m → C), Φ.Holds c ↔ varDim (fibre I c) ≤ d := by
  obtain ⟨Φ, hΦ⟩ := fibreDim_lt_qf I (d + 1)
  refine ⟨Φ, fun C _ _ _ c => ?_⟩
  rw [hΦ, withBot_lt_succ_iff]

theorem fibreDim_eq_qf {ι : Type*} [Fintype ι] {m : ℕ} (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb))
    (d : ℕ) : ∃ Φ : QFFormula Kb (Fin m), ∀ (C : Type v) [Field C] [IsAlgClosed C] [Algebra Kb C]
      (c : Fin m → C), Φ.Holds c ↔ varDim (fibre I c) = d := by
  obtain ⟨Φ1, hΦ1⟩ := fibreDim_lt_qf I (d + 1)
  obtain ⟨Φ2, hΦ2⟩ := fibreDim_lt_qf I d
  refine ⟨.and Φ1 (.not Φ2), fun C _ _ _ c => ?_⟩
  simp only [QFFormula.Holds]
  rw [hΦ1 C c, hΦ2 C c]
  exact (withBot_eq_iff _ d).symm

theorem fibre_empty_qf {ι : Type*} [Fintype ι] {m : ℕ} (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb)) :
    ∃ Φ : QFFormula Kb (Fin m), ∀ (C : Type v) [Field C] [IsAlgClosed C] [Algebra Kb C]
      (c : Fin m → C), Φ.Holds c ↔ fibre I c = ∅ := by
  obtain ⟨Φ, hΦ⟩ := fibreDim_lt_qf I 0
  exact ⟨Φ, fun C _ _ _ c => (hΦ C c).trans (varDim_lt_zero_iff _)⟩

end QFDim


/-! ### 5. Closures of constructible fibres (input of `thm:UASgeneral`) -/

section Constr

theorem lowDegDet_of_image_equiv {σ τ C : Type*} [Field C] (e : σ ≃ τ) {δ : ℕ}
    {X : Set (σ → C)} (h : LowDegDet δ ((fun x => x ∘ e.symm) '' X)) : LowDegDet δ X := by
  intro y hy f hf
  have hmem : ∀ f' ∈ vanishingIdeal C ((fun x => x ∘ e.symm) '' X),
      rename e.symm f' ∈ vanishingIdeal C X := by
    intro f' hf'
    rw [mem_vanishingIdeal_iff] at hf' ⊢
    intro x hx
    rw [aeval_rename]
    exact hf' _ ⟨x, hx, rfl⟩
  have hfe : rename e f ∈ vanishingIdeal C ((fun x => x ∘ e.symm) '' X) := by
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [aeval_rename]
    have : (x ∘ e.symm) ∘ e = x := by funext i; simp
    rw [this]
    exact (mem_vanishingIdeal_iff.mp hf) x hx
  have := h (y ∘ e.symm) (fun f' hf' hdeg => by
    have h1 := hy _ (hmem f' hf') ((totalDegree_rename_le _ _).trans hdeg)
    rwa [aeval_rename] at h1) _ hfe
  rw [aeval_rename] at this
  have h2 : (y ∘ e.symm) ∘ e = y := by funext i; simp
  rwa [h2] at this

theorem aeval_rename_sumMap {σ τ K₀ C : Type*} [Field K₀] [Field C] [Algebra K₀ C] {m : ℕ}
    (e : σ ≃ τ) (z : τ → C) (c : Fin m → C) (f : MvPolynomial (σ ⊕ Fin m) K₀) :
    aeval (Sum.elim z c) (rename (Sum.map e id) f) = aeval (Sum.elim (z ∘ e) c) f := by
  rw [aeval_rename, Sum.elim_comp_map]
  rfl

theorem forall_mem_map_rename_iff {σ τ K₀ C : Type*} [Field K₀] [Field C] [Algebra K₀ C] {m : ℕ}
    (e : σ ≃ τ) (I : Ideal (MvPolynomial (σ ⊕ Fin m) K₀)) (z : τ → C) (c : Fin m → C) :
    (∀ f ∈ I.map (rename (Sum.map e id)), aeval (Sum.elim z c) f = 0) ↔
      ∀ f ∈ I, aeval (Sum.elim (z ∘ e) c) f = 0 := by
  constructor
  · intro h f hf
    rw [← aeval_rename_sumMap]
    exact h _ (Ideal.mem_map_of_mem _ hf)
  · intro h f hf
    have hle : I.map (rename (Sum.map e id)) ≤ RingHom.ker (aeval (Sum.elim z c)).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro g hg
      change aeval (Sum.elim z c) (rename (Sum.map e id) g) = 0
      rw [aeval_rename_sumMap]
      exact h g hg
    exact hle hf

/-- The Zariski closures of the fibres of a constructible set are cut out in bounded degree,
uniformly in the algebraically closed field `C` and the parameter `c`. -/
theorem constr_closure_cutOutDeg {K₀ : Type*} [Field K₀] {σ : Type*} [Fintype σ] {m : ℕ}
    (W : Constr K₀ (σ ⊕ Fin m)) : ∃ δ : ℕ, ∀ (C : Type*) [Field C] [IsAlgClosed C] [Algebra K₀ C]
      (c : Fin m → C), CutOutDeg δ (zeroLocus C (vanishingIdeal C (fibreSet (W.pts C) c))) := by
  classical
  let e := Fintype.equivFin σ
  set N := Fintype.card σ
  let I' : Fin W.k → Ideal (MvPolynomial (Fin N ⊕ Fin m) K₀) :=
    fun j => (W.I j).map (rename (Sum.map e id))
  let g' : Fin W.k → MvPolynomial (Fin N ⊕ Fin m) K₀ := fun j => rename (Sum.map e id) (W.g j)
  have hfg : ∀ j, ∃ s : ℕ, ∃ fs : Fin s → MvPolynomial (Fin N ⊕ Fin m) K₀,
      Submodule.span (MvPolynomial (Fin N ⊕ Fin m) K₀) (Set.range fs) = I' j := fun j =>
    Submodule.fg_iff_exists_fin_generating_family.mp (Ideal.fg_of_isNoetherianRing _)
  choose s fs hfs using hfg
  let D : ℕ := Finset.univ.sup fun x : (Σ j, Fin (s j)) => (fs x.1 x.2).totalDegree
  have hdeg : ∀ j i, (fs j i).totalDegree ≤ D := fun j i =>
    Finset.le_sup (f := fun x : (Σ j, Fin (s j)) => (fs x.1 x.2).totalDegree) (Finset.mem_univ ⟨j, i⟩)
  refine ⟨W.k * max D 1 ^ N * max D 1 ^ N, fun C _ _ _ c => ?_⟩
  rw [cutOutDeg_closure_iff]
  apply lowDegDet_of_image_equiv e
  have hX : (fun x => x ∘ e.symm) '' fibreSet (W.pts C) c =
      {y | ∃ j, y ∈ zeroLocus C (Ideal.span (Set.range fun i => spec c (fs j i))) ∧
        aeval y (spec c (g' j)) ≠ 0} := by
    ext z
    simp only [Set.mem_image, fibreSet, Constr.pts, Set.mem_ofPred_eq]
    have hz : ∀ j, z ∈ zeroLocus C (Ideal.span (Set.range fun i => spec c (fs j i))) ↔
        ∀ f ∈ W.I j, aeval (Sum.elim (z ∘ e) c) f = 0 := by
      intro j
      rw [← fibre_eq_zeroLocus_spec]
      change (∀ f ∈ Ideal.span (Set.range (fs j)), _) ↔ _
      rw [show Ideal.span (Set.range (fs j)) = I' j from hfs j]
      exact forall_mem_map_rename_iff e (W.I j) z c
    simp only [hz, aeval_spec, g', aeval_rename_sumMap]
    constructor
    · rintro ⟨y, ⟨j, hj1, hj2⟩, rfl⟩
      have : (y ∘ e.symm) ∘ e = y := by funext i; simp
      exact ⟨j, by rw [this]; exact hj1, by rw [this]; exact hj2⟩
    · rintro ⟨j, hj1, hj2⟩
      exact ⟨z ∘ e, ⟨j, hj1, hj2⟩, by funext i; simp⟩
  rw [hX]
  exact lowDegDet_union (fun j => Set.range fun i => spec c (fs j i))
    (fun j => by rintro _ ⟨i, rfl⟩; exact (totalDegree_spec_le c _).trans (hdeg j i))
    (fun j => spec c (g' j))

end Constr

end

end WeakZilberPink.FibreDim
