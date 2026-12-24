module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Infra.UltraMinor
public import DrinfeldWeakZilberPink.Infra.AddSubstBasics

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Task A4, general helpers for `prop:multiscale` and `thm:ultraAS`

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section 5.4
("Ultraproducts and Frobenius scales"). Field-theoretic and ultraproduct helpers used by
`WeakZilberPink/Proofs/UltraAS.lean`, independent of Drinfeld modules.

* `HSStructure.trivial`: the trivial structure `D(f) = f` (used at indices outside the good set).
* `HSStructure.mem_constField_of_isExpPair`: if `(x, z)` is an exponential pair and `x` is a
  constant, then `z` is a constant (manuscript: "`e_ψ(κ_c)` is constant by (HSE)").
* `algebraicIndependent_map_subfield`: algebraic independence over a subfield `F` transports
  along a ring hom `Φ` to independence over `Φ(F)`.
* `exists_algebraicIndependent_of_tower`: Lemma `lem:tower` in independence form.
* `HSStructure.exists_jacMinor_ne_zero`: full column rank gives a nonzero maximal minor.
* `exists_ringKrullDim_SS_eq`, `mk_eq_zero_of_ringKrullDim_eq_zero`: dimension of a formal family.
* `Ultrafilter.exists_eventually_of_finite`: a finite disjunction along an ultrafilter.
* `Twist p K e`: the field `K` with the `Kb`-algebra structure `c ↦ c^{p^{-e}}`. Via Frobenius
  `g ↦ g^{p^e}` it is isomorphic to `K^{p^e}` with its own `Kb`-structure, and the original
  structure `D` on `Twist p K e` corresponds to the Frobenius rescaling `D_{[e]}` of the
  manuscript. `twistFrob` is the induced map of ultraproducts
  `∏ Twist p K_N e_N / U → ∏ K_N / U`, `[g_N] ↦ [g_N^{p^{e_N}}]`.
-/

universe u v

namespace WeakZilberPink

open MvPowerSeries Filter

noncomputable section

/-! ### Hasse-Schmidt helpers -/

namespace HSStructure

variable {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K]

variable (k₀ K σ) in
/-- The trivial Hasse-Schmidt structure `D(f) = f`. -/
def trivial : HSStructure k₀ K σ where
  toRingHom := MvPowerSeries.C
  constantCoeff_apply' f := constantCoeff_C (σ := σ) f
  map_algebraMap' _ := rfl

/-- If `(x, z)` is an exponential pair and `x` is a constant, then `z` is a constant. -/
theorem mem_constField_of_isExpPair (D : HSStructure k₀ K σ) {Q : ℕ} (hQ : 0 < Q) (c : ℕ → K)
    {x z : K} (hx : x ∈ D.constField) (h : D.IsExpPair Q c x z) : z ∈ D.constField := by
  rw [HSStructure.mem_constField] at hx ⊢
  unfold HSStructure.IsExpPair at h
  rw [h, hx, sub_self]
  have h0 : addSubst Q c (0 : MvPowerSeries σ K) = 0 := addSubst_zero Q hQ c
  rw [h0, add_zero]

/-- Constants are killed by the derivations `δ_k`. -/
theorem delta_eq_zero_of_mem_constField [DecidableEq σ] (D : HSStructure k₀ K σ) {f : K}
    (hf : f ∈ D.constField) (k : σ) : D.delta k f = 0 := by
  rw [delta_apply, (D.mem_constField).1 hf, coeff_C, if_neg]
  intro h
  have := congrArg (fun m => m k) h
  simp at this

/-- Full column rank gives a nonzero maximal minor (with all columns). -/
theorem exists_jacMinor_ne_zero {h : ℕ} (D : HSStructure k₀ K (Fin h)) {ι : Type*} [Fintype ι]
    (x : ι → K) (hx : D.jacRank x = h) : ∃ r : Fin h → ι, D.jacMinor x r id ≠ 0 := by
  classical
  set A : Matrix ι (Fin h) K := Matrix.of fun (i : ι) (k : Fin h) => D.delta k (x i) with hA
  have hrank : A.rank = h := hx
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = h := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hsp,
      ← Matrix.rank_eq_finrank_span_row, hrank]
  let eκ : Fin h ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ eκ, ?_⟩
  have hli' : LinearIndependent K (A.row ∘ a ∘ eκ) := hli.comp eκ eκ.injective
  have hM : (Matrix.of fun (a' b : Fin h) => D.delta (id b) (x ((a ∘ eκ) a'))) =
      A.submatrix (a ∘ eκ) id := rfl
  have hrow : (A.submatrix (a ∘ eκ) id).row = A.row ∘ a ∘ eκ := rfl
  have hu : IsUnit (A.submatrix (a ∘ eκ) id) :=
    Matrix.linearIndependent_row_iff_isUnit.1 (hrow ▸ hli')
  unfold jacMinor
  rw [hM]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

end HSStructure

/-! ### Algebraic independence -/

/-- Algebraic independence over a subfield `F` transports along a ring hom `Φ` (automatically
injective) to independence over the image subfield `Φ(F)`. -/
theorem algebraicIndependent_map_subfield {K L : Type*} [Field K] [Field L] (Φ : K →+* L)
    (F : Subfield K) {ι : Type*} {v : ι → K} (hv : AlgebraicIndependent F v) :
    AlgebraicIndependent (F.map Φ) (fun i => Φ (v i)) := by
  let f0 : F →+* F.map Φ := (Φ.comp F.subtype).codRestrict (F.map Φ)
    (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
  have hf0 : ∀ y : F, ((f0 y : F.map Φ) : L) = Φ y := fun _ => rfl
  have hbij : Function.Bijective f0 := by
    refine ⟨fun a b hab => Subtype.ext (Φ.injective (by rw [← hf0, ← hf0, hab])), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hy
    exact ⟨⟨x, hx⟩, rfl⟩
  set eF : F ≃+* F.map Φ := RingEquiv.ofBijective f0 hbij
  rw [algebraicIndependent_iff] at hv ⊢
  intro P hP
  have hcomp : (Φ.comp ((algebraMap F K).comp (eF.symm : F.map Φ →+* F))) =
      algebraMap (F.map Φ) L := by
    ext x
    show Φ ((eF.symm x : F) : K) = (x : L)
    have h1 := congrArg Subtype.val (eF.apply_symm_apply x)
    rw [← h1]
    rfl
  have key : MvPolynomial.aeval (fun i => Φ (v i)) P =
      Φ (MvPolynomial.aeval v (MvPolynomial.map (eF.symm : F.map Φ →+* F) P)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_comp_left, hcomp]
    rfl
  rw [key, map_eq_zero_iff Φ Φ.injective] at hP
  have h0 := hv _ hP
  have hinj : Function.Injective (MvPolynomial.map (σ := ι) (eF.symm : F.map Φ →+* F)) :=
    MvPolynomial.map_injective _ eF.symm.injective
  exact hinj (by rw [h0, map_zero])

/-- **Manuscript `lem:tower`, independence form.** Let `𝒞 ⊆ F` be subfields of `K`, `v` a finite
family. If `a` is a family of elements of `F`, algebraically independent over `𝒞` and algebraic
over `𝒞[v]`, and the subfamily `v|_t` is algebraically independent over `F`, then some subfamily
of `v` with at least `|a| + |t|` members is algebraically independent over `𝒞`. -/
theorem exists_algebraicIndependent_of_tower {K : Type*} [Field K] (Cs F : Subfield K)
    (hCF : Cs ≤ F) {ι : Type*} [Finite ι] (v : ι → K) {κ : Type*} [Fintype κ] (a : κ → K)
    (ha : AlgebraicIndependent Cs a) (haF : ∀ k, a k ∈ F)
    (haI : ∀ k, IsAlgebraic (Algebra.adjoin Cs (Set.range v)) (a k))
    (t : Finset ι) (ht : AlgebraicIndependent F (fun j : t => v j)) :
    ∃ t' : Finset ι, Fintype.card κ + t.card ≤ t'.card ∧
      AlgebraicIndependent Cs (fun j : t' => v j) := by
  classical
  letI : Algebra Cs F := (Subfield.inclusion hCF).toAlgebra
  haveI : IsScalarTower Cs F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set w : t ⊕ κ → K := Sum.elim (fun j : t => v j) a with hwdef
  have hw : AlgebraicIndependent Cs w := by
    refine ha.sumElim_of_tower (S := F) ?_ ht
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨a k, haF k⟩, rfl⟩
  set M := AlgebraicIndependent.matroid Cs K
  have hI : M.Indep (Set.range w) := AlgebraicIndependent.matroid_indep_iff.2 hw.to_subtype_range
  have hsub : Set.range w ⊆ M.closure (Set.range v) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨j | k, rfl⟩
    · exact isAlgebraic_algebraMap
        (⟨v j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin Cs (Set.range v))
    · exact haI k
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range v) (by simp [M])
  have hle : (Set.range w).encard ≤ B.encard := by
    rw [hB.encard_eq_eRk, ← M.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset hsub
  obtain ⟨T, hTB, hTinj⟩ := Set.exists_image_eq_injOn_of_subset_range hB.subset
  have hTfin : T.Finite := Set.toFinite T
  refine ⟨hTfin.toFinset, ?_, ?_⟩
  · have h1 : (Set.range w).encard = (Fintype.card κ + t.card : ℕ) := by
      rw [← Set.image_univ, hw.injective.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
      simp [Fintype.card_sum, add_comm]
    have h2 : B.encard = (hTfin.toFinset.card : ℕ) := by
      rw [← hTB, hTinj.encard_image, ← hTfin.cast_ncard_eq, Set.ncard_eq_toFinset_card T hTfin]
    rw [h1, h2] at hle
    exact_mod_cast hle
  · have hBind : AlgebraicIndependent Cs (fun x : B => (x : K)) :=
      AlgebraicIndependent.matroid_indep_iff.1 hB.indep
    rw [← hTB, ← algebraicIndependent_image hTinj] at hBind
    exact hBind.comp (fun j : hTfin.toFinset => (⟨j.1, hTfin.mem_toFinset.1 j.2⟩ : T))
      (fun x y hxy => Subtype.ext (by simpa using congrArg Subtype.val hxy))

/-- A subfamily of an algebraically independent finite subfamily, of any smaller size. -/
theorem exists_algebraicIndependent_card_eq {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {ι : Type*} (v : ι → K) (t : Finset ι)
    (ht : AlgebraicIndependent R (fun j : t => v j)) {m : ℕ} (hm : m ≤ t.card) :
    ∃ t' : Finset ι, t'.card = m ∧ AlgebraicIndependent R (fun j : t' => v j) := by
  obtain ⟨t', ht't, hcard⟩ := Finset.exists_subset_card_eq hm
  refine ⟨t', hcard, ?_⟩
  exact ht.comp (fun j : t' => (⟨j.1, ht't j.2⟩ : t)) (fun a b hab => by
    exact Subtype.ext (by simpa using congrArg Subtype.val hab))

/-- A root of a monic polynomial whose coefficients are polynomials over `k₀ ⊆ 𝒞` in members
of the family `v` is algebraic over `𝒞[v]`. -/
theorem isAlgebraic_of_monic_aeval {K : Type*} [Field K] {k₀ : Type*} [CommRing k₀]
    [Algebra k₀ K] (Cs : Subfield K) (hk : ∀ c : k₀, algebraMap k₀ K c ∈ Cs) {ι J : Type*}
    (v : ι → K) (w : J → ι) (P : Polynomial (MvPolynomial J k₀)) (hP : P.Monic) (x : K)
    (hx : Polynomial.eval₂ (MvPolynomial.aeval (fun j => v (w j))).toRingHom x P = 0) :
    IsAlgebraic (Algebra.adjoin Cs (Set.range v)) x := by
  classical
  set A := Algebra.adjoin Cs (Set.range v)
  let f0 : k₀ →+* A := (algebraMap k₀ K).codRestrict A
    (fun c => A.algebraMap_mem (⟨algebraMap k₀ K c, hk c⟩ : Cs))
  let w'' : J → A := fun j => ⟨v (w j), Algebra.subset_adjoin ⟨w j, rfl⟩⟩
  let φ := MvPolynomial.eval₂Hom f0 w''
  have hcomp : (algebraMap A K).comp φ = (MvPolynomial.aeval (fun j => v (w j))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [φ, f0]; rfl
    · intro j; simp [φ, w'']
  refine ⟨P.map φ, (hP.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact hx

/-- Algebra homomorphisms commute with evaluating `P ∈ k₀[w][X]`. -/
theorem AlgHom.map_eval₂_aeval {k₀ A B : Type*} [CommRing k₀] [CommRing A] [CommRing B]
    [Algebra k₀ A] [Algebra k₀ B] (φ : A →ₐ[k₀] B) {J : Type*}
    (P : Polynomial (MvPolynomial J k₀)) (w : J → A) (x : A) :
    φ (Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom x P) =
      Polynomial.eval₂ (MvPolynomial.aeval (fun j => φ (w j))).toRingHom (φ x) P := by
  rw [show φ (Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom x P) =
    (φ : A →+* B) (Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom x P) from rfl,
    Polynomial.hom_eval₂]
  congr 1
  have : (φ : A →+* B).comp (MvPolynomial.aeval w).toRingHom =
      ((φ.comp (MvPolynomial.aeval w)) : MvPolynomial J k₀ →ₐ[k₀] B).toRingHom := rfl
  rw [this, MvPolynomial.comp_aeval]

/-- Łoś for a polynomial relation `P(x; w) = 0` with `P ∈ k₀[w][X]`. -/
theorem Ultraproduct.eval₂_aeval_mk_eq_zero {ι : Type*} (𝒰 : Ultrafilter ι) {K : ι → Type*}
    [∀ i, Field (K i)] {k₀ : Type*} [CommRing k₀] [∀ i, Algebra k₀ (K i)] {J : Type*}
    (P : Polynomial (MvPolynomial J k₀)) (w : J → ∀ i, K i) (x : ∀ i, K i)
    (h : ∀ᶠ i in (𝒰 : Filter ι),
      Polynomial.eval₂ (MvPolynomial.aeval (fun j => w j i)).toRingHom (x i) P = 0) :
    Polynomial.eval₂ (MvPolynomial.aeval (fun j => Ultraproduct.mk 𝒰 K (w j))).toRingHom
      (Ultraproduct.mk 𝒰 K x) P = 0 := by
  have key := AlgHom.map_eval₂_aeval (Ultraproduct.mkₐ (U := 𝒰) (K := K) k₀) P w x
  rw [show (fun j => Ultraproduct.mk 𝒰 K (w j)) = fun j => Ultraproduct.mkₐ (U := 𝒰) k₀ (w j)
    from rfl, show Ultraproduct.mk 𝒰 K x = Ultraproduct.mkₐ (U := 𝒰) k₀ x from rfl, ← key,
    Ultraproduct.mkₐ_apply, Ultraproduct.mk_eq_zero_iff]
  filter_upwards [h] with i hi
  have := AlgHom.map_eval₂_aeval (Pi.evalAlgHom k₀ K i) P w x
  exact this.trans hi

/-! ### Formal families -/

/-- The maximal ideal of `C⟦X_1..X_n⟧` is spanned by the `X_i` (copied from
`Verified/CarlitzAxSchanuel/Bridge/PowerSeriesNormalization.lean`). -/
theorem mem_span_X_of_constantCoeff_eq_zero {C : Type*} [Field C] {n : ℕ} (f : MvPowerSeries (Fin n) C)
    (hf : constantCoeff f = 0) : f ∈ Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) C)) := by
  classical
  let P : Fin n → (Fin n →₀ ℕ) → Prop := fun i d => d i ≠ 0 ∧ ∀ j < i, d j = 0
  let g : Fin n → MvPowerSeries (Fin n) C := fun i e =>
    if P i (e + Finsupp.single i 1) then coeff (e + Finsupp.single i 1) f else 0
  have hcoef : ∀ i d, coeff d (X i * g i) = if P i d then coeff d f else 0 := by
    intro i d
    rw [show (X i : MvPowerSeries (Fin n) C) = monomial (Finsupp.single i 1) 1 from rfl,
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
  have hsum : f = ∑ i, X i * g i := by
    ext d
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
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- Images of series without constant term are not units in a formal family. -/
theorem mk_not_isUnit_of_constantCoeff_eq_zero {C : Type*} [Field C] {M : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin M) C)) [𝔭.IsPrime] (f : MvPowerSeries (Fin M) C)
    (hf : constantCoeff f = 0) : ¬ IsUnit (Ideal.Quotient.mk 𝔭 f) := by
  rintro ⟨u, hu⟩
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (MvPowerSeries (Fin M) C ⧸ 𝔭)ˣ).1
  have h1 : Ideal.Quotient.mk 𝔭 (f * g - 1) = 0 := by
    rw [map_sub, map_mul, hg, ← hu, map_one, Units.mul_inv, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem] at h1
  have h2 : IsUnit (f * g - 1) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [hf]
  exact (‹𝔭.IsPrime›).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 h2)

/-- A formal family `C⟦X_1..X_M⟧ ⧸ 𝔭` has finite Krull dimension at most `M`. -/
theorem exists_ringKrullDim_SS_eq (C : Type*) [Field C] (M : ℕ)
    (𝔭 : Ideal (MvPowerSeries (Fin M) C)) [𝔭.IsPrime] :
    ∃ h : ℕ, h ≤ M ∧ ringKrullDim (DenisAxSchanuel.SS C M 𝔭) = h := by
  set S := MvPowerSeries (Fin M) C ⧸ 𝔭
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
  have : IsLocalRing S := IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  set I : Ideal S := Ideal.span (Set.range fun i => Ideal.Quotient.mk 𝔭 (X i))
  have hI : IsLocalRing.maximalIdeal S = I := by
    apply le_antisymm
    · intro y hy
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hf : constantCoeff f = 0 := by
        by_contra h
        have : IsUnit f := (MvPowerSeries.isUnit_iff_constantCoeff).2 (isUnit_iff_ne_zero.2 h)
        exact hy (this.map _)
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk 𝔭) (mem_span_X_of_constantCoeff_eq_zero f hf)
      rwa [Ideal.map_span, ← Set.range_comp] at this
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact mk_not_isUnit_of_constantCoeff_eq_zero 𝔭 _ (by simp)
  have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
  have h2 := Ideal.height_le_spanFinrank (IsLocalRing.maximalIdeal S)
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h3 : (IsLocalRing.maximalIdeal S).spanFinrank ≤ M := by
    rw [hI]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  have hne : (IsLocalRing.maximalIdeal S).height ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2
  refine ⟨((IsLocalRing.maximalIdeal S).height).toNat, ?_, ?_⟩
  · have := h2.trans (by exact_mod_cast h3 : ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) ≤ M)
    rw [← ENat.natCast_toNat hne] at this
    exact_mod_cast this
  · show ringKrullDim S = _
    rw [← h1, ← ENat.natCast_toNat hne]
    rfl

/-- In a formal family of dimension `0` (a field), the maximal ideal is zero. -/
theorem mk_eq_zero_of_ringKrullDim_eq_zero {C : Type*} [Field C] {M : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin M) C)) [𝔭.IsPrime]
    (h0 : ringKrullDim (DenisAxSchanuel.SS C M 𝔭) = 0) (f : MvPowerSeries (Fin M) C)
    (hf : constantCoeff f = 0) : Ideal.Quotient.mk 𝔭 f = 0 := by
  set S := MvPowerSeries (Fin M) C ⧸ 𝔭
  have : Ring.KrullDimLE 0 S := Ring.krullDimLE_iff.mpr (by rw [h0]; rfl)
  have : IsDomain S := Ideal.Quotient.isDomain 𝔭
  have hbot : (⊥ : Ideal S).IsMaximal := Ideal.isMaximal_of_isPrime _
  by_contra hne
  obtain ⟨y, i, hi, hy⟩ := hbot.exists_inv hne
  rw [Ideal.mem_bot] at hi
  rw [hi, add_zero] at hy
  exact mk_not_isUnit_of_constantCoeff_eq_zero 𝔭 f hf (IsUnit.of_mul_eq_one_right (a := y) hy)
/-! ### Ultrafilters -/

/-- A finite disjunction holding `U`-almost everywhere has a disjunct holding `U`-almost
everywhere. -/
theorem Ultrafilter.exists_eventually_of_finite {ι α : Type*} [Finite α] (U : Ultrafilter ι)
    {P : α → ι → Prop} (h : ∀ᶠ i in (U : Filter ι), ∃ a, P a i) :
    ∃ a, ∀ᶠ i in (U : Filter ι), P a i := by
  by_contra hne
  push_neg at hne
  have hall : ∀ᶠ i in (U : Filter ι), ∀ a, ¬ P a i :=
    Filter.eventually_all.2 fun a => hne a
  obtain ⟨i, ⟨a, ha⟩, hi⟩ := (h.and hall).exists
  exact hi a ha

/-! ### Frobenius twists -/

/-- The field `K` with the `Kb`-algebra structure twisted by `p^{-e}`. -/
def Twist (p : ℕ) (K : Type*) (_e : ℕ) : Type _ := K

namespace Twist

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] (e : ℕ)

instance instField : Field (Twist p K e) := inferInstanceAs (Field K)

variable {Kb : Type*} [Field Kb] [CharP Kb p] [PerfectRing Kb p] [Algebra Kb K]

instance instAlgebra : Algebra Kb (Twist p K e) :=
  RingHom.toAlgebra ((algebraMap Kb K).comp ((iterateFrobeniusEquiv Kb p e).symm : Kb →+* Kb))

theorem algebraMap_def (c : Kb) :
    algebraMap Kb (Twist p K e) c = algebraMap Kb K ((iterateFrobeniusEquiv Kb p e).symm c) :=
  rfl

variable {p K e}

/-- The same ring hom `D`, viewed on the twisted field. -/
def hs {σ : Type*} (D : HSStructure Kb K σ) : HSStructure Kb (Twist p K e) σ where
  toRingHom := D.toRingHom
  constantCoeff_apply' := D.constantCoeff_apply'
  map_algebraMap' c := D.map_algebraMap' _

theorem hs_apply {σ : Type*} (D : HSStructure Kb K σ) (f : K) :
    (hs (p := p) (e := e) D) f = D f := rfl

theorem mem_constField_hs {σ : Type*} (D : HSStructure Kb K σ) (f : K) :
    f ∈ (hs (p := p) (e := e) D).constField ↔ f ∈ D.constField := Iff.rfl

/-- An exponential pair for the `p^e`-th roots `c'` of the coefficients `c` is an exponential pair
for `c` on the twisted field. -/
theorem isExpPair_hs {σ : Type*} (D : HSStructure Kb K σ) {Q : ℕ} {c c' : ℕ → Kb}
    (hc : ∀ j, c' j ^ (p ^ e) = c j) {g E : K}
    (h : D.IsExpPair Q (fun j => algebraMap Kb K (c' j)) g E) :
    (hs (p := p) (e := e) D).IsExpPair Q (fun j => algebraMap Kb (Twist p K e) (c j)) g E := by
  have hfun : (fun j => algebraMap Kb (Twist p K e) (c j)) = fun j => algebraMap Kb K (c' j) := by
    funext j
    rw [algebraMap_def]
    congr 1
    rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def, hc]
  unfold HSStructure.IsExpPair
  rw [hfun]
  exact h

end Twist

section TwistFrob

variable (p : ℕ) [Fact p.Prime] {ι : Type*} (U : Ultrafilter ι) (K : ι → Type*)
  [∀ i, Field (K i)] [∀ i, CharP (K i) p] (e : ι → ℕ)

/-- `[g_N] ↦ [g_N^{p^{e_N}}]`, from the ultraproduct of the twisted fields to `∏ K_N / U`. -/
def twistFrob : Ultraproduct U (fun i => Twist p (K i) (e i)) →+* Ultraproduct U K :=
  ultraMap U (fun i => (iterateFrobenius (K i) p (e i) : K i →+* K i))

theorem twistFrob_mk (g : ∀ i, K i) :
    twistFrob p U K e (Ultraproduct.mk U (fun i => Twist p (K i) (e i)) g) =
      Ultraproduct.mk U K (fun i => g i ^ (p ^ e i)) :=
  rfl

variable {Kb : Type*} [Field Kb] [CharP Kb p] [PerfectRing Kb p] [∀ i, Algebra Kb (K i)]

theorem twistFrob_algebraMap (c : Kb) :
    twistFrob p U K e (algebraMap Kb (Ultraproduct U (fun i => Twist p (K i) (e i))) c) =
      algebraMap Kb (Ultraproduct U K) c := by
  rw [Ultraproduct.algebraMap_eq, Ultraproduct.algebraMap_eq]
  refine (twistFrob_mk p U K e _).trans ?_
  congr 1
  funext i
  show (algebraMap Kb (K i) ((iterateFrobeniusEquiv Kb p (e i)).symm c)) ^ (p ^ e i) = _
  rw [← map_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

end TwistFrob

end

end WeakZilberPink
