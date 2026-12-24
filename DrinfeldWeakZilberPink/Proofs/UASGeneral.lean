module

public import DrinfeldWeakZilberPink.Proofs.UAS

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `thm:UASgeneral` (task A6)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 3, task A6.
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:UASgeneral`.

Instead of the manuscript's stratification (Stacks 05F7, 05F8) we use
`FibreDim.constr_closure_cutOutDeg`: the Zariski closures `V_c` of the fibres `W_c` of a
constructible set are cut out by polynomials of degree `≤ δ`, uniformly in `C` and `c`. The
polynomials of degree `≤ δ` vanishing on `W_c` form a `C`-space of dimension at most
`M = |Mon|`, `Mon = σ → Fin (δ + 1)` (`σ = Fin n ⊕ Fin n`), so `V_c` is the fibre of the
*universal family* `univIdeal δ` of zero sets of `M` polynomials with exponents `≤ δ`, over the
coefficient vector of a spanning family. `thm:UAS` for this one closed family over `Kb` gives the
list, since `dim V_c = dim W_c` (`varDim_closure`) and a polynomial vanishing on `W_c` vanishes
on `V_c`. No reduction from `K₀` to `k̄` is needed: the coefficients are parameters.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule MvPolynomial
open scoped RatFunc

noncomputable section

namespace UAS

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Exponent vectors with all entries `≤ δ`. -/
abbrev Mon (σ : Type*) (δ : ℕ) := σ → Fin (δ + 1)

/-- The monomial exponent of `μ ∈ Mon σ δ`. -/
def mono {δ : ℕ} (μ : Mon σ δ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)

/-- Parameter index of the universal family: generator `j` and coefficient `μ`. -/
abbrev Par (σ : Type*) [Fintype σ] (δ : ℕ) := Mon σ δ × Mon σ δ

/-- The polynomial `∑_μ κ_μ Y^μ` over `C`. -/
def polyOf {C : Type*} [Field C] {δ : ℕ} (κ : Mon σ δ → C) : MvPolynomial σ C :=
  ∑ μ, monomial (mono μ) (κ μ)

/-- The `j`-th generator `∑_μ Z_{j,μ} Y^μ` of the universal family. -/
def univGen (Kb : Type*) [Field Kb] (δ : ℕ) (j : Mon σ δ) :
    MvPolynomial (σ ⊕ Fin (Fintype.card (Par σ δ))) Kb :=
  ∑ μ : Mon σ δ, X (Sum.inr (Fintype.equivFin (Par σ δ) (j, μ))) *
    rename Sum.inl (monomial (mono μ) (1 : Kb))

/-- The universal family over `Kb` of zero sets of `|Mon σ δ|` polynomials with exponents `≤ δ`,
with parameters indexed by `Fin (card (Par σ δ))`. -/
def univIdeal (Kb : Type*) [Field Kb] (δ : ℕ) :
    Ideal (MvPolynomial (σ ⊕ Fin (Fintype.card (Par σ δ))) Kb) :=
  Ideal.span (Set.range (univGen (σ := σ) Kb δ))

/-- The parameter vector of coefficients `κ j μ`. -/
def parOf {C : Type*} {δ : ℕ} (κ : Mon σ δ → Mon σ δ → C) : Fin (Fintype.card (Par σ δ)) → C :=
  fun i => κ ((Fintype.equivFin (Par σ δ)).symm i).1 ((Fintype.equivFin (Par σ δ)).symm i).2

/-- Evaluating a generator of the universal family at `(y, parOf κ)` evaluates `polyOf (κ j)`. -/
theorem aeval_univ_gen {Kb C A : Type*} [Field Kb] [Field C] [Algebra Kb C] [CommRing A]
    [Algebra C A] [Algebra Kb A] [IsScalarTower Kb C A] {δ : ℕ}
    (κ : Mon σ δ → Mon σ δ → C) (y : σ → A) (j : Mon σ δ) :
    aeval (Sum.elim y (fun i => algebraMap C A (parOf κ i))) (univGen Kb δ j) =
      aeval y (polyOf (κ j)) := by
  simp only [univGen, polyOf, parOf, map_sum, map_mul, aeval_X, Sum.elim_inr, aeval_rename,
    aeval_monomial, Equiv.symm_apply_apply, map_one, one_mul, Function.comp_def, Sum.elim_inl]

/-- Vanishing on an ideal span is vanishing on the generators. -/
theorem forall_mem_span_iff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : Set R) :
    (∀ f ∈ Ideal.span s, φ f = 0) ↔ ∀ f ∈ s, φ f = 0 := by
  refine ⟨fun h f hf => h f (Ideal.subset_span hf), fun h f hf => ?_⟩
  have hle : Ideal.span s ≤ RingHom.ker φ := Ideal.span_le.2 fun g hg => h g hg
  exact hle hf

/-- The fibre of the universal family over `parOf κ` is the zero set of the `polyOf (κ j)`. -/
theorem fibre_univIdeal (Kb : Type*) [Field Kb] {C : Type*} [Field C] [Algebra Kb C] {δ : ℕ}
    (κ : Mon σ δ → Mon σ δ → C) :
    fibre (univIdeal (σ := σ) Kb δ) (parOf κ) =
      zeroLocus C (Ideal.span (Set.range fun j => polyOf (κ j))) := by
  ext y
  simp only [fibre, Set.mem_ofPred_eq, mem_zeroLocus_iff]
  have h1 := forall_mem_span_iff (aeval (Sum.elim y (parOf κ))).toRingHom
    (Set.range (univGen (σ := σ) Kb δ))
  have h2 := forall_mem_span_iff (aeval (R := C) y).toRingHom
    (Set.range fun j => polyOf (κ j))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Set.forall_mem_range] at h1 h2
  rw [univIdeal, h1, h2]
  refine forall_congr' fun j => ?_
  have := aeval_univ_gen (Kb := Kb) (A := C) κ y j
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
  rw [this]

/-- A polynomial of total degree `≤ δ` is some `polyOf κ`. -/
theorem exists_polyOf {C : Type*} [Field C] {δ : ℕ} (f : MvPolynomial σ C)
    (hf : f.totalDegree ≤ δ) : ∃ κ : Mon σ δ → C, f = polyOf κ := by
  classical
  have hinj : Function.Injective (mono (σ := σ) (δ := δ)) := by
    intro μ μ' h
    funext i
    have := congrArg (fun ν : σ →₀ ℕ => ν i) h
    simp only [mono, Finsupp.equivFunOnFinite_symm_apply_apply] at this
    exact Fin.ext this
  refine ⟨fun μ => f.coeff (mono μ), ?_⟩
  ext ν
  simp only [polyOf, coeff_sum, coeff_monomial]
  by_cases hν : ∃ μ0 : Mon σ δ, mono μ0 = ν
  · obtain ⟨μ0, rfl⟩ := hν
    rw [Finset.sum_eq_single μ0 (fun μ _ hμ => if_neg fun h => hμ (hinj h))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun μ _ => if_neg fun h => hν ⟨μ, h⟩]
    by_contra hne
    apply hν
    have hmem : ν ∈ f.support := mem_support_iff.2 hne
    have hdeg := (le_totalDegree hmem).trans hf
    have hle : ∀ i, ν i ≤ δ := by
      intro i
      refine le_trans ?_ hdeg
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (f := fun i => ν i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (hle i)⟩, ?_⟩
    ext i
    simp [mono]

/-- A `C`-space of polynomials of total degree `≤ δ` is spanned by `|Mon σ δ|` of its members. -/
theorem exists_spanning {C : Type*} [Field C] {δ : ℕ} (S : Submodule C (MvPolynomial σ C))
    (hS : ∀ f ∈ S, f.totalDegree ≤ δ) :
    ∃ κ : Mon σ δ → Mon σ δ → C, (∀ j, polyOf (κ j) ∈ S) ∧
      S ≤ Submodule.span C (Set.range fun j => polyOf (κ j)) := by
  classical
  let mon : Mon σ δ → MvPolynomial σ C := fun μ => monomial (mono μ) 1
  have hpolyOf : ∀ κ : Mon σ δ → C, polyOf κ ∈ Submodule.span C (Set.range mon) := by
    intro κ
    refine Submodule.sum_mem _ fun μ _ => ?_
    have : monomial (mono μ) (κ μ) = κ μ • mon μ := by
      simp [mon, smul_monomial]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)
  have hSle : S ≤ Submodule.span C (Set.range mon) := by
    intro f hf
    obtain ⟨κ, rfl⟩ := exists_polyOf f (hS f hf)
    exact hpolyOf κ
  haveI : FiniteDimensional C (Submodule.span C (Set.range mon)) :=
    FiniteDimensional.span_of_finite C (Set.finite_range mon)
  haveI : FiniteDimensional C S := Submodule.finiteDimensional_of_le hSle
  have hr : Module.finrank C S ≤ Fintype.card (Mon σ δ) :=
    (Submodule.finrank_mono hSle).trans (finrank_range_le_card mon)
  let b := Module.finBasis C S
  let eM := Fintype.equivFin (Mon σ δ)
  let p : Mon σ δ → MvPolynomial σ C := fun j =>
    if h : (eM j : ℕ) < Module.finrank C S then (b ⟨eM j, h⟩ : MvPolynomial σ C) else 0
  have hp : ∀ j, p j ∈ S := by
    intro j
    simp only [p]
    split_ifs
    · exact (b _).2
    · exact S.zero_mem
  choose κ hκ using fun j => exists_polyOf (p j) (hS _ (hp j))
  refine ⟨κ, fun j => hκ j ▸ hp j, ?_⟩
  intro f hf
  have hf' : f = ∑ i, b.repr ⟨f, hf⟩ i • (b i : MvPolynomial σ C) := by
    have := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  rw [hf']
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hi : (i : ℕ) < Fintype.card (Mon σ δ) := lt_of_lt_of_le i.2 hr
  refine ⟨eM.symm ⟨i, hi⟩, ?_⟩
  show polyOf (κ _) = _
  rw [← hκ]
  simp only [p, Equiv.apply_symm_apply, dite_eq_left i.2]

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`thm:UASgeneral`**, from the conclusion of `thm:ultraAS` (through `UAS_of`). -/
theorem UASgeneral_of (G : ProdModule Fq Kb) (hU : UltraASConcl.{u} G)
    {K₀ : Type u} [Field K₀] [IsAlgClosed K₀] [Algebra Kb K₀] {m : ℕ}
    (W : Constr K₀ ((Fin G.n ⊕ Fin G.n) ⊕ Fin m)) :
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra K₀ C] [Algebra Kb C]
        [IsScalarTower Kb K₀ C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ MvPolynomial.vanishingIdeal C (fibreSet (W.pts C) c),
          MvPolynomial.aeval (Sum.elim
            (fun i => algebraMap C (SS C G.n 𝔭) (a i) + G.xS C 𝔭 i)
            (fun i => algebraMap C (SS C G.n 𝔭) (b i) + G.eS C 𝔭 i)) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧
          (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibreSet (W.pts C) c) := by
  classical
  obtain ⟨δ, hδ⟩ := FibreDim.constr_closure_cutOutDeg W
  obtain ⟨𝓛, h𝓛fin, -, h𝓛⟩ := UAS_of G hU (univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ)
  refine ⟨𝓛, h𝓛fin, ?_⟩
  intro C _ _ _ _ _ c a b 𝔭 h𝔭 h hh hvan
  set X := fibreSet (W.pts C) c with hX
  let S : Submodule C (MvPolynomial (Fin G.n ⊕ Fin G.n) C) :=
    { carrier := {f | f ∈ vanishingIdeal C X ∧ f.totalDegree ≤ δ}
      add_mem' := fun ha hb =>
        ⟨add_mem ha.1 hb.1, (totalDegree_add _ _).trans (max_le ha.2 hb.2)⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      smul_mem' := fun r f hf => ⟨by rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hf.1,
        (totalDegree_smul_le r f).trans hf.2⟩ }
  obtain ⟨κ, hκS, hSle⟩ := exists_spanning S (fun f hf => hf.2)
  have hIZ : vanishingIdeal C (zeroLocus C (vanishingIdeal C X)) = vanishingIdeal C X :=
    le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X))
      (le_vanishingIdeal_zeroLocus _)
  have hfib : fibre (univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ) (parOf κ) =
      zeroLocus C (vanishingIdeal C X) := by
    rw [fibre_univIdeal]
    have hspan : Ideal.span (Set.range fun j => polyOf (κ j)) =
        Ideal.span {f ∈ vanishingIdeal C X | f.totalDegree ≤ δ} := by
      refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.2 fun f hf => ?_)
      · rintro _ ⟨j, rfl⟩
        exact hκS j
      · have hsub : Submodule.span C (Set.range fun j => polyOf (κ j)) ≤
            (Ideal.span (Set.range fun j => polyOf (κ j))).restrictScalars C :=
          Submodule.span_le.2 fun x hx => Ideal.subset_span hx
        exact hsub (hSle (show f ∈ S from hf))
    rw [hspan]
    have h1 := hδ C c
    unfold FibreDim.CutOutDeg at h1
    rw [hIZ] at h1
    exact h1.symm
  have hvan' : ∀ f ∈ univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ,
      aeval (G.shiftedPt C 𝔭 a b (parOf κ)) f = 0 := by
    have h1 := forall_mem_span_iff (aeval (R := Kb) (G.shiftedPt C 𝔭 a b (parOf κ))).toRingHom
      (Set.range (univGen (σ := Fin G.n ⊕ Fin G.n) Kb δ))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Set.forall_mem_range] at h1
    rw [univIdeal, h1]
    intro j
    rw [ProdModule.shiftedPt, aeval_univ_gen]
    exact hvan _ (hκS j).1
  obtain ⟨R, hR, hRsat, hRdim⟩ := h𝓛 C (parOf κ) a b 𝔭 h𝔭 h hh hvan'
  refine ⟨R, hR, hRsat, ?_⟩
  rw [hfib, varDim_closure] at hRdim
  exact hRdim

end UAS

end

end WeakZilberPink
