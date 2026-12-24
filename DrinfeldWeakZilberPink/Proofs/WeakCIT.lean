module

public import DrinfeldWeakZilberPink.Proofs.Intrinsic
public import DrinfeldWeakZilberPink.Proofs.UASGeneral
public import DrinfeldWeakZilberPink.Proofs.LieSet
public import DrinfeldWeakZilberPink.Proofs.Optimal
public import DrinfeldWeakZilberPink.Proofs.DimCoset

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `thm:weakCIT` (weak CIT, task B1)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 4, task B1.
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:weakCIT`
(parts (a) and (b)) and its proof (tree of special subgroups fixed in advance, descent step).
Frozen statement: `WeakZilberPink.weakCIT` (`Statement.lean`). This file proves `weakCIT_of`, whose
conclusion is the conclusion of the frozen statement, from

* the conclusion of `thm:UAS` (`UASConcl`, frozen `UAS`; proved conditionally as `UAS.UAS_of`),
* the frozen Section 3 statements `specialSet_subset_iff` (`SubsetIffConcl`), `special_closure`
  (`ClosureConcl`), `special_isConnAlgSubgroup` (`ConnConcl`) and `specialIdeal_baseChange`
  (`BaseChangeConcl`), taken as explicit hypotheses while they are open,
* the formal point `Optimal.exists_formal_point` (sorried leaf of `Proofs/Optimal.lean`, being
  proved in `Proofs/FormalPoint.lean`) and `Optimal.varDim_prodSet_le`,
* the geometric helper `dim_le_component_inter_coset` (G2, proved in `Proofs/DimCoset.lean`: dimension theorem inside a
  coset of a connected algebraic subgroup of `𝔾_a^n`), used only for the equality in part (b).

## Deviations from the manuscript proof

* We use the closed family `thm:UAS` instead of `thm:UASgeneral`. The frozen `UASgeneral` takes
  `K₀ : Type u` with `[Algebra Kb K₀]` and requires `[Algebra K₀ C]` for every `C`, which cannot be
  instantiated uniformly in `C : Type u` when `Kb : Type v` with `u ≠ v`; and `UASgeneral_of` is
  itself deduced from `UAS_of`.
* `prop:parametric` needs no Grassmannian: `S_{L'} = ν^{-1}(L')` is cut out by the forms
  `∑_i c_i β_i Y_i^{m_i}` of degree `≤ ∑ m_i` (`Intrinsic.lieForm`), and the irreducible components
  of `U_p ∩ (x₀ + H)` are cut out in degree `≤ δ(H)` (`FibreDim.component_cutOutDeg_fin`). So every
  product `S_{L'} × V'` met in the descent is a fibre of the single universal family
  `UAS.univIdeal (Fin n ⊕ Fin n) δ` of zero sets of polynomials of degree `≤ δ`.
* The formal family is taken at the point `w ∈ X` given by `Optimal.exists_formal_point`; all
  cosets through points of `X` coincide (`transl_eq_of_mem`).
* The tree: `nodes k` is the set of nodes of depth `≤ k`; `𝒥` is the set of nodes of depth `≤ n`
  and dimension `< n`.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule MvPolynomial
open scoped RatFunc

noncomputable section

namespace WeakCIT

/-! ## 1. General varieties -/

section Var

variable {C : Type*} [Field C]

theorem mem_transl_iff {σ : Type*} (γ : σ → C) (X : Set (σ → C)) (y : σ → C) :
    y ∈ transl γ X ↔ y - γ ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨y - γ, h, by simp⟩

/-- An irreducible set has natural dimension at most the number of coordinates. -/
theorem IsIrred.nonempty' {σ : Type*} {X : Set (σ → C)} (hX : IsIrred X) : X.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hX.2.ne_top (vanishingIdeal_empty)

theorem varDim_eq_nat_of_irred {σ : Type*} [Finite σ] {X : Set (σ → C)} (hX : IsIrred X) :
    ∃ k : ℕ, varDim X = (k : WithBot ℕ∞) ∧ k ≤ Nat.card σ := by
  have hle := UAS.varDim_le_card X
  have hne : varDim X ≠ ⊥ := by
    have : Nontrivial (MvPolynomial σ C ⧸ vanishingIdeal C X) :=
      Ideal.Quotient.nontrivial_iff.2 hX.2.ne_top
    have h0 : (0 : WithBot ℕ∞) ≤ varDim X := ringKrullDim_nonneg_of_nontrivial
    intro h
    rw [h] at h0
    exact absurd h0 (by simp)
  induction h : varDim X using WithBot.recBotCoe with
  | bot => exact absurd h hne
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      rw [h] at hle
      exfalso
      have h2 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (((Nat.card σ : ℕ) : ℕ∞) : WithBot ℕ∞) := hle
      exact (not_lt.2 (WithBot.coe_le_coe.1 h2)) (ENat.natCast_lt_top _)
    | coe k =>
      refine ⟨k, rfl, ?_⟩
      rw [h] at hle
      exact_mod_cast hle

/-- Evaluating the translate `f(· - γ)` at `γ + z`. -/
theorem aeval_bind₁_shift {σ A : Type*} [CommRing A] [Algebra C A] (γ : σ → C) (z : σ → A)
    (f : MvPolynomial σ C) :
    aeval (fun i => algebraMap C A (γ i) + z i)
      (bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (γ i)) f) = aeval z f := by
  rw [aeval_bind₁]
  have : (fun i => aeval (fun i => algebraMap C A (γ i) + z i)
      (MvPolynomial.X i - MvPolynomial.C (γ i))) = z := by
    funext i
    simp
  rw [this]

theorem aeval_shift_point {σ : Type*} (γ y : σ → C) (f : MvPolynomial σ C) :
    aeval y (bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (γ i)) f) = aeval (y - γ) f := by
  have := aeval_bind₁_shift (A := C) γ (y - γ) f
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Pi.sub_apply, add_sub_cancel] at this
  exact this

theorem isZarClosed_transl {σ : Type*} (γ : σ → C) {X : Set (σ → C)} (hX : IsZarClosed X) :
    IsZarClosed (transl γ X) := by
  obtain ⟨I, rfl⟩ := hX
  refine ⟨Ideal.span ((bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (γ i))) ''
    (I : Set (MvPolynomial σ C))), ?_⟩
  ext y
  rw [mem_transl_iff, mem_zeroLocus_iff, zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_image, SetLike.mem_coe, aeval_shift_point]

theorem isZarClosed_inter {σ : Type*} {X Y : Set (σ → C)} (hX : IsZarClosed X)
    (hY : IsZarClosed Y) : IsZarClosed (X ∩ Y) := by
  obtain ⟨I, rfl⟩ := hX
  obtain ⟨J, rfl⟩ := hY
  refine ⟨I ⊔ J, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add, h1 a ha, h2 b hb, add_zero]
  · intro h
    exact ⟨fun f hf => h f (Ideal.mem_sup_left hf), fun f hf => h f (Ideal.mem_sup_right hf)⟩

theorem transl_univ {σ : Type*} (γ : σ → C) : transl γ Set.univ = Set.univ := by
  ext y
  simp [mem_transl_iff]

/-- Cosets of an algebraic subgroup through a common point coincide. -/
theorem transl_eq_of_mem {σ : Type*} {H : Set (σ → C)} (hH : IsAlgSubgroup H) {x₀ x₁ : σ → C}
    (h : x₀ ∈ transl x₁ H) : transl x₀ H = transl x₁ H := by
  rw [mem_transl_iff] at h
  ext y
  rw [mem_transl_iff, mem_transl_iff]
  constructor
  · intro hy
    have := hH.add_mem _ hy _ h
    simpa using this
  · intro hy
    have := hH.add_mem _ hy _ (hH.neg_mem _ h)
    simpa [sub_add_eq_sub_sub, sub_sub] using this

/-- **(G4)** An irreducible subset of a closed set lies in an irreducible component. -/
theorem exists_component_superset [IsAlgClosed C] {σ : Type*} [Finite σ] {X Y : Set (σ → C)}
    (hX : IsIrred X) (hY : IsZarClosed Y) (hXY : X ⊆ Y) :
    ∃ V : Set (σ → C), IsComponentOf V Y ∧ X ⊆ V := by
  classical
  obtain ⟨I, rfl⟩ := hY
  have hle : I ≤ vanishingIdeal C X :=
    (le_vanishingIdeal_zeroLocus I).trans (vanishingIdeal_anti_mono hXY)
  have := hX.2
  obtain ⟨q, hq, hqX⟩ := Ideal.exists_minimalPrimes_le hle
  have hqp : q.IsPrime := hq.1.1
  have hIq : vanishingIdeal C (zeroLocus C q) = q := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hqp.radical]
  refine ⟨zeroLocus C q, ⟨⟨⟨q, rfl⟩, by rw [hIq]; exact hqp⟩, zeroLocus_anti_mono hq.1.2, ?_⟩, ?_⟩
  · intro X' hX' hsub hX'Y
    have h1 : vanishingIdeal C X' ≤ q := hIq ▸ vanishingIdeal_anti_mono hsub
    have h2 : I ≤ vanishingIdeal C X' :=
      (le_vanishingIdeal_zeroLocus I).trans (vanishingIdeal_anti_mono hX'Y)
    have h3 : q ≤ vanishingIdeal C X' := hq.2 ⟨hX'.2, h2⟩ h1
    rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hX'.1, le_antisymm h1 h3]
  · exact (zeroLocus_vanishingIdeal_le X).trans (zeroLocus_anti_mono hqX)

/-- **(G2)** Dimension theorem inside a coset of a connected algebraic subgroup of `𝔾_a^σ`
(the coset is smooth and irreducible): if `J' ⊆ H` are connected algebraic subgroups, `V'` is
irreducible inside `x₀ + H` and `X` is a component of `V' ∩ (x₀ + J')`, then
`dim X ≥ dim V' + dim J' - dim H`. -/
theorem dim_le_component_inter_coset [IsAlgClosed C] {σ : Type*} [Fintype σ]
    {H J' V' X : Set (σ → C)} (x₀ : σ → C) (hH : IsConnAlgSubgroup H)
    (hJ' : IsConnAlgSubgroup J') (hJH : J' ⊆ H) (hV' : IsIrred V') (hV'H : V' ⊆ transl x₀ H)
    (hX : IsComponentOf X (V' ∩ transl x₀ J')) :
    varDim V' + varDim J' ≤ varDim X + varDim H :=
  DimCoset.dim_le_component_inter_coset_proof x₀ hH hJ' hJH hV' hV'H hX

theorem cutOutDeg_mono {σ : Type*} {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (σ → C)}
    (hX : FibreDim.CutOutDeg δ X) : FibreDim.CutOutDeg δ' X := by
  unfold FibreDim.CutOutDeg at hX ⊢
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [mem_zeroLocus_iff]
    intro f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
    rintro g ⟨hg, -⟩
    exact hg y hy
  · have hsub : {f | f ∈ vanishingIdeal C X ∧ f.totalDegree ≤ δ} ⊆
        {f | f ∈ vanishingIdeal C X ∧ f.totalDegree ≤ δ'} := fun f hf => ⟨hf.1, hf.2.trans h⟩
    exact le_trans (zeroLocus_anti_mono (Ideal.span_mono hsub)) (le_of_eq hX.symm)

end Var

/-! ## 2. The setting and the frozen inputs -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- Conclusion of the frozen `thm:UAS` (`WeakZilberPink.UAS`) for fields `C : Type u`. -/
def UASConcl : Prop :=
  ∀ {m : ℕ} (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb)),
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧ (RelSys.lieAll : G.RelSys) ∈ 𝓛 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ I, MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧
          (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibre I c)

/-- Conclusion of the frozen `specialSet_subset_iff` (`lem:structure`(d)). -/
def SubsetIffConcl : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (R R' : G.RelSys),
    R.specialSet C ⊆ R'.specialSet C ↔ R.subspace Kb ≤ R'.subspace Kb

/-- Conclusion of the frozen `special_closure` (`cor:closure`). -/
def ClosureConcl : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (X : Set (Fin G.n → C)), IsIrred X →
    ∃ R : G.RelSys, R.IsClosureOf C X ∧ ∀ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)

/-- Conclusion of the frozen `special_isConnAlgSubgroup` (`lem:structure`(b)). -/
def ConnConcl : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys),
    IsConnAlgSubgroup (R.specialSet C) ∧ varDim (R.specialSet C) = (R.dim : WithBot ℕ∞)

/-- Conclusion of the frozen `specialIdeal_baseChange`. -/
def BaseChangeConcl : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys),
    R.specialIdeal C = Ideal.map (MvPolynomial.map (algebraMap Kb C)) (R.specialIdeal Kb)

/-! ## 3. The formal family of `X` at a point -/

/- **(G1)** The formal family of an irreducible `X ⊆ G_C` at some point `w ∈ X` is the
leaf `Optimal.exists_formal_point` (`Proofs/Optimal.lean`, being proved in
`Proofs/FormalPoint.lean`); it is not reproved here. -/

/-! ## 4. Special sets: the root, translates, degrees -/

section Special

variable {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem subspace_lieAll (A : Type*) [CommRing A] [Algebra Kb A] :
    (RelSys.lieAll : G.RelSys).subspace A = ⊤ := by
  rw [eq_top_iff]
  intro v _
  simp only [RelSys.subspace, RelSys.lieAll, Submodule.mem_iInf, Submodule.mem_bot,
    LinearMap.mem_ker]
  intro lam c hc
  subst hc
  exact G.form_zero lam v

theorem lieAll_dim : (RelSys.lieAll : G.RelSys).dim = G.n := by
  rw [RelSys.dim, subspace_lieAll, finrank_top, Module.finrank_fin_fun]

theorem specialSet_lieAll : (RelSys.lieAll : G.RelSys).specialSet C = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro y
  rw [RelSys.specialSet, mem_zeroLocus_iff]
  intro f hf
  have hsat : (RelSys.lieAll : G.RelSys).Sat (G.xS C (⊥ : Ideal (MvPowerSeries (Fin G.n) C))) := by
    rw [RelSys.Sat, subspace_lieAll]
    trivial
  have h1 := (Submodule.mem_iInf _).1 hf ⟨⊥, Ideal.isPrime_bot, hsat⟩
  rw [RingHom.mem_ker, coe_eval₂Hom, Intrinsic.eval_eS_eq, Ideal.Quotient.eq_zero_iff_mem] at h1
  have hf0 : f ∈ (⊥ : Ideal (MvPolynomial (Fin G.n) C)) := by
    refine Intrinsic.mem_of_aeval_mem_span (G.expSeries C) (Intrinsic.two_le_order_expSeries_sub G)
      ⊥ bot_le f ?_
    rw [Ideal.mem_bot] at h1
    rw [h1]
    exact zero_mem _
  rw [Ideal.mem_bot] at hf0
  rw [hf0, map_zero]

theorem dim_interL_le_left (R R' : G.RelSys) : (R.interL R').dim ≤ R.dim := by
  rw [RelSys.dim, RelSys.dim, (subspace_interL_sumL_proof G R R').1]
  exact Submodule.finrank_mono inf_le_left

/-- `dim (L ∩ L') ≤ dim L'`. -/
theorem dim_interL_le_right (R R' : G.RelSys) : (R.interL R').dim ≤ R'.dim := by
  rw [RelSys.dim, RelSys.dim, (subspace_interL_sumL_proof G R R').1]
  exact Submodule.finrank_mono inf_le_right

theorem dim_interL_lieAll (R : G.RelSys) : (R.interL RelSys.lieAll).dim = R.dim := by
  rw [RelSys.dim, RelSys.dim, (subspace_interL_sumL_proof G R RelSys.lieAll).1, subspace_lieAll,
    inf_top_eq]

/-- The degree bound of the forms cutting out `S_L`. -/
def lieDeg : ℕ := ∑ i, G.m i

theorem totalDegree_lieForm_le (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    (Intrinsic.lieForm G (C := C) lam c).totalDegree ≤ lieDeg G := by
  unfold Intrinsic.lieForm
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, totalDegree_X_pow]
  exact Finset.single_le_sum (f := fun j => G.m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem totalDegree_map_le' {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs => ?_
  exact Finset.le_sup (f := fun s => s.sum fun _ e => e)
    (MvPolynomial.support_map_subset (f := φ) (p := p) hs)

theorem totalDegree_shift_le (x₀ : Fin G.n → C) (g : MvPolynomial (Fin G.n) C) :
    (bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (x₀ i)) g).totalDegree ≤ g.totalDegree := by
  rw [← aeval_eq_bind₁]
  refine DenisAxSchanuel.Var.totalDegree_aeval_le_one _ (fun i => ?_) g
  refine (totalDegree_sub _ _).trans ?_
  rw [totalDegree_X, totalDegree_C]
  simp

/-- Generators of the ideal of `H_L` over `k̄`. -/
def specGens (R : G.RelSys) : Finset (MvPolynomial (Fin G.n) Kb) :=
  (Ideal.fg_of_isNoetherianRing (R.specialIdeal Kb)).choose

/-- Degree bound for the ideal of `H_L`, valid over every `C` (by `specialIdeal_baseChange`). -/
def specDeg (R : G.RelSys) : ℕ := (specGens G R).sup MvPolynomial.totalDegree

/-- The translate `x₀ + H_L` as the zero set of polynomials of degree `≤ specDeg L`. -/
theorem transl_specialSet_eq (hbc : BaseChangeConcl.{u} G) (R : G.RelSys) (x₀ : Fin G.n → C) :
    ∃ S : Set (MvPolynomial (Fin G.n) C), (∀ f ∈ S, f.totalDegree ≤ specDeg G R) ∧
      transl x₀ (R.specialSet C) = zeroLocus C (Ideal.span S) := by
  classical
  have hgen : Ideal.span (specGens G R : Set (MvPolynomial (Fin G.n) Kb)) = R.specialIdeal Kb :=
    (Ideal.fg_of_isNoetherianRing (R.specialIdeal Kb)).choose_spec
  refine ⟨(fun g => bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (x₀ i))
    (MvPolynomial.map (algebraMap Kb C) g)) '' (specGens G R : Set _), ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact (totalDegree_shift_le G x₀ _).trans ((totalDegree_map_le' _ _).trans
      (Finset.le_sup (f := MvPolynomial.totalDegree) hg))
  · ext y
    rw [mem_transl_iff, RelSys.specialSet, hbc C R, ← hgen, Ideal.map_span, zeroLocus_span,
      zeroLocus_span]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_image, aeval_shift_point]

end Special

/-! ## 5. Degree bound for the components of `U_p ∩ (x₀ + H)` -/

section Family

variable {G} {m : ℕ}

/-- Generators of the ideal of the family `U`. -/
def uGens (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) :
    Finset (MvPolynomial (Fin G.n ⊕ Fin m) Kb) :=
  (Ideal.fg_of_isNoetherianRing IU).choose

/-- Degree bound of the generators of `U`. -/
def uDeg (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) : ℕ :=
  (uGens IU).sup MvPolynomial.totalDegree

/-- The degree attached to a node `L_H` of the tree: the components of `U_p ∩ (x₀ + H)` and
the spaces `S_{L'}` are cut out in this degree. -/
def nodeDeg (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) (T : G.RelSys) : ℕ :=
  max (max (max (uDeg IU) (specDeg G T)) 1 ^ G.n) (lieDeg G)

theorem lieDeg_le_nodeDeg (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) (T : G.RelSys) :
    lieDeg G ≤ nodeDeg IU T :=
  le_max_right _ _

theorem component_cutOutDeg (hbc : BaseChangeConcl.{u} G)
    (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) (T : G.RelSys) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C) (x₀ : Fin G.n → C) (V' : Set (Fin G.n → C))
    (hV' : IsComponentOf V' (fibre IU p ∩ transl x₀ (T.specialSet C))) :
    FibreDim.CutOutDeg (nodeDeg IU T) V' := by
  classical
  obtain ⟨S1, hS1deg, hS1⟩ := transl_specialSet_eq G hbc T x₀
  have hgenU : Ideal.span (uGens IU : Set (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) = IU :=
    (Ideal.fg_of_isNoetherianRing IU).choose_spec
  let S2 : Set (MvPolynomial (Fin G.n) C) :=
    (fun f => FibreDim.spec p f) '' (uGens IU : Set (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
  have hU : fibre IU p = zeroLocus C (Ideal.span S2) := by
    ext y
    rw [zeroLocus_span]
    simp only [fibre, S2, Set.forall_mem_image, FibreDim.aeval_spec, Set.mem_ofPred_eq]
    have := UAS.forall_mem_span_iff (aeval (R := Kb) (Sum.elim y p)).toRingHom
      (uGens IU : Set (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    rw [hgenU] at this
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this
  have hinter : fibre IU p ∩ transl x₀ (T.specialSet C) = zeroLocus C (Ideal.span (S2 ∪ S1)) := by
    rw [hU, hS1, zeroLocus_span, zeroLocus_span, zeroLocus_span]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, or_imp, forall_and]
  rw [hinter] at hV'
  have hdeg : ∀ f ∈ S2 ∪ S1, f.totalDegree ≤ max (uDeg IU) (specDeg G T) := by
    rintro f (⟨g, hg, rfl⟩ | hf)
    · exact (FibreDim.totalDegree_spec_le p g).trans ((Finset.le_sup (f := MvPolynomial.totalDegree)
        hg).trans (le_max_left _ _))
    · exact (hS1deg f hf).trans (le_max_right _ _)
  exact cutOutDeg_mono (le_max_left _ _) (FibreDim.component_cutOutDeg_fin _ hdeg V' hV')

end Family

/-! ## 6. The descent step -/

section Descent

variable {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- `X ⊆ (γ + J) ∩ (x₀ + H)` with `x₀ ∈ X` gives `X ⊆ x₀ + J'`, `J' = H_{L_J ∩ L_H}`. -/
theorem subset_transl_interL (hsub : SubsetIffConcl.{u} G) (hclos : ClosureConcl.{u} G)
    (hconn : ConnConcl.{u} G) (J T : G.RelSys) (γ x₀ : Fin G.n → C) (X : Set (Fin G.n → C))
    (hX : IsIrred X) (hx₀ : x₀ ∈ X) (hXJ : X ⊆ transl γ (J.specialSet C))
    (hXT : X ⊆ transl x₀ (T.specialSet C)) :
    X ⊆ transl x₀ ((J.interL T).specialSet C) := by
  have hJ := (hconn C J).1.1
  have hXJ0 : X ⊆ transl x₀ (J.specialSet C) := by
    intro y hy
    have h1 := (mem_transl_iff _ _ _).1 (hXJ hy)
    have h2 := (mem_transl_iff _ _ _).1 (hXJ hx₀)
    rw [mem_transl_iff]
    have := hJ.add_mem _ h1 _ (hJ.neg_mem _ h2)
    simpa [sub_add_eq_sub_sub, sub_sub] using this
  obtain ⟨R0, hR0, hR0all⟩ := hclos C X hX
  have h1 : R0.specialSet C ⊆ J.specialSet C := hR0.2 J ⟨x₀, hx₀, hXJ0⟩
  have h2 : R0.specialSet C ⊆ T.specialSet C := hR0.2 T ⟨x₀, hx₀, hXT⟩
  have h3 : R0.specialSet C ⊆ (J.interL T).specialSet C := by
    rw [hsub, (subspace_interL_sumL_proof G J T).1]
    exact le_inf ((hsub C R0 J).1 h1) ((hsub C R0 T).1 h2)
  exact (hR0all x₀ hx₀).trans (Set.image_mono h3)

/-- **The descent step** of the proof of `thm:weakCIT`. `𝓛` is the finite set given by `thm:UAS`
for the universal family of degree `δ`. If `X ⊆ x₀ + H` and some component `V'` of
`U ∩ (x₀ + H)` through `X` has `t' > 0`, then `X ⊆ x₀ + H_{L_H ∩ L}` for some `L ∈ 𝓛` with
`dim (L_H ∩ L) < dim L_H`. -/
theorem descent_step (hsub : SubsetIffConcl.{u} G) (hclos : ClosureConcl.{u} G)
    (hconn : ConnConcl.{u} G) {δ : ℕ} (hδ : lieDeg G ≤ δ) (𝓛 : Set G.RelSys)
    (h𝓛 : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
      (c : Fin (Fintype.card (UAS.Par (Fin G.n ⊕ Fin G.n) δ)) → C)
      (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
      (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
      (∀ f ∈ UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ,
        MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0) →
      ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧
        (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤
          varDim (fibre (UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ) c))
    (U : Set (Fin G.n → C)) (J T : G.RelSys) (γ x₀ : Fin G.n → C) (X V' : Set (Fin G.n → C))
    (hX : IsComponentOf X (U ∩ transl γ (J.specialSet C))) (hx₀ : x₀ ∈ X)
    (hXT : X ⊆ transl x₀ (T.specialSet C))
    (hV' : IsComponentOf V' (U ∩ transl x₀ (T.specialSet C))) (hXV' : X ⊆ V')
    (hV'deg : FibreDim.CutOutDeg δ V')
    (ht : varDim V' + ((J.interL T).dim : WithBot ℕ∞) < varDim X + (T.dim : WithBot ℕ∞)) :
    ∃ R ∈ 𝓛, (T.interL R).dim < T.dim ∧ X ⊆ transl x₀ ((T.interL R).specialSet C) := by
  classical
  set J' := J.interL T with hJ'def
  have hXJ : X ⊆ transl γ (J.specialSet C) := hX.2.1.trans Set.inter_subset_right
  have hXJ' : X ⊆ transl x₀ (J'.specialSet C) :=
    subset_transl_interL G hsub hclos hconn J T γ x₀ X hX.1 hx₀ hXJ hXT
  obtain ⟨w, hw, 𝔭, h𝔭, hdim𝔭, hgerm⟩ := Optimal.exists_formal_point (G := G) C X hX.1
  have hTsg := (hconn C T).1.1
  have hwT : transl w (T.specialSet C) = transl x₀ (T.specialSet C) :=
    transl_eq_of_mem hTsg (hXT hw)
  have hJ'sg := (hconn C J').1.1
  have hwJ' : transl w (J'.specialSet C) = transl x₀ (J'.specialSet C) :=
    transl_eq_of_mem hJ'sg (hXJ' hw)
  rw [← hwJ'] at hXJ'
  clear hwJ'
  have := h𝔭
  have hsh : ∀ f : MvPolynomial (Fin G.n) C,
      aeval (fun i => algebraMap C (SS C G.n 𝔭) (w i) + G.eS C 𝔭 i)
        (bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (w i)) f) = aeval (G.eS C 𝔭) f :=
    fun f => aeval_bind₁_shift w _ f
  -- the formal family satisfies `L_{J'}`
  have hJsat : J'.Sat (G.xS C 𝔭) := by
    refine formal_criterion_mp G J' 𝔭 (fun i => MvPowerSeries.X i)
      (fun i => MvPowerSeries.constantCoeff_X i) ?_
    intro f hf
    have hfe : (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (MvPowerSeries.X i))) =
        G.eS C 𝔭 := by
      funext i
      rw [FormalCriterion.expSubst_X]
      rfl
    rw [hfe, ← aeval_def, ← hsh]
    refine (hgerm _).2 ?_
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [aeval_shift_point]
    exact (mem_zeroLocus_iff.1 ((mem_transl_iff _ _ _).1 (hXJ' hy))) f hf
  -- the fibre `S_{L_{J'}} × V'` of the universal family
  let gens : Set (MvPolynomial (Fin G.n ⊕ Fin G.n) C) :=
    (rename Sum.inl '' {f | ∃ lam, ∃ c ∈ J'.R lam, f = Intrinsic.lieForm G lam c}) ∪
      (rename Sum.inr '' {f | f ∈ vanishingIdeal C V' ∧ f.totalDegree ≤ δ})
  let S : Submodule C (MvPolynomial (Fin G.n ⊕ Fin G.n) C) := Submodule.span C gens
  have hSdeg : ∀ f ∈ S, f.totalDegree ≤ δ := by
    have : S ≤ restrictTotalDegree (Fin G.n ⊕ Fin G.n) C δ := by
      refine Submodule.span_le.2 ?_
      rintro _ (⟨f, ⟨lam, c, hc, rfl⟩, rfl⟩ | ⟨f, ⟨hf, hfd⟩, rfl⟩)
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        exact (totalDegree_rename_le _ _).trans ((totalDegree_lieForm_le G lam c).trans hδ)
      · rw [SetLike.mem_coe, mem_restrictTotalDegree]
        exact (totalDegree_rename_le _ _).trans hfd
    exact fun f hf => (mem_restrictTotalDegree _ _ _).1 (this hf)
  obtain ⟨κ, hκS, hSle⟩ := UAS.exists_spanning S hSdeg
  let ev : Fin G.n ⊕ Fin G.n → SS C G.n 𝔭 :=
    Sum.elim (fun i => algebraMap C (SS C G.n 𝔭) ((0 : Fin G.n → C) i) + G.xS C 𝔭 i)
      (fun i => algebraMap C (SS C G.n 𝔭) (w i) + G.eS C 𝔭 i)
  have hwS : ∀ f ∈ S, aeval ev f = 0 := by
    have : S ≤ LinearMap.ker (aeval (R := C) ev).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ (⟨f, ⟨lam, c, hc, rfl⟩, rfl⟩ | ⟨f, ⟨hf, -⟩, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, aeval_rename]
        have hw : ev ∘ Sum.inl = G.xS C 𝔭 := by
          funext i
          simp [ev]
        rw [hw]
        exact Intrinsic.aeval_lieIdeal G J' (G.xS C 𝔭) hJsat _
          (Ideal.subset_span ⟨lam, c, hc, rfl⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, aeval_rename]
        exact (hgerm f).2 (vanishingIdeal_anti_mono hXV' hf)
    exact fun f hf => this hf
  have hvan : ∀ f ∈ UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ,
      aeval (G.shiftedPt C 𝔭 0 w (UAS.parOf κ)) f = 0 := by
    have h1 := UAS.forall_mem_span_iff
      (aeval (R := Kb) (G.shiftedPt C 𝔭 0 w (UAS.parOf κ))).toRingHom
      (Set.range (UAS.univGen (σ := Fin G.n ⊕ Fin G.n) Kb δ))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Set.forall_mem_range] at h1
    rw [UAS.univIdeal, h1]
    intro j
    rw [ProdModule.shiftedPt, UAS.aeval_univ_gen]
    exact hwS _ (hκS j)
  have hfibsub : fibre (UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ) (UAS.parOf κ) ⊆
      {y : Fin G.n ⊕ Fin G.n → C | y ∘ Sum.inl ∈ J'.lieSet C ∧ y ∘ Sum.inr ∈ V'} := by
    intro y hy
    rw [UAS.fibre_univIdeal, zeroLocus_span] at hy
    have hyS : ∀ f ∈ S, aeval y f = 0 := by
      intro f hf
      have : Submodule.span C (Set.range fun j => UAS.polyOf (κ j)) ≤
          LinearMap.ker (aeval (R := C) y).toLinearMap :=
        Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy _ ⟨j, rfl⟩)
      exact this (hSle hf)
    refine ⟨?_, ?_⟩
    · apply Intrinsic.zeroLocus_lieIdeal_subset G J'
      rw [Intrinsic.lieIdeal, zeroLocus_span]
      rintro f ⟨lam, c, hc, rfl⟩
      have := hyS _ (Submodule.subset_span (Or.inl ⟨_, ⟨lam, c, hc, rfl⟩, rfl⟩))
      rwa [aeval_rename] at this
    · have hV'eq : V' = _ := hV'deg
      rw [hV'eq, zeroLocus_span]
      rintro f ⟨hf, hfd⟩
      have := hyS _ (Submodule.subset_span (Or.inr ⟨f, ⟨hf, hfd⟩, rfl⟩))
      rwa [aeval_rename] at this
  -- `thm:UAS`
  obtain ⟨k, hk, -⟩ := varDim_eq_nat_of_irred hX.1
  obtain ⟨kV, hkV, -⟩ := varDim_eq_nat_of_irred hV'.1
  obtain ⟨R, hR, hRsat, hRdim⟩ := h𝓛 C (UAS.parOf κ) 0 w 𝔭 h𝔭 k (hk ▸ hdim𝔭) hvan
  have hlie := lieSet_isConnAlgSubgroup_proof G (C := C) J'
  have hprod := (varDim_mono hfibsub).trans (Optimal.varDim_prodSet_le (G := G)
    (fun C _ _ _ R => lieSet_isConnAlgSubgroup_proof G R) C J' V' hV'.1)
  rw [hkV] at hprod
  have h1 := hRdim.trans hprod
  rw [hk, hkV] at ht
  have h1' : k + R.dim ≤ J'.dim + kV := by exact_mod_cast h1
  have ht' : kV + J'.dim < k + T.dim := by exact_mod_cast ht
  have hRT : R.dim < T.dim := by omega
  -- `X ⊆ x₀ + H_L`
  have hXR : X ⊆ transl w (R.specialSet C) := by
    intro y hy
    rw [mem_transl_iff, RelSys.specialSet, mem_zeroLocus_iff]
    intro f hf
    have h0 := formal_criterion_base G R 𝔭 hRsat f hf
    rw [← aeval_def, ← hsh] at h0
    have := (hgerm _).1 h0
    rw [← aeval_shift_point]
    exact this y hy
  have hfin := subset_transl_interL G hsub hclos hconn T R w w X hX.1 hw (hwT.symm ▸ hXT) hXR
  rw [← transl_eq_of_mem (hconn C (T.interL R)).1.1 (hfin hx₀)] at hfin
  exact ⟨R, hR, lt_of_le_of_lt (dim_interL_le_right G T R) hRT, hfin⟩

/-- The conclusion at the node where the descent stops (`t' ≤ 0` for every `V'`), for every
base point `x₀ ∈ X`. -/
theorem node_conclusion (hsub : SubsetIffConcl.{u} G) (hclos : ClosureConcl.{u} G)
    (hconn : ConnConcl.{u} G) (U : Set (Fin G.n → C)) (hU : IsIrred U) (J T : G.RelSys)
    (γ x₁ : Fin G.n → C) (X : Set (Fin G.n → C))
    (hX : IsComponentOf X (U ∩ transl γ (J.specialSet C))) (hx₁ : x₁ ∈ X)
    (hXT : X ⊆ transl x₁ (T.specialSet C))
    (hstop : ∀ V' : Set (Fin G.n → C), IsComponentOf V' (U ∩ transl x₁ (T.specialSet C)) →
      X ⊆ V' → varDim X + (T.dim : WithBot ℕ∞) ≤ varDim V' + ((J.interL T).dim : WithBot ℕ∞)) :
    ∀ x₀ ∈ X,
      (X ⊆ transl x₀ (T.specialSet C) ∧
        varDim X + (T.dim : WithBot ℕ∞) ≤ varDim U + (J.dim : WithBot ℕ∞)) ∧
      ∀ V' : Set (Fin G.n → C), IsComponentOf V' (U ∩ transl x₀ (T.specialSet C)) →
        X ⊆ V' →
        IsComponentOf X (V' ∩ transl x₀ ((J.interL T).specialSet C)) ∧
          varDim X + (T.dim : WithBot ℕ∞) = varDim V' + ((J.interL T).dim : WithBot ℕ∞) := by
  intro x₀ hx₀
  have hT := hconn C T
  have hJ' := hconn C (J.interL T)
  have hJ := (hconn C J).1.1
  have heq : transl x₀ (T.specialSet C) = transl x₁ (T.specialSet C) :=
    transl_eq_of_mem hT.1.1 (hXT hx₀)
  rw [heq]
  have hXJ : X ⊆ transl γ (J.specialSet C) := hX.2.1.trans Set.inter_subset_right
  have hXJ' : X ⊆ transl x₀ ((J.interL T).specialSet C) :=
    subset_transl_interL G hsub hclos hconn J T γ x₀ X hX.1 hx₀ hXJ (heq ▸ hXT)
  have hJ'J : (J.interL T).specialSet C ⊆ J.specialSet C := by
    rw [hsub, (subspace_interL_sumL_proof G J T).1]
    exact inf_le_left
  have hJ'T : (J.interL T).specialSet C ⊆ T.specialSet C := by
    rw [hsub, (subspace_interL_sumL_proof G J T).1]
    exact inf_le_right
  have hclosed : IsZarClosed (U ∩ transl x₁ (T.specialSet C)) :=
    isZarClosed_inter hU.1 (isZarClosed_transl _ hT.1.1.closed)
  refine ⟨⟨hXT, ?_⟩, ?_⟩
  · obtain ⟨V', hV', hXV'⟩ := exists_component_superset hX.1 hclosed (Set.subset_inter
      (hX.2.1.trans Set.inter_subset_left) hXT)
    refine (hstop V' hV' hXV').trans (add_le_add ?_ ?_)
    · exact varDim_mono (hV'.2.1.trans Set.inter_subset_left)
    · exact_mod_cast dim_interL_le_left G J T
  · intro V' hV' hXV'
    have hcomp : IsComponentOf X (V' ∩ transl x₀ ((J.interL T).specialSet C)) := by
      refine ⟨hX.1, Set.subset_inter hXV' hXJ', fun X' hX' hXX' hX'V => ?_⟩
      refine hX.2.2 X' hX' hXX' (Set.subset_inter ((hX'V.trans Set.inter_subset_left).trans
        (hV'.2.1.trans Set.inter_subset_left)) ?_)
      intro y hy
      have hy' := (mem_transl_iff _ _ _).1 (hX'V hy).2
      have hx₀' := (mem_transl_iff _ _ _).1 (hXJ hx₀)
      rw [mem_transl_iff]
      have := hJ.add_mem _ hx₀' _ (hJ'J hy')
      simpa [sub_add_sub_cancel'] using this
    refine ⟨hcomp, le_antisymm (hstop V' hV' hXV') ?_⟩
    have hV'H : V' ⊆ transl x₀ (T.specialSet C) := by
      rw [heq]; exact hV'.2.1.trans Set.inter_subset_right
    have := dim_le_component_inter_coset x₀ hT.1 hJ'.1 hJ'T hV'.1 hV'H hcomp
    rw [hT.2, hJ'.2] at this
    exact this

end Descent

/-! ## 7. The finite tree -/

section Tree

variable {G}

/-- The children of a node `L_H`: the `L_H ∩ L`, `L ∈ 𝓛(δ(L_H))`, of smaller dimension. -/
def children (δ : G.RelSys → ℕ) (𝓛 : ℕ → Set G.RelSys) (T : G.RelSys) : Set G.RelSys :=
  (fun R => T.interL R) '' {R | R ∈ 𝓛 (δ T) ∧ (T.interL R).dim < T.dim}

/-- The nodes of depth `≤ k`. -/
def nodes (δ : G.RelSys → ℕ) (𝓛 : ℕ → Set G.RelSys) : ℕ → Set G.RelSys
  | 0 => {RelSys.lieAll}
  | k + 1 => nodes δ 𝓛 k ∪ ⋃ T ∈ nodes δ 𝓛 k, children δ 𝓛 T

theorem nodes_finite (δ : G.RelSys → ℕ) (𝓛 : ℕ → Set G.RelSys) (h𝓛 : ∀ d, (𝓛 d).Finite)
    (k : ℕ) : (nodes δ 𝓛 k).Finite := by
  induction k with
  | zero => exact Set.finite_singleton _
  | succ k ih =>
    refine ih.union (ih.biUnion fun T _ => ?_)
    exact ((h𝓛 (δ T)).subset (show {R | R ∈ 𝓛 (δ T) ∧ (T.interL R).dim < T.dim} ⊆ 𝓛 (δ T)
      from fun R hR => hR.1)).image _

theorem nodes_succ_sub (δ : G.RelSys → ℕ) (𝓛 : ℕ → Set G.RelSys) (k : ℕ) :
    nodes δ 𝓛 k ⊆ nodes δ 𝓛 (k + 1) :=
  Set.subset_union_left

theorem child_mem_nodes (δ : G.RelSys → ℕ) (𝓛 : ℕ → Set G.RelSys) {k : ℕ} {T T' : G.RelSys}
    (hT : T ∈ nodes δ 𝓛 k) (hT' : T' ∈ children δ 𝓛 T) : T' ∈ nodes δ 𝓛 (k + 1) :=
  Or.inr (Set.mem_biUnion hT hT')

theorem dim_lt_of_mem_children {δ : G.RelSys → ℕ} {𝓛 : ℕ → Set G.RelSys} {T T' : G.RelSys}
    (hT' : T' ∈ children δ 𝓛 T) : T'.dim < T.dim := by
  obtain ⟨R, hR, rfl⟩ := hT'
  exact hR.2

theorem nodes_mono (δ : G.RelSys → ℕ) (𝓛 : ℕ → Set G.RelSys) {k k' : ℕ} (h : k ≤ k') :
    nodes δ 𝓛 k ⊆ nodes δ 𝓛 k' := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => exact ih.trans (nodes_succ_sub δ 𝓛 k')

/-- **The descent along the tree**: starting at the root, which is good and not a stopping
node, and moving to a good child as long as the node is not a stopping node, one reaches a
good stopping node of depth `≤ n` other than the root. -/
theorem tree_descent (δ : G.RelSys → ℕ) (𝓛 : ℕ → Set G.RelSys) (Good Stop : G.RelSys → Prop)
    (hroot : Good RelSys.lieAll) (hrootStop : ¬ Stop RelSys.lieAll)
    (hstep : ∀ T, Good T → Stop T ∨ ∃ T' ∈ children δ 𝓛 T, Good T') :
    ∃ T ∈ nodes δ 𝓛 G.n, T.dim < G.n ∧ Good T ∧ Stop T := by
  have hlie := lieAll_dim G
  have hA : ∀ k, 1 ≤ k → ∃ T ∈ nodes δ 𝓛 k, Good T ∧ T.dim < G.n ∧ (Stop T ∨ T.dim + k ≤ G.n) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rcases hstep _ hroot with h | ⟨T', hT', hG⟩
      · exact absurd h hrootStop
      · have hd := dim_lt_of_mem_children hT'
        rw [hlie] at hd
        exact ⟨T', child_mem_nodes δ 𝓛 (Set.mem_singleton _) hT', hG, hd, Or.inr (by omega)⟩
    | succ k _ ih =>
      obtain ⟨T, hT, hG, hd, hS⟩ := ih
      by_cases hs : Stop T
      · exact ⟨T, nodes_succ_sub δ 𝓛 k hT, hG, hd, Or.inl hs⟩
      · have hk : T.dim + k ≤ G.n := hS.resolve_left hs
        rcases hstep T hG with h | ⟨T', hT', hG'⟩
        · exact absurd h hs
        · have hd' := dim_lt_of_mem_children hT'
          exact ⟨T', child_mem_nodes δ 𝓛 hT hT', hG', by omega, Or.inr (by omega)⟩
  rcases Nat.eq_zero_or_pos G.n with hn | hn
  · exfalso
    rcases hstep _ hroot with h | ⟨T', hT', -⟩
    · exact hrootStop h
    · have := dim_lt_of_mem_children hT'
      omega
  · obtain ⟨T, hT, hG, hd, hS⟩ := hA G.n hn
    refine ⟨T, hT, hd, hG, ?_⟩
    rcases hS with h | h
    · exact h
    · rcases hstep T hG with h' | ⟨T', hT', -⟩
      · exact h'
      · have := dim_lt_of_mem_children hT'
        omega

end Tree

/-! ## 8. Assembly -/

/-- **`thm:weakCIT`** (parts (a) and (b)), from `thm:UAS` and the Section 3 statements. The
conclusion is that of the frozen `WeakZilberPink.weakCIT`. -/
theorem weakCIT_of (hUAS : UASConcl.{u} G) (hsub : SubsetIffConcl.{u} G)
    (hclos : ClosureConcl.{u} G) (hconn : ConnConcl.{u} G) (hbc : BaseChangeConcl.{u} G) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ 𝒥 : Set G.RelSys, 𝒥.Finite ∧ (∀ H ∈ 𝒥, H.dim < G.n) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP →
        ∀ (J : G.RelSys) (γ : Fin G.n → C) (X : Set (Fin G.n → C)),
          IsComponentOf X (fibre IU p ∩ transl γ (J.specialSet C)) →
          varDim (fibre IU p) + (J.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞) →
          ∃ H ∈ 𝒥, ∀ x₀ ∈ X,
            (X ⊆ transl x₀ (H.specialSet C) ∧
              varDim X + (H.dim : WithBot ℕ∞) ≤ varDim (fibre IU p) + (J.dim : WithBot ℕ∞)) ∧
            ∀ V' : Set (Fin G.n → C), IsComponentOf V' (fibre IU p ∩ transl x₀ (H.specialSet C)) →
              X ⊆ V' →
              IsComponentOf X (V' ∩ transl x₀ ((J.interL H).specialSet C)) ∧
                varDim X + (H.dim : WithBot ℕ∞) = varDim V' + ((J.interL H).dim : WithBot ℕ∞) := by
  classical
  let δ : G.RelSys → ℕ := fun T => nodeDeg IU T
  have hU := fun d : ℕ => hUAS (UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb d)
  choose 𝓛 h𝓛fin _ h𝓛 using hU
  refine ⟨{T | T ∈ nodes δ 𝓛 G.n ∧ T.dim < G.n},
    (nodes_finite δ 𝓛 h𝓛fin G.n).subset fun T hT => hT.1, fun H hH => hH.2, ?_⟩
  intro C _ _ _ p hp J γ X hX hat
  have hUirr := hirr C p hp
  obtain ⟨x₁, hx₁⟩ := IsIrred.nonempty' hX.1
  let Good : G.RelSys → Prop := fun T => X ⊆ transl x₁ (T.specialSet C)
  let Stop : G.RelSys → Prop := fun T => ∀ V' : Set (Fin G.n → C),
    IsComponentOf V' (fibre IU p ∩ transl x₁ (T.specialSet C)) → X ⊆ V' →
      varDim X + (T.dim : WithBot ℕ∞) ≤ varDim V' + ((J.interL T).dim : WithBot ℕ∞)
  have hroot : Good RelSys.lieAll := by
    intro y _
    rw [specialSet_lieAll, transl_univ]
    trivial
  have hrootStop : ¬ Stop RelSys.lieAll := by
    intro h
    have hcomp : IsComponentOf (fibre IU p)
        (fibre IU p ∩ transl x₁ ((RelSys.lieAll : G.RelSys).specialSet C)) := by
      rw [specialSet_lieAll, transl_univ, Set.inter_univ]
      exact ⟨hUirr, subset_rfl, fun X' _ h1 h2 => le_antisymm h2 h1⟩
    have := h _ hcomp (hX.2.1.trans Set.inter_subset_left)
    rw [lieAll_dim, dim_interL_lieAll] at this
    exact absurd this (not_le.2 hat)
  have hstep : ∀ T, Good T → Stop T ∨ ∃ T' ∈ children δ 𝓛 T, Good T' := by
    intro T hT
    by_cases hs : Stop T
    · exact Or.inl hs
    · right
      simp only [Stop, not_forall, not_le] at hs
      obtain ⟨V', hV', hXV', ht⟩ := hs
      obtain ⟨R, hR, hdim, hsubR⟩ := descent_step G hsub hclos hconn (lieDeg_le_nodeDeg IU T)
        (𝓛 (δ T)) (h𝓛 (δ T)) (fibre IU p) J T γ x₁ X V' hX hx₁ hT hV' hXV'
        (component_cutOutDeg hbc IU T p x₁ V' hV') ht
      exact ⟨_, ⟨R, ⟨hR, hdim⟩, rfl⟩, hsubR⟩
  obtain ⟨T, hTn, hTdim, hTgood, hTstop⟩ := tree_descent δ 𝓛 Good Stop hroot hrootStop hstep
  exact ⟨T, ⟨hTn, hTdim⟩,
    node_conclusion G hsub hclos hconn (fibre IU p) hUirr J T γ x₁ X hX hx₁ hTgood hTstop⟩

end WeakCIT

end

end WeakZilberPink
