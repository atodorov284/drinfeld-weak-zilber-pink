module

public import DrinfeldWeakZilberPink.Proofs.Wire
public import DrinfeldWeakZilberPink.Proofs.DimCoset
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `cor:anomalous` and the last clause of `cor:closure`

Goal document: `goals/weak-zilber-pink/STATEMENTS.md`. Manuscript
`~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Corollary `cor:anomalous` (6.5) and
the last sentence of Corollary `cor:closure` (3.5). Frozen statements `WeakZilberPink.anomalous`
and `WeakZilberPink.weaklySpecial_closure` (appended to `Statement.lean`, owner-approved,
2026-12-24, after statement audit 2, gaps 4.1 and 3.1).

## Proof of `cor:anomalous`

* **Reduction to finitely many special subgroups** (the manuscript's converse direction). For an
  anomalous `X ⊆ V` choose an irreducible `W` with `X ⊆ W ⊆ V` minimizing the defect
  `δ(W) = dim J_W - dim W` and then maximizing `dim W`. It is weakly optimal (strict inclusions of
  irreducible varieties raise the dimension, `varDim_lt_of_ssubset`), so `J_W` lies in the finite
  set `Σ` of `thm:optimal`. Here `thm:optimal` is applied to the family of all irreducible
  varieties cut out in degree `≤ δ` (`Optimal.main_induction` with the family `degFam δ`), with
  `δ` a degree bound for equations of `V`.
* **Closedness** (the manuscript's "upper semicontinuity of the local fibre dimension of
  `V → G/H`"). For closed `V`, `H` and `k : ℕ` the set `locus V H k` of `v` lying on an
  irreducible `X ⊆ V ∩ (v + H)` with `dim X ≥ k` is closed (`isZarClosed_locus`). Let `z` lie in
  its closure and `Z` be an irreducible component of the closure through `z`, so that
  `locus ∩ Z` is dense in `Z`. The pairs `(w, a)` with `a ∈ locus ∩ Z` and `w ∈ X_a` lie, for
  `a` in a dense subset `B` of `Z`, in one irreducible `Y ⊆ 𝔸^σ × 𝔸^σ`, with `k` coordinates
  independent on each `X_a` (`a ∈ B`) for the same set `s`. Then `dim Y ≥ dim Z + k` (independent
  coordinates), `Y` contains the diagonal over `Z`, and Krull's height theorem at `z`
  (`DimCoset.exists_params`, `DimCoset.varDim_le_component_add_card`) gives a component of the
  fibre of `Y` over `z` through `(z, z)` of dimension `≥ k`, inside `V ∩ (z + H)`.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule MvPolynomial
open scoped RatFunc

noncomputable section

namespace Anomalous

/-! ## 1. Geometry of closed sets -/

section Geometry

variable {C : Type*} [Field C]

theorem mem_zeroLocus_span_iff {σ : Type*} (S : Set (MvPolynomial σ C)) (x : σ → C) :
    x ∈ zeroLocus C (Ideal.span S) ↔ ∀ f ∈ S, aeval x f = 0 := by
  rw [mem_zeroLocus_iff]
  refine ⟨fun h f hf => h f (Ideal.subset_span hf), fun h f hf => ?_⟩
  refine Submodule.span_induction (p := fun f _ => aeval x f = 0) h (map_zero _)
    (fun f g _ _ hf hg => by rw [map_add, hf, hg, add_zero])
    (fun a f _ hf => by rw [smul_eq_mul, map_mul, hf, mul_zero]) hf

theorem isZarClosed_preimage_polyMap {σ τ : Type*} (P : τ → MvPolynomial σ C) {X : Set (τ → C)}
    (hX : IsZarClosed X) : IsZarClosed {y | polyMap P y ∈ X} := by
  obtain ⟨I, rfl⟩ := hX
  refine ⟨Ideal.span (aeval P '' (I : Set (MvPolynomial τ C))), ?_⟩
  ext y
  rw [Set.mem_setOf_eq, mem_zeroLocus_span_iff, mem_zeroLocus_iff]
  have key : ∀ g : MvPolynomial τ C, aeval y (aeval P g) = aeval (polyMap P y) g := by
    intro g
    exact eval_aeval_polyMap P y g
  constructor
  · rintro h _ ⟨g, hg, rfl⟩
    rw [key]; exact h g hg
  · intro h g hg
    rw [← key]; exact h _ ⟨g, hg, rfl⟩

theorem isIrred_singleton {σ : Type*} (z : σ → C) : IsIrred ({z} : Set (σ → C)) := by
  have hvan : vanishingIdeal C ({z} : Set (σ → C)) = RingHom.ker (aeval z).toRingHom := by
    ext f
    simp [mem_vanishingIdeal_iff, RingHom.mem_ker]
  refine ⟨⟨RingHom.ker (aeval z).toRingHom, ?_⟩, ?_⟩
  · ext y
    simp only [Set.mem_singleton_iff, mem_zeroLocus_iff, RingHom.mem_ker]
    constructor
    · rintro rfl f hf
      simpa using hf
    · intro h
      funext i
      have := h (X i - MvPolynomial.C (z i)) (by simp)
      simpa [sub_eq_zero] using this
  · rw [hvan]
    exact RingHom.ker_isPrime _

theorem isZarClosed_biUnion {σ ι : Type*} [Finite σ] [IsAlgClosed C] (S : Finset ι)
    (A : ι → Set (σ → C)) (hA : ∀ i ∈ S, IsZarClosed (A i)) : IsZarClosed (⋃ i ∈ S, A i) := by
  classical
  refine ⟨vanishingIdeal C (⋃ i ∈ S, A i), le_antisymm ?_ ?_⟩
  · intro x hx f hf
    exact (mem_vanishingIdeal_iff.1 hf) x hx
  · intro z hz
    by_contra hzA
    have hex : ∀ i ∈ S, ∃ f ∈ vanishingIdeal C (A i), aeval z f ≠ 0 := by
      intro i hi
      by_contra hcon
      push Not at hcon
      apply hzA
      refine Set.mem_biUnion hi ?_
      rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed (hA i hi), mem_zeroLocus_iff]
      exact hcon
    choose! f hf hfz using hex
    have hmem : ∏ i ∈ S, f i ∈ vanishingIdeal C (⋃ i ∈ S, A i) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
      rw [map_prod]
      exact Finset.prod_eq_zero hj ((mem_vanishingIdeal_iff.1 (hf j hj)) x hxj)
    have := (mem_zeroLocus_iff.1 hz) _ hmem
    rw [map_prod] at this
    exact (Finset.prod_ne_zero_iff.2 hfz) this

/-- Prime avoidance for vanishing ideals of a finite union. -/
theorem exists_vanishingIdeal_le {σ ι : Type*} (S : Finset ι) (B : ι → Set (σ → C))
    (p : Ideal (MvPolynomial σ C)) [p.IsPrime] (h : vanishingIdeal C (⋃ j ∈ S, B j) ≤ p) :
    ∃ j ∈ S, vanishingIdeal C (B j) ≤ p := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∀ j ∈ S, ∃ g ∈ vanishingIdeal C (B j), g ∉ p := fun j hj =>
    Set.not_subset.1 (hcon j hj)
  choose! g hg hgp using hex
  have hmem : ∏ j ∈ S, g j ∈ vanishingIdeal C (⋃ j ∈ S, B j) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
    rw [map_prod]
    exact Finset.prod_eq_zero hj ((mem_vanishingIdeal_iff.1 (hg j hj)) x hxj)
  obtain ⟨j, hj, hjp⟩ := Ideal.IsPrime.prod_mem_iff.1 (h hmem)
  exact hgp j hj hjp

variable [IsAlgClosed C] {σ : Type*} [Fintype σ]

/-- A point of the closure of `S` lies on the zero locus of a minimal prime of `I(S)`. -/
theorem exists_minimalPrime_mem (S : Set (σ → C)) {z : σ → C}
    (hz : z ∈ zeroLocus C (vanishingIdeal C S)) :
    ∃ q ∈ (vanishingIdeal C S).minimalPrimes, z ∈ zeroLocus C q := by
  classical
  by_contra hcon
  push Not at hcon
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal C S)
  have hex : ∀ q ∈ hfin.toFinset, ∃ f ∈ q, aeval z f ≠ 0 := by
    intro q hq
    have := hcon q (hfin.mem_toFinset.1 hq)
    rw [mem_zeroLocus_iff] at this
    push Not at this
    exact this
  choose! f hf hfz using hex
  have hrad : ∏ q ∈ hfin.toFinset, f q ∈ (vanishingIdeal C S).radical := by
    rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    intro q hq
    rw [← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hq)]
    exact Ideal.mul_mem_right _ _ (hf q (hfin.mem_toFinset.2 hq))
  obtain ⟨n, hn⟩ := hrad
  have := (mem_zeroLocus_iff.1 hz) _ hn
  rw [map_pow, map_prod] at this
  exact pow_ne_zero n (Finset.prod_ne_zero_iff.2 hfz) this

/-- `S ∩ V(q)` is dense in `V(q)` for a minimal prime `q` of `I(S)`. -/
theorem vanishingIdeal_inter_minimalPrime (S : Set (σ → C)) {q : Ideal (MvPolynomial σ C)}
    (hq : q ∈ (vanishingIdeal C S).minimalPrimes) :
    vanishingIdeal C (S ∩ zeroLocus C q) = q := by
  classical
  haveI : q.IsPrime := hq.1.1
  apply le_antisymm _ ((le_vanishingIdeal_zeroLocus q).trans
    (vanishingIdeal_anti_mono Set.inter_subset_right))
  intro f hf
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal C S)
  have hex : ∀ q' ∈ hfin.toFinset.erase q, ∃ g ∈ q', g ∉ q := by
    intro q' hq'
    obtain ⟨hne, hq'm⟩ := Finset.mem_erase.1 hq'
    have hq'm := hfin.mem_toFinset.1 hq'm
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm hcon (hq.2 hq'm.1 hcon))
  choose! g hg hgq using hex
  have hmem : f * ∏ q' ∈ hfin.toFinset.erase q, g q' ∈ vanishingIdeal C S := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    by_cases hxq : x ∈ zeroLocus C q
    · rw [map_mul, (mem_vanishingIdeal_iff.1 hf) x ⟨hx, hxq⟩, zero_mul]
    · obtain ⟨q', hq', hxq'⟩ := exists_minimalPrime_mem S (z := x)
        (fun f hf => (mem_vanishingIdeal_iff.1 hf) x hx)
      have hne : q' ≠ q := by rintro rfl; exact hxq hxq'
      have hq'e : q' ∈ hfin.toFinset.erase q := Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hq'⟩
      rw [map_mul, map_prod, Finset.prod_eq_zero hq'e ((mem_zeroLocus_iff.1 hxq') _ (hg q' hq'e)),
        mul_zero]
  rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› (hq.1.2 hmem) with h | h
  · exact h
  · obtain ⟨q', hq', h'⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact absurd h' (hgq q' hq')

/-- **Strict inclusions of irreducible varieties raise the dimension** (dimension formula
`ht p + dim A/p = dim A` in `C[Y]`, Tau Ceti). -/
theorem varDim_lt_of_ssubset {W W' : Set (σ → C)} (hW : IsIrred W) (hW' : IsIrred W')
    (h : W ⊆ W') (hne : W ≠ W') : varDim W < varDim W' := by
  classical
  haveI : (vanishingIdeal C W).IsPrime := hW.2
  haveI : (vanishingIdeal C W').IsPrime := hW'.2
  have hle : vanishingIdeal C W' ≤ vanishingIdeal C W := vanishingIdeal_anti_mono h
  have hne' : vanishingIdeal C W' ≠ vanishingIdeal C W := by
    intro heq
    apply hne
    rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hW.1,
      ← Intrinsic.zeroLocus_vanishingIdeal_of_closed hW'.1, heq]
  have hlt : (vanishingIdeal C W').height < (vanishingIdeal C W).height :=
    Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hle hne')
  have e1 := Ideal.height_add_ringKrullDim_quotient_of_finiteType C (vanishingIdeal C W')
  have e2 := Ideal.height_add_ringKrullDim_quotient_of_finiteType C (vanishingIdeal C W)
  obtain ⟨a, ha⟩ := Optimal.varDim_irred_nat hW
  obtain ⟨b, hb⟩ := Optimal.varDim_irred_nat hW'
  unfold varDim at ha hb ⊢
  rw [ha, hb]
  rw [hb] at e1
  rw [ha] at e2
  have heq := e1.trans e2.symm
  have hfin : (vanishingIdeal C W').height ≠ ⊤ := ne_top_of_lt hlt
  obtain ⟨h', hh'⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [← hh'] at hlt heq
  generalize (vanishingIdeal C W).height = H at hlt heq
  induction H using ENat.recTopCoe with
  | top =>
    exfalso
    have : ((h' + b : ℕ) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
      rw [← top_add (a : ℕ∞)]
      push_cast
      exact heq
    exact ENat.natCast_ne_top _ (WithBot.coe_injective this)
  | coe H =>
    have hlt' : h' < H := by exact_mod_cast hlt
    have heq' : h' + b = H + a := by
      have : ((h' + b : ℕ) : WithBot ℕ∞) = ((H + a : ℕ) : WithBot ℕ∞) := by
        push_cast; exact heq
      exact_mod_cast this
    exact_mod_cast (show a < b by omega)

/-! ## 2. Upper semicontinuity of the local dimension of `V ∩ (v + H)` -/

/-- The points `v` lying on an irreducible `X ⊆ V ∩ (v + H)` of dimension `≥ k`. -/
def locus (V H : Set (σ → C)) (k : ℕ) : Set (σ → C) :=
  {v | ∃ X : Set (σ → C), IsIrred X ∧ v ∈ X ∧ X ⊆ V ∧ X ⊆ transl v H ∧ (k : WithBot ℕ∞) ≤ varDim X}

theorem polyMap_elim (a : σ → C) :
    polyMap (Sum.elim (fun i => (X i : MvPolynomial σ C)) (fun i => MvPolynomial.C (a i))) =
      fun w => Sum.elim w a := by
  funext w j
  cases j <;> simp [polyMap]

theorem polyMap_inl :
    polyMap (fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ σ) C)) = fun y i => y (Sum.inl i) := by
  funext y i
  simp [polyMap]

/-- The incidence `{(w, a) : a ∈ Z, w ∈ V, w - a ∈ H}` is closed. -/
theorem isZarClosed_incidence {V H Z : Set (σ → C)} (hV : IsZarClosed V) (hH : IsZarClosed H)
    (hZ : IsZarClosed Z) :
    IsZarClosed {y : σ ⊕ σ → C | (fun i => y (Sum.inl i)) ∈ V ∧
      (fun i => y (Sum.inl i) - y (Sum.inr i)) ∈ H ∧ (fun i => y (Sum.inr i)) ∈ Z} := by
  have h1 := isZarClosed_preimage_polyMap (fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ σ) C)) hV
  have h2 := isZarClosed_preimage_polyMap
    (fun i : σ => (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (σ ⊕ σ) C)) hH
  have h3 := isZarClosed_preimage_polyMap (fun i : σ => (X (Sum.inr i) : MvPolynomial (σ ⊕ σ) C)) hZ
  have := Optimal.isZarClosed_inter h1 (Optimal.isZarClosed_inter h2 h3)
  convert this using 1
  ext y
  have e1 : polyMap (fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ σ) C)) y =
      fun i => y (Sum.inl i) := by funext i; simp [polyMap]
  have e2 : polyMap (fun i : σ => (X (Sum.inl i) - X (Sum.inr i) : MvPolynomial (σ ⊕ σ) C)) y =
      fun i => y (Sum.inl i) - y (Sum.inr i) := by funext i; simp [polyMap]
  have e3 : polyMap (fun i : σ => (X (Sum.inr i) : MvPolynomial (σ ⊕ σ) C)) y =
      fun i => y (Sum.inr i) := by funext i; simp [polyMap]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, e1, e2, e3]

/-- **Upper semicontinuity** (the manuscript's "upper semicontinuity of the local fibre dimension
of `V → G/H`", in the form used by `cor:anomalous`). -/
theorem isZarClosed_locus {V H : Set (σ → C)} (hV : IsZarClosed V) (hH : IsZarClosed H) (k : ℕ) :
    IsZarClosed (locus V H k) := by
  classical
  set A := locus V H k with hAdef
  suffices hsub : zeroLocus C (vanishingIdeal C A) ⊆ A by
    refine ⟨vanishingIdeal C A, le_antisymm ?_ hsub⟩
    intro x hx f hf
    exact (mem_vanishingIdeal_iff.1 hf) x hx
  intro z hz
  obtain ⟨p, hp, hzp⟩ := exists_minimalPrime_mem A hz
  haveI : p.IsPrime := hp.1.1
  set Z := zeroLocus C p with hZdef
  have hAZ : vanishingIdeal C (A ∩ Z) = p := vanishingIdeal_inter_minimalPrime A hp
  have hIZ : vanishingIdeal C Z = p := IsPrime.vanishingIdeal_zeroLocus p
  have hZirr : IsIrred Z := DimCoset.isIrred_zeroLocus_prime p
  -- choices of `X_a` and of `k` independent coordinates on it
  have hX : ∀ a ∈ A ∩ Z, ∃ X : Set (σ → C), IsIrred X ∧ a ∈ X ∧ X ⊆ V ∧ X ⊆ transl a H ∧
      ∃ s : Finset σ, s ∈ (Finset.univ : Finset σ).powersetCard k ∧ Optimal.IndepOn X s := by
    rintro a ⟨⟨X, h1, h2, h3, h4, h5⟩, -⟩
    obtain ⟨s, hs, hsI⟩ := Optimal.exists_indepOn h5
    exact ⟨X, h1, h2, h3, h4, s, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hs⟩, hsI⟩
  choose! Xf hXirr hXa hXV hXH sf hsf hsfI using hX
  set U : Set (σ ⊕ σ → C) := ⋃ a ∈ A ∩ Z, (fun w => Sum.elim w a) '' Xf a with hUdef
  have hfinU := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal C U)
  have hpiece : ∀ a ∈ A ∩ Z, ∃ q ∈ (vanishingIdeal C U).minimalPrimes,
      q ≤ vanishingIdeal C ((fun w => Sum.elim w a) '' Xf a) := by
    intro a ha
    have hpr : (vanishingIdeal C ((fun w => Sum.elim w a) '' Xf a)).IsPrime := by
      rw [← polyMap_elim]
      exact DimCoset.isPrime_image_polyMap _ (hXirr a ha).2
    exact Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono
      (Set.subset_biUnion_of_mem (u := fun a => (fun w => Sum.elim w a) '' Xf a) ha))
  choose! qf hqf hqle using hpiece
  let Q := hfinU.toFinset ×ˢ (Finset.univ : Finset σ).powersetCard k
  let B : Ideal (MvPolynomial (σ ⊕ σ) C) × Finset σ → Set (σ → C) :=
    fun js => {a | a ∈ A ∩ Z ∧ qf a = js.1 ∧ sf a = js.2}
  have hcov : A ∩ Z ⊆ ⋃ js ∈ Q, B js := by
    intro a ha
    exact Set.mem_biUnion (x := (qf a, sf a))
      (Finset.mem_product.2 ⟨hfinU.mem_toFinset.2 (hqf a ha), hsf a ha⟩) ⟨ha, rfl, rfl⟩
  obtain ⟨⟨q, s⟩, hjs, hBp⟩ := exists_vanishingIdeal_le Q B p
    ((vanishingIdeal_anti_mono hcov).trans hAZ.le)
  obtain ⟨hqm, hsk⟩ := Finset.mem_product.1 hjs
  have hqm : q ∈ (vanishingIdeal C U).minimalPrimes := hfinU.mem_toFinset.1 hqm
  have hsk : s.card = k := (Finset.mem_powersetCard.1 hsk).2
  haveI : q.IsPrime := hqm.1.1
  set Bq := B (q, s) with hBqdef
  have hBeq : vanishingIdeal C Bq = p := le_antisymm hBp
    (hIZ.symm.le.trans (vanishingIdeal_anti_mono fun a ha => ha.1.2))
  set Y := zeroLocus C q with hYdef
  have hYirr : IsIrred Y := DimCoset.isIrred_zeroLocus_prime q
  -- (i) the pieces over `Bq` lie in `Y`
  have hYpt : ∀ a ∈ Bq, ∀ w ∈ Xf a, Sum.elim w a ∈ Y := by
    rintro a ⟨ha, hqa, -⟩ w hw
    rw [hYdef, mem_zeroLocus_iff]
    intro f hf
    have hqa' : qf a = q := hqa
    have := hqle a ha (hqa' ▸ hf)
    exact (mem_vanishingIdeal_iff.1 this) _ ⟨w, hw, rfl⟩
  -- (ii) `Y` lies in the incidence
  have hYT : ∀ y ∈ Y, (fun i => y (Sum.inl i)) ∈ V ∧
      (fun i => y (Sum.inl i) - y (Sum.inr i)) ∈ H ∧ (fun i => y (Sum.inr i)) ∈ Z := by
    have hUT : U ⊆ {y : σ ⊕ σ → C | (fun i => y (Sum.inl i)) ∈ V ∧
        (fun i => y (Sum.inl i) - y (Sum.inr i)) ∈ H ∧ (fun i => y (Sum.inr i)) ∈ Z} := by
      intro y hy
      obtain ⟨a, ha, hy⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨w, hw, rfl⟩ := hy
      refine ⟨hXV a ha hw, ?_, ha.2⟩
      obtain ⟨h, hh, rfl⟩ := hXH a ha hw
      simpa using hh
    intro y hy
    exact DimCoset.closure_subset (isZarClosed_incidence hV hH ⟨p, rfl⟩) hUT
      (zeroLocus_anti_mono hqm.1.2 hy)
  -- (iii) the diagonal over `Z` lies in `Y`
  have hdiag : ∀ z' ∈ Z, Sum.elim z' z' ∈ Y := by
    intro z' hz'
    rw [hYdef, mem_zeroLocus_iff]
    intro f hf
    let g : MvPolynomial σ C := aeval (Sum.elim (fun i => (X i : MvPolynomial σ C))
      (fun i => (X i : MvPolynomial σ C))) f
    have hg : ∀ x : σ → C, aeval x g = aeval (Sum.elim x x) f := by
      intro x
      have := eval_aeval_polyMap (Sum.elim (fun i => (X i : MvPolynomial σ C))
        (fun i => (X i : MvPolynomial σ C))) x f
      have hpm : polyMap (Sum.elim (fun i => (X i : MvPolynomial σ C))
          (fun i => (X i : MvPolynomial σ C))) x = Sum.elim x x := by
        funext j; cases j <;> simp [polyMap]
      rw [hpm] at this
      exact this
    have hgB : g ∈ vanishingIdeal C Bq := by
      rw [mem_vanishingIdeal_iff]
      intro a ha
      rw [hg]
      exact (mem_zeroLocus_iff.1 (hYpt a ha a (hXa a ha.1))) f hf
    rw [hBeq] at hgB
    rw [← hg]
    exact (mem_zeroLocus_iff.1 hz') g hgB
  -- (iv) `dim Y ≥ dim Z + k`
  obtain ⟨dZ, hdZ⟩ := Optimal.varDim_irred_nat hZirr
  have hYdim : ((k + dZ : ℕ) : WithBot ℕ∞) ≤ varDim Y := by
    obtain ⟨t, ht, htZ⟩ := Optimal.exists_indepOn (Z := Z) (k := dZ) hdZ.ge
    let u : Finset (σ ⊕ σ) := s.disjSum t
    let φ : s ⊕ t → u := Sum.elim (fun i => ⟨Sum.inl i.1, Finset.inl_mem_disjSum.2 i.2⟩)
      (fun i => ⟨Sum.inr i.1, Finset.inr_mem_disjSum.2 i.2⟩)
    have hφ : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro (i | i) (j | j) h
        · have h' : (Sum.inl i.1 : σ ⊕ σ) = Sum.inl j.1 := congrArg Subtype.val h
          exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h'))
        · have h' : (Sum.inl i.1 : σ ⊕ σ) = Sum.inr j.1 := congrArg Subtype.val h
          exact absurd h' Sum.inl_ne_inr
        · have h' : (Sum.inr i.1 : σ ⊕ σ) = Sum.inl j.1 := congrArg Subtype.val h
          exact absurd h' Sum.inr_ne_inl
        · have h' : (Sum.inr i.1 : σ ⊕ σ) = Sum.inr j.1 := congrArg Subtype.val h
          exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h'))
      · rintro ⟨i | i, hi⟩
        · exact ⟨Sum.inl ⟨i, Finset.inl_mem_disjSum.1 hi⟩, rfl⟩
        · exact ⟨Sum.inr ⟨i, Finset.inr_mem_disjSum.1 hi⟩, rfl⟩
    let e := Equiv.ofBijective φ hφ
    have hind : Optimal.IndepOn Y u := by
      intro P hP
      let p₁ := rename e.symm P
      let p₂ := sumAlgEquiv C s t p₁
      have hval : ∀ w a : σ → C, eval (Sum.elim w a) (rename Subtype.val P) =
          eval (Sum.elim (fun i : s => w i) (fun i : t => a i)) p₁ := by
        intro w a
        rw [eval_rename, eval_rename]
        have : (Sum.elim w a ∘ Subtype.val : u → C) =
            (Sum.elim (fun i : s => w i) (fun i : t => a i)) ∘ e.symm := by
          funext i
          obtain ⟨j, rfl⟩ := e.surjective i
          rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
          cases j <;> rfl
        rw [this]
      have h2 : p₂ = 0 := by
        refine MvPolynomial.ext _ _ fun m => ?_
        rw [MvPolynomial.coeff_zero]
        apply htZ
        rw [hIZ, ← hBeq, mem_vanishingIdeal_iff]
        intro a ha
        change eval a (rename Subtype.val (p₂.coeff m)) = 0
        rw [eval_rename, ← coeff_map]
        have hsa : sf a = s := ha.2.2
        have hr : map (eval (fun i : t => a i)) p₂ = 0 := by
          apply (hsa ▸ hsfI a ha.1 : Optimal.IndepOn (Xf a) s)
          rw [mem_vanishingIdeal_iff]
          intro w hw
          have := (mem_vanishingIdeal_iff.1 hP) _ (hYpt a ha w hw)
          change eval (Sum.elim w a) (rename Subtype.val P) = 0 at this
          change eval w (rename Subtype.val (map (eval (fun i : t => a i)) p₂)) = 0
          rw [eval_rename]
          change eval (fun i : s => w i) (map (eval (fun i : t => a i)) p₂) = 0
          rw [DimCoset.eval_sumAlgEquiv, ← hval]
          exact this
        rw [show (a ∘ Subtype.val : t → C) = fun i : t => a i from rfl, hr]
        rfl
      have h1 : p₁ = 0 := (sumAlgEquiv C s t).injective (by rw [map_zero]; exact h2)
      have : P = rename e p₁ := by
        simp only [p₁, rename_rename]
        simp
      rw [this, h1, map_zero]
    have := Optimal.card_le_varDim_of_indepOn hYirr hind
    rw [Finset.card_disjSum, hsk, ht] at this
    exact this
  -- (v) the fibre over `z`
  have hZcl : IsZarClosed Z := ⟨p, rfl⟩
  set Z' := transl (-z) Z with hZ'def
  have hZ'irr : IsIrred Z' := by
    refine ⟨Optimal.isZarClosed_transl _ hZcl, ?_⟩
    rw [hZ'def, transl_eq_image_polyMap]
    exact DimCoset.isPrime_image_polyMap _ hZirr.2
  have h0 : (0 : σ → C) ∈ Z' := ⟨z, hzp, by simp⟩
  have hZ'dim : varDim Z' = dZ := by rw [hZ'def, varDim_transl, hdZ]
  obtain ⟨s', hs'card, hs'0, hs'prop⟩ := DimCoset.exists_params hZ'irr h0
  let P : σ → MvPolynomial (σ ⊕ σ) C := fun i => X (Sum.inr i) - MvPolynomial.C (z i)
  have hPm : ∀ y : σ ⊕ σ → C, polyMap P y = fun i => y (Sum.inr i) - z i := by
    intro y; funext i; simp [P, polyMap]
  let g : MvPolynomial σ C → MvPolynomial (σ ⊕ σ) C := fun f => aeval P f
  have hg : ∀ (y : σ ⊕ σ → C) (f : MvPolynomial σ C),
      aeval y (g f) = aeval (fun i => y (Sum.inr i) - z i) f := by
    intro y f
    have := eval_aeval_polyMap P y f
    rw [hPm] at this
    exact this
  set s'' := s'.image g with hs''def
  set pt : σ ⊕ σ → C := Sum.elim z z with hptdef
  have hpt : pt ∈ Y ∩ zeroLocus C (Ideal.span (s'' : Set (MvPolynomial (σ ⊕ σ) C))) := by
    refine ⟨hdiag z hzp, ?_⟩
    rw [mem_zeroLocus_span_iff]
    intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
    rw [hg]
    have : (fun i => pt (Sum.inr i) - z i) = 0 := by funext i; simp [pt]
    rw [this]
    exact hs'0 f₀ hf₀
  obtain ⟨W, hW, hptW⟩ := DimCoset.exists_component_superset' (isIrred_singleton pt)
    (Optimal.isZarClosed_inter hYirr.1 ⟨_, rfl⟩) (Set.singleton_subset_iff.2 hpt)
  have hptW : pt ∈ W := hptW rfl
  have hKr := DimCoset.varDim_le_component_add_card hYirr s'' hW
  obtain ⟨dW, hdW⟩ := Optimal.varDim_irred_nat hW.1
  have hcard : s''.card ≤ dZ := by
    have h1 : s''.card ≤ s'.card := Finset.card_image_le
    have h2 : (s'.card : WithBot ℕ∞) ≤ dZ := hZ'dim ▸ hs'card
    have : s'.card ≤ dZ := by exact_mod_cast h2
    omega
  have hkW : k ≤ dW := by
    have := hYdim.trans hKr
    rw [hdW] at this
    have : k + dZ ≤ dW + s''.card := by exact_mod_cast this
    omega
  -- the base points of `W` are `z`
  have hbase : ∀ y ∈ W, ∀ i, y (Sum.inr i) = z i := by
    set M := polyMap P '' W with hMdef
    have hMirr : IsIrred (zeroLocus C (vanishingIdeal C M)) :=
      DimCoset.isIrred_closure (DimCoset.isPrime_image_polyMap P hW.1.2)
    have hMsub : zeroLocus C (vanishingIdeal C M) ⊆
        Z' ∩ zeroLocus C (Ideal.span (s' : Set (MvPolynomial σ C))) := by
      apply DimCoset.closure_subset (Optimal.isZarClosed_inter hZ'irr.1 ⟨_, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩
      have hyY := hW.2.1 hy
      refine ⟨⟨fun i => y (Sum.inr i), (hYT y hyY.1).2.2, ?_⟩, ?_⟩
      · rw [hPm]; funext i; simp only [Pi.add_apply, Pi.neg_apply]; abel
      · rw [mem_zeroLocus_span_iff]
        intro f hf
        rw [hPm, ← hg]
        exact (mem_zeroLocus_span_iff _ _).1 hyY.2 _
          (Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_coe.1 hf)))
    have h0M : (0 : σ → C) ∈ zeroLocus C (vanishingIdeal C M) := by
      have : (0 : σ → C) ∈ M := ⟨pt, hptW, by rw [hPm]; funext i; simp [pt]⟩
      rw [mem_zeroLocus_iff]
      intro f hf
      exact (mem_vanishingIdeal_iff.1 hf) _ this
    have hT := hs'prop _ hMirr h0M (fun x hx => (hMsub hx).1)
      (fun f hf x hx => (mem_zeroLocus_span_iff _ _).1 (hMsub hx).2 f hf)
    intro y hy i
    have hyM : polyMap P y ∈ zeroLocus C (vanishingIdeal C M) := by
      rw [mem_zeroLocus_iff]
      intro f hf
      exact (mem_vanishingIdeal_iff.1 hf) _ ⟨y, hy, rfl⟩
    have hy0 := hT hyM
    rw [Set.mem_singleton_iff, hPm] at hy0
    have := congrFun hy0 i
    simpa [sub_eq_zero] using this
  -- the fibre `X_z`
  set Xz : Set (σ → C) := {w | Sum.elim w z ∈ W} with hXzdef
  have hWeq : W = (fun w => Sum.elim w z) '' Xz := by
    ext y
    constructor
    · intro hy
      have hyeq : Sum.elim (fun i => y (Sum.inl i)) z = y := by
        funext j
        cases j with
        | inl i => rfl
        | inr i => exact (hbase y hy i).symm
      refine ⟨fun i => y (Sum.inl i), ?_, hyeq⟩
      show Sum.elim _ z ∈ W
      rw [hyeq]; exact hy
    · rintro ⟨w, hw, rfl⟩; exact hw
  have hXzirr : IsIrred Xz := by
    refine ⟨?_, ?_⟩
    · have := isZarClosed_preimage_polyMap
        (Sum.elim (fun i => (X i : MvPolynomial σ C)) (fun i => MvPolynomial.C (z i))) hW.1.1
      rw [polyMap_elim] at this
      exact this
    · have hXz : Xz = polyMap (fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ σ) C)) '' W := by
        rw [polyMap_inl]
        ext w
        constructor
        · intro hw; exact ⟨_, hw, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          rw [hWeq] at hy
          obtain ⟨w', hw', rfl⟩ := hy
          exact hw'
      rw [hXz]
      exact DimCoset.isPrime_image_polyMap _ hW.1.2
  have hXzdim : varDim Xz = varDim W := by
    have hsurj : Function.Surjective (aeval (Sum.elim (fun i => (X i : MvPolynomial σ C))
        (fun i => MvPolynomial.C (z i))) : MvPolynomial (σ ⊕ σ) C →ₐ[C] MvPolynomial σ C) := by
      intro f
      refine ⟨rename Sum.inl f, ?_⟩
      rw [aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]
    have := varDim_image_polyMap _ hsurj Xz
    rw [polyMap_elim, ← hWeq] at this
    exact this.symm
  refine ⟨Xz, hXzirr, hptW, ?_, ?_, ?_⟩
  · intro w hw
    exact (hYT _ (hW.2.1 hw).1).1
  · intro w hw
    refine ⟨fun i => w i - z i, (hYT _ (hW.2.1 hw).1).2.1, ?_⟩
    funext i; simp
  · rw [hXzdim, hdW]; exact_mod_cast hkW

end Geometry

/-! ## 3. Arithmetic -/

theorem lex_lt {A A' B B' N : ℕ} (hA : A' ≤ A) (hB : B' < B) : A' * N + B' < A * N + B := by
  have := Nat.mul_le_mul_right N hA
  omega

theorem le_of_lex_le {A A' B B' N : ℕ} (hB : B' < N) (h : A * N + B ≤ A' * N + B') : A ≤ A' := by
  by_contra h'
  push Not at h'
  have := Nat.mul_le_mul_right N (show A' + 1 ≤ A from h')
  rw [add_mul, one_mul] at this
  omega

theorem cond_iff {d dV r n : ℕ} :
    ((1 : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
        (dV : WithBot ℕ∞) + (r : WithBot ℕ∞) < (d : WithBot ℕ∞) + (n : WithBot ℕ∞)) ↔
      max 1 (dV + r + 1 - n) ≤ d := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 1 ≤ d := by exact_mod_cast h1
    have h2' : dV + r < d + n := by exact_mod_cast h2
    omega
  · intro h
    exact ⟨by exact_mod_cast (show 1 ≤ d by omega),
      by exact_mod_cast (show dV + r < d + n by omega)⟩

/-! ## 4. `thm:optimal` for varieties of bounded degree -/

section WZP

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- The family of all irreducible subvarieties of `G_C` cut out in degree `≤ δ`. -/
def degFam (δ : ℕ) : Optimal.VFam.{u} G :=
  fun _ _ _ _ => {V | FibreDim.CutOutDeg δ V ∧ IsIrred V}

/-- **`thm:optimal` for the family of irreducible varieties cut out in degree `≤ δ`**, from
`Optimal.main_induction` and the proved Section 3 and 5 statements. -/
theorem optimal_deg (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (δ : ℕ) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧ ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
      ∀ V : Set (Fin G.n → C), FibreDim.CutOutDeg δ V → IsIrred V →
      ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W V →
      ∀ R : G.RelSys, R.IsClosureOf C W → (∀ x₀ ∈ W, W ⊆ transl x₀ (R.specialSet C)) →
        ∃ R' ∈ Sig, R'.subspace Kb = R.subspace Kb := by
  have hSub : Optimal.SubsetIffHyp.{u} G := fun _ _ _ _ R R' => specialSet_subset_iff_proof G R R'
  have hCl : Optimal.ClosureHyp.{u} G := fun _ _ _ _ X hX => special_closure_proof G X hX
  have hBC : Optimal.BaseChangeHyp.{u} G := fun _ _ _ _ R => specialIdeal_baseChange_proof G R
  have hLie : Optimal.LieSetHyp.{u} G := fun _ _ _ _ R => lieSet_isConnAlgSubgroup_proof G R
  have hFC : Optimal.FormalCritHyp.{u} G :=
    fun _ _ _ _ R _ 𝔭 _ x hx => formal_criterion_proof G R 𝔭 x hx
  have hU : UAS.UltraASConcl.{u} G := ultraASConcl_of_frozen ultraASFrozen_holds G hP hT
  set F := degFam.{u} G δ
  have hFirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ F C, IsIrred V :=
    fun _ _ _ _ _ hV => hV.2
  have hBdd : Optimal.BddFam G F := ⟨δ, fun _ _ _ _ _ hV => hV.1⟩
  obtain ⟨Sig, hSig, h⟩ := Optimal.main_induction G hSub hCl F
    (fun Ls => Optimal.uasClosure_of_bddFam G hU hSub hLie hFC _
      (Optimal.bddFam_iterFam G hBC F hBdd Ls) (Optimal.irred_of_mem_iterFam hFirr Ls))
    hFirr _ [] RelSys.lieAll le_rfl
    (fun C _ _ _ V _ R _ => by rw [Optimal.subspace_lieAll]; exact le_top)
  exact ⟨Sig, hSig, fun C _ _ _ V hδ hV W hW R hR hRx => h C V ⟨hδ, hV⟩ W hW R hR hRx⟩

/-- Every closed subset of `G_C` is cut out in some bounded degree. -/
theorem exists_cutOutDeg {C : Type*} [Field C] {V : Set (Fin G.n → C)} (hV : IsZarClosed V) :
    ∃ δ : ℕ, FibreDim.CutOutDeg δ V := by
  classical
  obtain ⟨I, rfl⟩ := hV
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  refine ⟨S.sup totalDegree, ?_⟩
  rw [← hS]
  exact Optimal.cutOutDeg_zeroLocus_span _ fun f hf => Finset.le_sup (f := totalDegree) hf

end WZP

end Anomalous

/-! ## 5. The frozen statements -/

section Frozen

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **`cor:closure`, last clause**, the frozen `weaklySpecial_closure`. -/
theorem weaklySpecial_closure_proof (X : Set (Fin G.n → C)) (hX : IsIrred X) (R : G.RelSys)
    (hR : R.IsClosureOf C X) (x₀ : Fin G.n → C) (hx₀ : x₀ ∈ X) :
    X ⊆ transl x₀ (R.specialSet C) ∧ G.IsWeaklySpecial C (transl x₀ (R.specialSet C)) ∧
      ∀ Y : Set (Fin G.n → C), G.IsWeaklySpecial C Y → X ⊆ Y → transl x₀ (R.specialSet C) ⊆ Y := by
  obtain ⟨⟨x₁, hx₁, hX₁⟩, hmin⟩ := hR
  have hXx₀ : X ⊆ transl x₀ (R.specialSet C) := SpecialGeneric.subset_transl_of_mem C R hX₁ hx₀
  refine ⟨hXx₀, ⟨x₀, R, rfl⟩, ?_⟩
  rintro Y ⟨γ, R', rfl⟩ hXY
  -- `X ⊆ x₀ + H_{R'}`, since `γ + H_{R'} = x₀ + H_{R'}`
  have hX' : X ⊆ transl x₀ (R'.specialSet C) := SpecialGeneric.subset_transl_of_mem C R' hXY hx₀
  have hsub := hmin R' ⟨x₀, hx₀, hX'⟩
  obtain ⟨h₀, hh₀, hγ⟩ := hXY hx₀
  simp only at hγ
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨h₀ + h, SpecialGeneric.specialSet_add_mem C R' hh₀ (hsub hh), ?_⟩
  simp only
  rw [← hγ]
  abel

/-- **`cor:anomalous`**, the frozen `anomalous`. -/
theorem anomalous_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (hV : IsIrred V) :
    IsZarClosed {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∧ v ∈ X ∧ 1 ≤ varDim X ∧
        ∃ (b : Fin G.n → C) (J : G.RelSys), X ⊆ transl b (J.specialSet C) ∧
          varDim V + (J.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} ∧
      ∃ Sig : Set G.RelSys, Sig.Finite ∧
        {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∧ v ∈ X ∧ 1 ≤ varDim X ∧
          ∃ (b : Fin G.n → C) (J : G.RelSys), X ⊆ transl b (J.specialSet C) ∧
            varDim V + (J.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} =
        ⋃ R ∈ Sig, {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∩ transl v (R.specialSet C) ∧
          v ∈ X ∧ 1 ≤ varDim X ∧ varDim V + (R.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} := by
  classical
  have hSub : Optimal.SubsetIffHyp.{u} G := fun _ _ _ _ R R' => specialSet_subset_iff_proof G R R'
  obtain ⟨δ, hδ⟩ := Anomalous.exists_cutOutDeg G hV.1
  obtain ⟨Sig, hSig, hSigW⟩ := Anomalous.optimal_deg G hP hT δ
  obtain ⟨dV, hdV⟩ := Optimal.varDim_irred_nat hV
  have hdimle : ∀ W : Set (Fin G.n → C), IsIrred W → ∃ d : ℕ, varDim W = d ∧ d ≤ G.n := by
    intro W hW
    obtain ⟨d, hd⟩ := Optimal.varDim_irred_nat hW
    refine ⟨d, hd, ?_⟩
    have := UAS.varDim_le_card W
    rw [hd, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this
  have hEq : {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∧ v ∈ X ∧ 1 ≤ varDim X ∧
        ∃ (b : Fin G.n → C) (J : G.RelSys), X ⊆ transl b (J.specialSet C) ∧
          varDim V + (J.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} =
      ⋃ R ∈ Sig, {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∩ transl v (R.specialSet C) ∧
        v ∈ X ∧ 1 ≤ varDim X ∧ varDim V + (R.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} := by
    ext v
    constructor
    · rintro ⟨X, hX, hXV, hvX, h1, b, J, hXJ, hlt⟩
      obtain ⟨dX, hdX, hdXn⟩ := hdimle X hX
      -- choose `W ⊇ X` minimizing the defect, then maximizing the dimension
      let Pm : ℕ → Prop := fun m => ∃ W : Set (Fin G.n → C), IsIrred W ∧ X ⊆ W ∧ W ⊆ V ∧
        ∃ d : ℕ, varDim W = d ∧ (G.closureDim C W + G.n - d) * (G.n + 1) + (G.n - d) = m
      have hPm : ∃ m, Pm m := ⟨_, X, hX, subset_rfl, hXV, dX, hdX, rfl⟩
      obtain ⟨W, hW, hXW, hWV, dW, hdW, hm⟩ := Nat.find_spec hPm
      have hdWn : dW ≤ G.n := by
        obtain ⟨d, hd, hdn⟩ := hdimle W hW
        rw [hdW] at hd
        have : dW = d := by exact_mod_cast hd
        omega
      have hmin : ∀ m, Pm m → Nat.find hPm ≤ m := fun m hm => Nat.find_min' hPm hm
      -- `W` is weakly optimal in `V`
      have hWopt : G.IsWeaklyOptimal C W V := by
        refine ⟨hW, hWV, fun W' hW' hWW' hW'V hne => ?_⟩
        obtain ⟨d', hd', hd'G.n⟩ := hdimle W' hW'
        have hlt' : dW < d' := by
          have := Anomalous.varDim_lt_of_ssubset hW hW' hWW' (Ne.symm hne)
          rw [hdW, hd'] at this
          exact_mod_cast this
        rw [hd', hdW]
        by_contra hcon
        have hcon' : G.closureDim C W' + dW ≤ G.closureDim C W + d' := by
          rw [not_lt] at hcon
          exact_mod_cast hcon
        have := hmin _ ⟨W', hW', hXW.trans hWW', hW'V, d', hd', rfl⟩
        rw [← hm] at this
        have hlex := Anomalous.lex_lt (N := G.n + 1)
          (show G.closureDim C W' + G.n - d' ≤ G.closureDim C W + G.n - dW by omega)
          (show G.n - d' < G.n - dW by omega)
        omega
      -- `J_W ∈ Σ`
      obtain ⟨RW, hRW, hRWx⟩ := special_closure_proof G W hW
      obtain ⟨R', hR'Sig, hR'eq⟩ := hSigW C V hδ hV W hWopt RW hRW hRWx
      have hset : R'.specialSet C = RW.specialSet C :=
        le_antisymm ((specialSet_subset_iff_proof G R' RW).2 hR'eq.le)
          ((specialSet_subset_iff_proof G RW R').2 hR'eq.ge)
      have hdimeq : R'.dim = RW.dim := by
        unfold RelSys.dim; rw [hR'eq]
      have hcW : G.closureDim C W = RW.dim := Optimal.closureDim_eq C hSub hRW
      -- defect inequalities
      have hcX : G.closureDim C X ≤ J.dim :=
        Nat.sInf_le ⟨J, rfl, v, hvX, SpecialGeneric.subset_transl_of_mem C J hXJ hvX⟩
      have hmX := hmin _ ⟨X, hX, subset_rfl, hXV, dX, hdX, rfl⟩
      rw [← hm] at hmX
      have hAW := Anomalous.le_of_lex_le (show G.n - dX < G.n + 1 by omega) hmX
      have h1' : 1 ≤ dX := by rw [hdX] at h1; exact_mod_cast h1
      have hlt'' : dV + J.dim < dX + G.n := by rw [hdV, hdX] at hlt; exact_mod_cast hlt
      have hdXW : dX ≤ dW := by
        have := varDim_mono (C := C) hXW
        rw [hdX, hdW] at this
        exact_mod_cast this
      refine Set.mem_biUnion hR'Sig ⟨W, hW, Set.subset_inter hWV ?_, hXW hvX, ?_, ?_⟩
      · rw [hset]; exact hRWx v (hXW hvX)
      · rw [hdW]; exact_mod_cast (show 1 ≤ dW by omega)
      · rw [hdV, hdW, hdimeq]
        exact_mod_cast (show dV + RW.dim < dW + G.n by omega)
    · intro hv
      obtain ⟨R, -, X, hX, hXsub, hvX, h1, hlt⟩ := Set.mem_iUnion₂.1 hv
      exact ⟨X, hX, fun x hx => (hXsub hx).1, hvX, h1, v, R, fun x hx => (hXsub hx).2, hlt⟩
  refine ⟨?_, Sig, hSig, hEq⟩
  rw [hEq]
  have hloc : ∀ R ∈ Sig, {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧
      X ⊆ V ∩ transl v (R.specialSet C) ∧ v ∈ X ∧ 1 ≤ varDim X ∧
        varDim V + (R.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} =
      Anomalous.locus V (R.specialSet C) (max 1 (dV + R.dim + 1 - G.n)) := by
    intro R _
    ext v
    constructor
    · rintro ⟨X, hX, hXsub, hvX, h1, hlt⟩
      obtain ⟨d, hd, -⟩ := hdimle X hX
      rw [hd] at h1 hlt
      rw [hdV] at hlt
      refine ⟨X, hX, hvX, fun x hx => (hXsub hx).1, fun x hx => (hXsub hx).2, ?_⟩
      rw [hd]
      exact_mod_cast (Anomalous.cond_iff.1 ⟨h1, hlt⟩)
    · rintro ⟨X, hX, hvX, hXV, hXH, hk⟩
      obtain ⟨d, hd, -⟩ := hdimle X hX
      rw [hd] at hk
      have hk' : max 1 (dV + R.dim + 1 - G.n) ≤ d := by exact_mod_cast hk
      obtain ⟨h1, hlt⟩ := Anomalous.cond_iff.2 hk'
      refine ⟨X, hX, Set.subset_inter hXV hXH, hvX, ?_, ?_⟩
      · rw [hd]; exact h1
      · rw [hd, hdV]; exact hlt
  have hU : (⋃ R ∈ Sig, {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧
      X ⊆ V ∩ transl v (R.specialSet C) ∧ v ∈ X ∧ 1 ≤ varDim X ∧
        varDim V + (R.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)}) =
      ⋃ R ∈ hSig.toFinset, Anomalous.locus V (R.specialSet C) (max 1 (dV + R.dim + 1 - G.n)) := by
    ext v
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
    refine exists_congr fun R => exists_congr fun hR => ?_
    rw [hloc R hR]
  rw [hU]
  exact Anomalous.isZarClosed_biUnion _ _ fun R _ =>
    Anomalous.isZarClosed_locus hV.1 ⟨R.specialIdeal C, rfl⟩ _

end Frozen

end

end WeakZilberPink
