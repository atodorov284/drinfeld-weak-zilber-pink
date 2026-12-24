module

public import DrinfeldWeakZilberPink.Proofs.Optimal
public import DrinfeldWeakZilberPink.Proofs.Intrinsic
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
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

/-!
# Dimension theorem inside a coset of a connected algebraic subgroup (task G2 of B1)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, helper G2 of task B1
(`WeakCIT.dim_le_component_inter_coset`). Let `J' ⊆ H` be connected algebraic subgroups of
`𝔾_a^σ` over an algebraically closed field `C`, `V' ⊆ x₀ + H` irreducible and `X` a component of
`V' ∩ (x₀ + J')`. Then `dim V' + dim J' ≤ dim X + dim H`.

## Proof

No regularity of `H` is needed. Put `P = V' × J' ⊆ C^{σ ⊕ σ}` (irreducible, `isIrred_prodPts`,
of dimension `≥ dim V' + dim J'`, `add_le_varDim_prodPts`) and `μ(v, j) = v - x₀ - j`, a map
`P → H` whose fibre over `0` is the graph of `x ↦ x - x₀` over `V' ∩ (x₀ + J')`.

* Parameters at `0` (`exists_params`): by the converse of Krull's height theorem in
  `C[H]` there are `f_1, …, f_d` with `d ≤ dim H` such that the only irreducible subset of
  `H ∩ V(f_1, …, f_d)` through `0` is `{0}`.
* Krull's height theorem and the dimension formula in `C[P]` (`varDim_le_component_add_card`): every
  component `W` of `P ∩ V(f_1 ∘ μ, …, f_d ∘ μ)` has `dim P ≤ dim W + d`.
* Take `W` through the graph `X̃` of `X`. The closure of `μ(W)` is irreducible, contains `0` and
  lies in `H ∩ V(f)`, so it is `{0}`: `W` lies in the graph over `V' ∩ (x₀ + J')`. The closure of
  the projection of `W` is irreducible, contains `X` and lies in `V' ∩ (x₀ + J')`, so it is `X`,
  and `dim W ≤ dim X`.
-/

namespace WeakZilberPink

open MvPolynomial

noncomputable section

namespace DimCoset

variable {C : Type*} [Field C]

/-! ## 1. Generalities -/

/-- The Zariski closure of a set with prime vanishing ideal is irreducible. -/
theorem isIrred_closure [IsAlgClosed C] {σ : Type*} [Finite σ] {X : Set (σ → C)}
    (h : (vanishingIdeal C X).IsPrime) : IsIrred (zeroLocus C (vanishingIdeal C X)) := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [vanishingIdeal_zeroLocus_eq_radical, h.radical]
  exact h

/-- The zero locus of a prime is irreducible. -/
theorem isIrred_zeroLocus_prime [IsAlgClosed C] {σ : Type*} [Finite σ]
    (K : Ideal (MvPolynomial σ C)) [hK : K.IsPrime] : IsIrred (zeroLocus C K) := by
  refine ⟨⟨K, rfl⟩, ?_⟩
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  exact hK

/-- The image of a set with prime vanishing ideal under a polynomial map has prime vanishing
ideal. -/
theorem isPrime_image_polyMap {σ τ : Type*} (P : τ → MvPolynomial σ C) {X : Set (σ → C)}
    (h : (vanishingIdeal C X).IsPrime) : (vanishingIdeal C (polyMap P '' X)).IsPrime := by
  rw [vanishingIdeal_image_polyMap]
  exact Ideal.comap_isPrime _ _

/-- A closed set containing `S` contains its closure. -/
theorem closure_subset {σ : Type*} [Finite σ] [IsAlgClosed C] {S Y : Set (σ → C)}
    (hY : IsZarClosed Y) (h : S ⊆ Y) : zeroLocus C (vanishingIdeal C S) ⊆ Y := by
  rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hY]
  exact zeroLocus_anti_mono (vanishingIdeal_anti_mono h)

/-! ## 2. Krull's height theorem with the dimension formula -/

/-- **Codimension of a component of a section by `|s|` equations.** For irreducible `P` and a
component `W` of `P ∩ V(s)`, `dim P ≤ dim W + |s|`. -/
theorem varDim_le_component_add_card [IsAlgClosed C] {τ : Type*} [Finite τ]
    {P W : Set (τ → C)} (hP : IsIrred P) (s : Finset (MvPolynomial τ C))
    (hW : IsComponentOf W (P ∩ zeroLocus C (Ideal.span (s : Set (MvPolynomial τ C))))) :
    varDim P ≤ varDim W + (s.card : WithBot ℕ∞) := by
  classical
  set I := vanishingIdeal C P with hIdef
  set J := vanishingIdeal C W with hJdef
  have : I.IsPrime := hP.2
  have : J.IsPrime := hW.1.2
  have hIJ : I ≤ J := vanishingIdeal_anti_mono (fun x hx => (hW.2.1 hx).1)
  have hsJ : ∀ f ∈ s, f ∈ J := by
    intro f hf
    rw [hJdef, mem_vanishingIdeal_iff]
    intro x hx
    exact (hW.2.1 hx).2 f (Ideal.subset_span hf)
  let mk := Ideal.Quotient.mk I
  let p : Ideal (MvPolynomial τ C ⧸ I) := J.map mk
  have hp : p.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIJ
  have hcomap : p.comap mk = J := by
    show (J.map mk).comap mk = J
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    refine sup_eq_left.2 ?_
    intro a ha
    exact hIJ (Ideal.Quotient.eq_zero_iff_mem.1 ha)
  have hmin : p ∈ (Ideal.span ((s.image mk : Finset _) : Set (MvPolynomial τ C ⧸ I))).minimalPrimes := by
    refine ⟨⟨hp, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      intro a ha
      rw [Finset.coe_image] at ha
      obtain ⟨f, hf, rfl⟩ := ha
      exact Ideal.mem_map_of_mem _ (hsJ f hf)
    · rintro q ⟨hq, hsq⟩ hqp
      let K := q.comap mk
      have : K.IsPrime := Ideal.comap_isPrime mk q
      have hKJ : K ≤ J := hcomap ▸ Ideal.comap_mono hqp
      have hIK : I ≤ K := fun a ha => by
        show mk a ∈ q
        rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
        exact q.zero_mem
      have hsK : ∀ f ∈ s, f ∈ K := fun f hf =>
        hsq (Ideal.subset_span (by rw [Finset.coe_image]; exact ⟨f, hf, rfl⟩))
      have hWK : W ⊆ zeroLocus C K := by
        rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hW.1.1]
        exact zeroLocus_anti_mono hKJ
      have hKsub : zeroLocus C K ⊆ P ∩ zeroLocus C (Ideal.span (s : Set (MvPolynomial τ C))) := by
        intro x hx
        refine ⟨?_, ?_⟩
        · rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hP.1]
          exact zeroLocus_anti_mono hIK hx
        · exact zeroLocus_anti_mono (Ideal.span_le.2 hsK) hx
      have heq := hW.2.2 _ (isIrred_zeroLocus_prime K) hWK hKsub
      have hJK : J = K := by
        rw [hJdef, ← heq, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
      have : p = q := by
        show J.map mk = q
        rw [hJK]
        exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
      exact this.le
  have hht : p.height ≤ (s.image mk).card :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcat := Ideal.height_add_ringKrullDim_quotient_of_finiteType C p
  have hquot : ringKrullDim ((MvPolynomial τ C ⧸ I) ⧸ p) = varDim W :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIJ)
  have hcard : (((s.image mk).card : ℕ) : ℕ∞) ≤ (s.card : ℕ∞) := by
    exact_mod_cast Finset.card_image_le
  change ringKrullDim (MvPolynomial τ C ⧸ I) ≤ _
  rw [← hcat, hquot, add_comm]
  gcongr
  exact_mod_cast hht.trans hcard

/-! ## 3. Products -/

/-- `V × J ⊆ C^{σ ⊕ σ}`. -/
def prodPts {σ : Type*} (V J : Set (σ → C)) : Set (σ ⊕ σ → C) :=
  {z | z ∘ Sum.inl ∈ V ∧ z ∘ Sum.inr ∈ J}

theorem elim_mem_prodPts {σ : Type*} {V J : Set (σ → C)} {v y : σ → C} (hv : v ∈ V)
    (hy : y ∈ J) : Sum.elim v y ∈ prodPts V J :=
  ⟨by simpa using hv, by simpa using hy⟩

theorem isZarClosed_prodPts {σ : Type*} {V J : Set (σ → C)} (hV : IsZarClosed V)
    (hJ : IsZarClosed J) : IsZarClosed (prodPts V J) := by
  obtain ⟨I₁, rfl⟩ := hV
  obtain ⟨I₂, rfl⟩ := hJ
  refine ⟨Ideal.span ((rename Sum.inl) '' (I₁ : Set (MvPolynomial σ C)) ∪
    (rename Sum.inr) '' (I₂ : Set (MvPolynomial σ C))), ?_⟩
  ext z
  rw [mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
    rintro g (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · rw [aeval_rename]
      exact (mem_zeroLocus_iff.1 h1) g hg
    · rw [aeval_rename]
      exact (mem_zeroLocus_iff.1 h2) g hg
  · intro h
    refine ⟨mem_zeroLocus_iff.2 fun g hg => ?_, mem_zeroLocus_iff.2 fun g hg => ?_⟩
    · have := h _ (Ideal.subset_span (Or.inl ⟨g, hg, rfl⟩))
      rwa [aeval_rename] at this
    · have := h _ (Ideal.subset_span (Or.inr ⟨g, hg, rfl⟩))
      rwa [aeval_rename] at this

/-- Fix the left coordinates at `v`. -/
def fixL {σ : Type*} (v : σ → C) : MvPolynomial (σ ⊕ σ) C →ₐ[C] MvPolynomial σ C :=
  aeval (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X)

/-- Fix the right coordinates at `y`. -/
def fixR {σ : Type*} (y : σ → C) : MvPolynomial (σ ⊕ σ) C →ₐ[C] MvPolynomial σ C :=
  aeval (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (y i)))

theorem eval_fixL {σ : Type*} (v y : σ → C) (f : MvPolynomial (σ ⊕ σ) C) :
    aeval y (fixL v f) = aeval (Sum.elim v y) f := by
  change eval y (aeval _ f) = eval (Sum.elim v y) f
  rw [eval_aeval_polyMap]
  have : polyMap (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X) y = Sum.elim v y := by
    funext i
    cases i <;> simp [polyMap]
  rw [this]

theorem eval_fixR {σ : Type*} (v y : σ → C) (f : MvPolynomial (σ ⊕ σ) C) :
    aeval v (fixR y f) = aeval (Sum.elim v y) f := by
  change eval v (aeval _ f) = eval (Sum.elim v y) f
  rw [eval_aeval_polyMap]
  have : polyMap (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (y i))) v = Sum.elim v y := by
    funext i
    cases i <;> simp [polyMap]
  rw [this]

theorem elim_comp {σ : Type*} (z : σ ⊕ σ → C) : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
  funext i
  cases i <;> rfl

/-- **`V × J` is irreducible.** -/
theorem isIrred_prodPts {σ : Type*} {V J : Set (σ → C)} (hV : IsIrred V) (hJ : IsIrred J)
    (hVne : V.Nonempty) (hJne : J.Nonempty) : IsIrred (prodPts V J) := by
  refine ⟨isZarClosed_prodPts hV.1 hJ.1, ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv⟩ := hVne
    obtain ⟨y, hy⟩ := hJne
    rw [Ideal.ne_top_iff_one]
    intro h
    have := (mem_vanishingIdeal_iff.1 h) _ (elim_mem_prodPts hv hy)
    simp at this
  · intro f g hfg
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    rw [mem_vanishingIdeal_iff] at hf hg
    push Not at hf hg
    obtain ⟨z₁, hz₁, hz₁f⟩ := hf
    obtain ⟨z₂, hz₂, hz₂g⟩ := hg
    have hprime := hV.2
    have hab : fixR (z₁ ∘ Sum.inr) f * fixR (z₂ ∘ Sum.inr) g ∈ vanishingIdeal C V := by
      rw [mem_vanishingIdeal_iff]
      intro v hv
      have hJp := hJ.2
      have hvJ : fixL v f * fixL v g ∈ vanishingIdeal C J := by
        rw [mem_vanishingIdeal_iff]
        intro y hy
        rw [map_mul, eval_fixL, eval_fixL, ← map_mul]
        exact (mem_vanishingIdeal_iff.1 hfg) _ (elim_mem_prodPts hv hy)
      rw [map_mul, eval_fixR, eval_fixR]
      rcases hJp.mem_or_mem hvJ with h | h
      · have := (mem_vanishingIdeal_iff.1 h) _ hz₁.2
        rw [← eval_fixL v (z₁ ∘ Sum.inr) f, this, zero_mul]
      · have := (mem_vanishingIdeal_iff.1 h) _ hz₂.2
        rw [← eval_fixL v (z₂ ∘ Sum.inr) g, this, mul_zero]
    rcases hprime.mem_or_mem hab with h | h
    · apply hz₁f
      have := (mem_vanishingIdeal_iff.1 h) _ hz₁.1
      rw [eval_fixR, elim_comp] at this
      exact this
    · apply hz₂g
      have := (mem_vanishingIdeal_iff.1 h) _ hz₂.1
      rw [eval_fixR, elim_comp] at this
      exact this

/-- Evaluation through `sumAlgEquiv`. -/
theorem eval_sumAlgEquiv {α β : Type*} (a : α → C) (b : β → C) (p : MvPolynomial (α ⊕ β) C) :
    eval a (map (eval b) (sumAlgEquiv C α β p)) = eval (Sum.elim a b) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_C_inl]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    cases i with
    | inl i => simp [sumAlgEquiv_X_inl]
    | inr i => simp [sumAlgEquiv_X_inr]

/-- **`dim (V × J) ≥ dim V + dim J`.** -/
theorem add_le_varDim_prodPts [IsAlgClosed C] {σ : Type*} [Fintype σ] {V J : Set (σ → C)}
    (hV : IsIrred V) (hJ : IsIrred J) (hVne : V.Nonempty) (hJne : J.Nonempty) :
    varDim V + varDim J ≤ varDim (prodPts V J) := by
  classical
  obtain ⟨a, ha⟩ := Optimal.varDim_irred_nat hV
  obtain ⟨b, hb⟩ := Optimal.varDim_irred_nat hJ
  obtain ⟨s, hs, hsV⟩ := Optimal.exists_indepOn (Z := V) (k := a) ha.ge
  obtain ⟨t, ht, htJ⟩ := Optimal.exists_indepOn (Z := J) (k := b) hb.ge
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
  have hind : Optimal.IndepOn (prodPts V J) u := by
    intro p hp
    let p₁ := rename e.symm p
    let p₂ := sumAlgEquiv C s t p₁
    have hval : ∀ v y : σ → C, eval (Sum.elim v y) (rename Subtype.val p) =
        eval (Sum.elim (fun i : s => v i) (fun i : t => y i)) p₁ := by
      intro v y
      rw [eval_rename, eval_rename]
      have : (Sum.elim v y ∘ Subtype.val : u → C) =
          (Sum.elim (fun i : s => v i) (fun i : t => y i)) ∘ e.symm := by
        funext i
        obtain ⟨j, rfl⟩ := e.surjective i
        rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
        cases j <;> rfl
      rw [this]
    have h2 : p₂ = 0 := by
      refine MvPolynomial.ext _ _ fun m => ?_
      rw [MvPolynomial.coeff_zero]
      apply htJ
      rw [mem_vanishingIdeal_iff]
      intro y hy
      change eval y (rename Subtype.val (p₂.coeff m)) = 0
      rw [eval_rename, ← coeff_map]
      have hr : map (eval (fun i : t => y i)) p₂ = 0 := by
        apply hsV
        rw [mem_vanishingIdeal_iff]
        intro v hv
        have := (mem_vanishingIdeal_iff.1 hp) _ (elim_mem_prodPts hv hy)
        change eval (Sum.elim v y) (rename Subtype.val p) = 0 at this
        change eval v (rename Subtype.val (map (eval (fun i : t => y i)) p₂)) = 0
        rw [eval_rename]
        change eval (fun i : s => v i) (map (eval (fun i : t => y i)) p₂) = 0
        rw [eval_sumAlgEquiv, ← hval]
        exact this
      rw [show (y ∘ Subtype.val : t → C) = fun i : t => y i from rfl, hr]
      rfl
    have h1 : p₁ = 0 := (sumAlgEquiv C s t).injective (by rw [map_zero]; exact h2)
    have : p = rename e p₁ := by
      simp only [p₁, rename_rename]
      simp
    rw [this, h1, map_zero]
  have hirr := isIrred_prodPts hV hJ hVne hJne
  have := Optimal.card_le_varDim_of_indepOn hirr hind
  rw [Finset.card_disjSum, hs, ht] at this
  rw [ha, hb]
  exact_mod_cast this


/-! ## 4. Parameters at `0` -/

/-- **Parameters at `0`.** For irreducible `H ∋ 0` there are `f_1, …, f_d`, `d ≤ dim H`, vanishing
at `0`, such that every irreducible subset of `H ∩ V(f_1, …, f_d)` through `0` is `{0}` (converse
of Krull's height theorem in `C[H]` at the maximal ideal of `0`). -/
theorem exists_params [IsAlgClosed C] {σ : Type*} [Finite σ] {H : Set (σ → C)} (hH : IsIrred H)
    (h0 : (0 : σ → C) ∈ H) :
    ∃ s : Finset (MvPolynomial σ C), (s.card : WithBot ℕ∞) ≤ varDim H ∧
      (∀ f ∈ s, eval (0 : σ → C) f = 0) ∧
      ∀ T : Set (σ → C), IsIrred T → (0 : σ → C) ∈ T → T ⊆ H →
        (∀ f ∈ s, ∀ x ∈ T, eval x f = 0) → T ⊆ {0} := by
  classical
  set I := vanishingIdeal C H with hIdef
  have hIp : I.IsPrime := hH.2
  let mk := Ideal.Quotient.mk I
  let M : Ideal (MvPolynomial σ C) := RingHom.ker (eval (0 : σ → C))
  have hIM : I ≤ M := fun f hf => (mem_vanishingIdeal_iff.1 hf) 0 h0
  have hMp : M.IsPrime := RingHom.ker_isPrime _
  let m := M.map mk
  have hmp : m.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIM
  have hcomap : ∀ K : Ideal (MvPolynomial σ C), I ≤ K → (K.map mk).comap mk = K := by
    intro K hK
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    refine sup_eq_left.2 ?_
    intro a ha
    exact hK (Ideal.Quotient.eq_zero_iff_mem.1 ha)
  obtain ⟨s', hs'min, hs'card⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing m
  let lift : (MvPolynomial σ C ⧸ I) → MvPolynomial σ C :=
    Function.surjInv Ideal.Quotient.mk_surjective
  have hlift : ∀ a, mk (lift a) = a := Function.surjInv_eq Ideal.Quotient.mk_surjective
  have hs'm : ∀ a ∈ s', a ∈ m := fun a ha => hs'min.1.2 (Ideal.subset_span ha)
  refine ⟨s'.image lift, ?_, ?_, ?_⟩
  · have h1 : ((s'.image lift).card : ℕ∞) ≤ s'.card := by exact_mod_cast Finset.card_image_le
    have h2 : (m.height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ C ⧸ I) :=
      Ideal.height_le_ringKrullDim_of_isPrime
    rw [← hs'card] at h2
    exact (by exact_mod_cast h1 : (((s'.image lift).card : ℕ∞) : WithBot ℕ∞) ≤ _).trans h2
  · intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨a, ha, rfl⟩ := hf
    have : lift a ∈ m.comap mk := by
      show mk (lift a) ∈ m
      rw [hlift]
      exact hs'm a ha
    rw [hcomap M hIM] at this
    exact this
  · intro T hT h0T hTH hTf
    set K := vanishingIdeal C T with hKdef
    have hKp : K.IsPrime := hT.2
    have hIK : I ≤ K := vanishingIdeal_anti_mono hTH
    have hKmp : (K.map mk).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIK
    have hKM : K ≤ M := fun f hf => (mem_vanishingIdeal_iff.1 hf) 0 h0T
    have hspan : Ideal.span (s' : Set (MvPolynomial σ C ⧸ I)) ≤ K.map mk := by
      rw [Ideal.span_le]
      intro a ha
      rw [← hlift a]
      refine Ideal.mem_map_of_mem _ ?_
      rw [hKdef, mem_vanishingIdeal_iff]
      intro x hx
      exact hTf _ (Finset.mem_image_of_mem _ ha) x hx
    have hle : m ≤ K.map mk := hs'min.2 ⟨hKmp, hspan⟩ (Ideal.map_mono hKM)
    have hMK : M ≤ K := by
      intro f hf
      have : f ∈ (K.map mk).comap mk := hle (Ideal.mem_map_of_mem _ hf)
      rwa [hcomap K hIK] at this
    intro x hx
    rw [Set.mem_singleton_iff]
    funext i
    have hXi : MvPolynomial.X i ∈ K := hMK (by simp [M])
    have := (mem_vanishingIdeal_iff.1 hXi) x hx
    simpa using this

/-! ## 5. Closedness and components -/

theorem isZarClosed_inter' {σ : Type*} {X Y : Set (σ → C)} (hX : IsZarClosed X)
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

theorem mem_transl_iff' {σ : Type*} (γ : σ → C) (X : Set (σ → C)) (y : σ → C) :
    y ∈ transl γ X ↔ y - γ ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨y - γ, h, by simp⟩

theorem isZarClosed_transl' {σ : Type*} (γ : σ → C) {X : Set (σ → C)} (hX : IsZarClosed X) :
    IsZarClosed (transl γ X) := by
  obtain ⟨I, rfl⟩ := hX
  let P : σ → MvPolynomial σ C := fun i => MvPolynomial.X i - MvPolynomial.C (γ i)
  refine ⟨I.map (aeval P), ?_⟩
  ext y
  rw [mem_transl_iff', mem_zeroLocus_iff, mem_zeroLocus_iff]
  have hP : polyMap P y = y - γ := by
    funext i
    simp [polyMap, P]
  constructor
  · intro h f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
    rintro _ ⟨g, hg, rfl⟩
    change eval y (aeval P g) = 0
    rw [eval_aeval_polyMap, hP]
    exact h g hg
  · intro h f hf
    have := h _ (Ideal.mem_map_of_mem _ hf)
    change eval y (aeval P f) = 0 at this
    rwa [eval_aeval_polyMap, hP] at this

/-- An irreducible subset of a closed set lies in an irreducible component (copy of
`WeakCIT.exists_component_superset`, which lives downstream). -/
theorem exists_component_superset' [IsAlgClosed C] {σ : Type*} [Finite σ] {X Y : Set (σ → C)}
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

theorem nonempty_of_irred {σ : Type*} {X : Set (σ → C)} (hX : IsIrred X) : X.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hX.2.ne_top vanishingIdeal_empty

/-! ## 6. The dimension theorem in a coset -/

/-- **(G2) Dimension theorem inside a coset of a connected algebraic subgroup.** Exact type of
`WeakCIT.dim_le_component_inter_coset`. -/
theorem dim_le_component_inter_coset_proof [IsAlgClosed C] {σ : Type*} [Fintype σ]
    {H J' V' X : Set (σ → C)} (x₀ : σ → C) (hH : IsConnAlgSubgroup H)
    (hJ' : IsConnAlgSubgroup J') (hJH : J' ⊆ H) (hV' : IsIrred V') (hV'H : V' ⊆ transl x₀ H)
    (hX : IsComponentOf X (V' ∩ transl x₀ J')) :
    varDim V' + varDim J' ≤ varDim X + varDim H := by
  classical
  have hHirr : IsIrred H := ⟨hH.1.closed, hH.2⟩
  have hJirr : IsIrred J' := ⟨hJ'.1.closed, hJ'.2⟩
  -- the product `P = V' × J'`
  set P := prodPts V' J' with hPdef
  have hPirr : IsIrred P :=
    isIrred_prodPts hV' hJirr (nonempty_of_irred hV') ⟨0, hJ'.1.zero_mem⟩
  have hPdim : varDim V' + varDim J' ≤ varDim P :=
    add_le_varDim_prodPts hV' hJirr (nonempty_of_irred hV') ⟨0, hJ'.1.zero_mem⟩
  -- the difference map `μ(v, j) = v - x₀ - j`
  let Mu : σ → MvPolynomial (σ ⊕ σ) C := fun i =>
    MvPolynomial.X (Sum.inl i) - MvPolynomial.C (x₀ i) - MvPolynomial.X (Sum.inr i)
  have hMu : ∀ z, polyMap Mu z = z ∘ Sum.inl - x₀ - z ∘ Sum.inr := by
    intro z
    funext i
    simp [polyMap, Mu]
  -- the graph map `x ↦ (x, x - x₀)` and the projection
  let Gr : σ ⊕ σ → MvPolynomial σ C :=
    Sum.elim MvPolynomial.X (fun i => MvPolynomial.X i - MvPolynomial.C (x₀ i))
  have hGr : ∀ x, polyMap Gr x = Sum.elim x (x - x₀) := by
    intro x
    funext i
    cases i <;> simp [polyMap, Gr]
  let Pr : σ → MvPolynomial (σ ⊕ σ) C := fun i => MvPolynomial.X (Sum.inl i)
  have hPr : ∀ z, polyMap Pr z = z ∘ Sum.inl := by
    intro z
    funext i
    simp [polyMap, Pr]
  have hGrsurj : Function.Surjective
      (aeval Gr : MvPolynomial (σ ⊕ σ) C →ₐ[C] MvPolynomial σ C) := by
    intro g
    refine ⟨rename Sum.inl g, ?_⟩
    rw [aeval_rename]
    have : (Gr ∘ Sum.inl : σ → MvPolynomial σ C) = MvPolynomial.X := rfl
    rw [this, aeval_X_left_apply]
  -- parameters of `H` at `0` and their pullbacks along `μ`
  obtain ⟨s, hscard, hs0, hspar⟩ := exists_params hHirr hH.1.zero_mem
  let sg : Finset (MvPolynomial (σ ⊕ σ) C) := s.image (fun f => aeval Mu f)
  have hsg : ∀ f ∈ s, ∀ z, aeval z (aeval Mu f) = eval (polyMap Mu z) f := by
    intro f _ z
    exact eval_aeval_polyMap Mu z f
  set Z := P ∩ zeroLocus C (Ideal.span (sg : Set (MvPolynomial (σ ⊕ σ) C))) with hZdef
  have hZclosed : IsZarClosed Z := isZarClosed_inter' hPirr.1 ⟨_, rfl⟩
  have hmemZ : ∀ z, z ∈ Z ↔ z ∈ P ∧ ∀ f ∈ s, eval (polyMap Mu z) f = 0 := by
    intro z
    rw [hZdef, Set.mem_inter_iff, mem_zeroLocus_iff]
    refine and_congr_right fun _ => ⟨fun h f hf => ?_, fun h g hg => ?_⟩
    · rw [← hsg f hf z]
      exact h _ (Ideal.subset_span (Finset.mem_image_of_mem _ hf))
    · refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hg
      intro g hg
      rw [Finset.coe_image] at hg
      obtain ⟨f, hf, rfl⟩ := hg
      rw [hsg f hf z]
      exact h f hf
  -- the graph of `X`
  set Xt := polyMap Gr '' X with hXtdef
  have hXtZ : Xt ⊆ Z := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hmemZ, hGr]
    have hxV := (hX.2.1 hx).1
    have hxJ := (mem_transl_iff' _ _ _).1 (hX.2.1 hx).2
    refine ⟨elim_mem_prodPts hxV hxJ, fun f hf => ?_⟩
    rw [hMu]
    have : (Sum.elim x (x - x₀)) ∘ Sum.inl - x₀ - (Sum.elim x (x - x₀)) ∘ Sum.inr = 0 := by
      funext i
      simp
    rw [this]
    exact hs0 f hf
  have hXtirr := isIrred_closure (isPrime_image_polyMap Gr hX.1.2)
  obtain ⟨W, hW, hXtW⟩ := exists_component_superset' hXtirr hZclosed
    (closure_subset hZclosed hXtZ)
  have hXtW' : Xt ⊆ W := (zeroLocus_vanishingIdeal_le Xt).trans hXtW
  have hcodim := varDim_le_component_add_card hPirr sg hW
  -- `μ` vanishes on `W`
  have hWZ : W ⊆ Z := hW.2.1
  have hmu0 : ∀ z ∈ W, polyMap Mu z = 0 := by
    have hT1irr := isIrred_closure (isPrime_image_polyMap Mu hW.1.2)
    obtain ⟨x, hx⟩ := nonempty_of_irred hX.1
    have h0 : (0 : σ → C) ∈ zeroLocus C (vanishingIdeal C (polyMap Mu '' W)) := by
      refine zeroLocus_vanishingIdeal_le _ ⟨polyMap Gr x, hXtW' ⟨x, hx, rfl⟩, ?_⟩
      rw [hMu, hGr]
      funext i
      simp
    have hsubH : polyMap Mu '' W ⊆ H := by
      rintro _ ⟨z, hz, rfl⟩
      have hzP := ((hmemZ z).1 (hWZ hz)).1
      rw [hMu]
      have h1 := (mem_transl_iff' _ _ _).1 (hV'H hzP.1)
      have h2 := hJH hzP.2
      have := hH.1.add_mem _ h1 _ (hH.1.neg_mem _ h2)
      simpa [sub_eq_add_neg] using this
    have hT1 := hspar _ hT1irr h0 (closure_subset hH.1.closed hsubH) (by
      intro f hf y hy
      have hfv : f ∈ vanishingIdeal C (polyMap Mu '' W) := by
        rw [mem_vanishingIdeal_iff]
        rintro _ ⟨z, hz, rfl⟩
        exact ((hmemZ z).1 (hWZ hz)).2 f hf
      exact (mem_zeroLocus_iff.1 hy) f hfv)
    intro z hz
    exact hT1 (zeroLocus_vanishingIdeal_le _ ⟨z, hz, rfl⟩)
  -- the projection of `W` is `X`
  have hYirr := isIrred_closure (isPrime_image_polyMap Pr hW.1.2)
  have hprojsub : polyMap Pr '' W ⊆ V' ∩ transl x₀ J' := by
    rintro _ ⟨z, hz, rfl⟩
    have hzP := ((hmemZ z).1 (hWZ hz)).1
    have hm := hmu0 z hz
    rw [hMu] at hm
    rw [hPr]
    refine ⟨hzP.1, (mem_transl_iff' _ _ _).2 ?_⟩
    have : z ∘ Sum.inl - x₀ = z ∘ Sum.inr := sub_eq_zero.1 hm
    rw [this]
    exact hzP.2
  have hYsub := closure_subset (isZarClosed_inter' hV'.1 (isZarClosed_transl' x₀ hJ'.1.closed))
    hprojsub
  have hXY : X ⊆ zeroLocus C (vanishingIdeal C (polyMap Pr '' W)) := by
    intro x hx
    refine zeroLocus_vanishingIdeal_le _ ⟨polyMap Gr x, hXtW' ⟨x, hx, rfl⟩, ?_⟩
    rw [hPr, hGr]
    rfl
  have hYX := hX.2.2 _ hYirr hXY hYsub
  -- `dim W ≤ dim X`
  have hWsub : W ⊆ polyMap Gr '' (polyMap Pr '' W) := by
    intro z hz
    refine ⟨polyMap Pr z, ⟨z, hz, rfl⟩, ?_⟩
    have hm := hmu0 z hz
    rw [hMu] at hm
    have : z ∘ Sum.inl - x₀ = z ∘ Sum.inr := sub_eq_zero.1 hm
    rw [hGr, hPr, this, elim_comp]
  have hWX : varDim W ≤ varDim X := by
    calc varDim W ≤ varDim (polyMap Gr '' (polyMap Pr '' W)) := varDim_mono hWsub
      _ = varDim (polyMap Pr '' W) := varDim_image_polyMap Gr hGrsurj _
      _ = varDim (zeroLocus C (vanishingIdeal C (polyMap Pr '' W))) := (varDim_closure _).symm
      _ = varDim X := by rw [hYX]
  have hcard : (sg.card : WithBot ℕ∞) ≤ varDim H :=
    (by exact_mod_cast Finset.card_image_le : (sg.card : WithBot ℕ∞) ≤ s.card).trans hscard
  calc varDim V' + varDim J' ≤ varDim P := hPdim
    _ ≤ varDim W + sg.card := hcodim
    _ ≤ varDim X + varDim H := add_le_add hWX hcard

end DimCoset

end

end WeakZilberPink
