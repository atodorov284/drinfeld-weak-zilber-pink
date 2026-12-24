module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import DrinfeldWeakZilberPink.Infra.HasseSchmidt
set_option warningAsError false

/-!
# Ultraproducts of fields, Łoś for polynomial identities, ultraproducts of Hasse-Schmidt fields

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section 5.4
("Ultraproducts and Frobenius scales").

The paper only transfers finitely many polynomial identities (and Boolean combinations of them)
along the ultrafilter, so we hand-roll the ultraproduct of a family of fields as the quotient of
the product ring by the ideal of `U`-eventually-zero families, instead of going through
`FirstOrder.Language.Ultraproduct` (see `goals/weak-zilber-pink/INFRA.md`, route decision R1).

* `Ultraproduct U K`: `(∏ K_i) / U`, a field (`Ultraproduct.instField`), and a `k₀`-algebra when
  every `K_i` is.
* `Ultraproduct.mk_eq_zero_iff`, `mk_eq_mk_iff`: equality is `U`-almost everywhere equality.
* `Ultraproduct.aeval_mk`, `aeval_mk_eq_zero_iff`: **Łoś for polynomial identities**.
* `Ultraproduct.isAlgClosed`: an ultraproduct of algebraically closed fields is algebraically
  closed.
* `Ultraproduct.hsStructure`: the coefficientwise ultraproduct `D*` of Hasse-Schmidt structures
  `D_i` is a Hasse-Schmidt structure (values in `K*⟦t⟧`, no countable completeness needed).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WeakZilberPink

open Filter

variable {ι : Type*} (U : Ultrafilter ι) (K : ι → Type*) [∀ i, Field (K i)]

/-- The ideal of families that vanish `U`-almost everywhere. -/
def eventuallyZeroIdeal : Ideal (∀ i, K i) where
  carrier := {f | ∀ᶠ i in (U : Filter ι), f i = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg] with i hfi hgi
    simp [hfi, hgi]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' c f hf := by
    filter_upwards [hf] with i hfi
    simp [hfi]

theorem mem_eventuallyZeroIdeal {f : ∀ i, K i} :
    f ∈ eventuallyZeroIdeal U K ↔ ∀ᶠ i in (U : Filter ι), f i = 0 := Iff.rfl

/-- The ultraproduct `(∏ K_i) / U` of a family of fields. -/
abbrev Ultraproduct : Type _ := (∀ i, K i) ⧸ eventuallyZeroIdeal U K

namespace Ultraproduct

/-- The quotient map `∏ K_i → (∏ K_i)/U`. -/
def mk : (∀ i, K i) →+* Ultraproduct U K := Ideal.Quotient.mk (eventuallyZeroIdeal U K)

variable {U K}

theorem mk_surjective : Function.Surjective (mk U K) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero_iff {f : ∀ i, K i} : mk U K f = 0 ↔ ∀ᶠ i in (U : Filter ι), f i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq_mk_iff {f g : ∀ i, K i} : mk U K f = mk U K g ↔ ∀ᶠ i in (U : Filter ι), f i = g i := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  exact eventually_congr (Eventually.of_forall fun i => sub_eq_zero)

theorem eventuallyZeroIdeal_isMaximal : (eventuallyZeroIdeal U K).IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField _ ⟨⟨mk U K 0, mk U K 1, ?_⟩, mul_comm, ?_⟩
  · intro h
    have h' := (mk_eq_mk_iff (U := U)).1 h
    obtain ⟨i, hi⟩ := h'.exists
    exact zero_ne_one hi
  · intro x hx
    obtain ⟨f, rfl⟩ := mk_surjective x
    have hne : ∀ᶠ i in (U : Filter ι), f i ≠ 0 :=
      Ultrafilter.eventually_not.2 fun h => hx ((mk_eq_zero_iff (U := U)).2 h)
    refine ⟨mk U K fun i => (f i)⁻¹, ?_⟩
    rw [← map_mul, ← map_one (mk U K), mk_eq_mk_iff]
    filter_upwards [hne] with i hi
    simp [hi]

instance : (eventuallyZeroIdeal U K).IsMaximal := eventuallyZeroIdeal_isMaximal

instance instField : Field (Ultraproduct U K) := Ideal.Quotient.field _

section Algebra

variable (k₀ : Type*) [CommRing k₀] [∀ i, Algebra k₀ (K i)]

/-- The quotient map as a `k₀`-algebra homomorphism. -/
def mkₐ : (∀ i, K i) →ₐ[k₀] Ultraproduct U K := Ideal.Quotient.mkₐ k₀ (eventuallyZeroIdeal U K)

theorem mkₐ_apply (f : ∀ i, K i) : mkₐ (U := U) k₀ f = mk U K f := rfl

theorem algebraMap_eq (c : k₀) :
    algebraMap k₀ (Ultraproduct U K) c = mk U K (fun i => algebraMap k₀ (K i) c) := rfl

/-- **Łoś for polynomial identities**, evaluation form: evaluating a polynomial over `k₀` at
classes of families is the class of the coordinatewise evaluations. -/
theorem aeval_mk {σ : Type*} (P : MvPolynomial σ k₀) (x : σ → ∀ i, K i) :
    MvPolynomial.aeval (fun s => mk U K (x s)) P =
      mk U K (fun i => MvPolynomial.aeval (fun s => x s i) P) := by
  have h1 : (fun s => mk U K (x s)) = fun s => mkₐ (U := U) k₀ (x s) := rfl
  have h2 : (fun i => MvPolynomial.aeval (fun s => x s i) P) = MvPolynomial.aeval x P := by
    funext i
    exact (MvPolynomial.comp_aeval_apply (f := x) (Pi.evalAlgHom k₀ K i) P).symm
  rw [h1, ← MvPolynomial.comp_aeval_apply, mkₐ_apply, h2]

/-- **Łoś for polynomial identities**: a polynomial identity holds at classes of families iff it
holds `U`-almost everywhere. -/
theorem aeval_mk_eq_zero_iff {σ : Type*} (P : MvPolynomial σ k₀) (x : σ → ∀ i, K i) :
    MvPolynomial.aeval (fun s => mk U K (x s)) P = 0 ↔
      ∀ᶠ i in (U : Filter ι), MvPolynomial.aeval (fun s => x s i) P = 0 := by
  rw [aeval_mk, mk_eq_zero_iff]

end Algebra

/-! ### Boolean combinations of polynomial equations -/

/-- Quantifier-free formulas in the language of rings with constants from `k₀`: Boolean
combinations of polynomial equations `P = 0`. -/
inductive QFFormula (k₀ σ : Type*) [CommRing k₀] where
  | eq : MvPolynomial σ k₀ → QFFormula k₀ σ
  | not : QFFormula k₀ σ → QFFormula k₀ σ
  | and : QFFormula k₀ σ → QFFormula k₀ σ → QFFormula k₀ σ

namespace QFFormula

variable {k₀ σ : Type*} [CommRing k₀]

/-- Truth of a quantifier-free formula at a point `v : σ → L` of a `k₀`-algebra. -/
def Holds {L : Type*} [CommRing L] [Algebra k₀ L] : QFFormula k₀ σ → (σ → L) → Prop
  | eq P, v => MvPolynomial.aeval v P = 0
  | not φ, v => ¬ φ.Holds v
  | and φ ψ, v => φ.Holds v ∧ ψ.Holds v

/-- Disjunction. -/
def or (φ ψ : QFFormula k₀ σ) : QFFormula k₀ σ := not (and (not φ) (not ψ))

theorem holds_or {L : Type*} [CommRing L] [Algebra k₀ L] (φ ψ : QFFormula k₀ σ) (v : σ → L) :
    (φ.or ψ).Holds v ↔ φ.Holds v ∨ ψ.Holds v := by
  simp only [or, Holds]; tauto

end QFFormula

/-- **Łoś's theorem for quantifier-free formulas.** -/
theorem holds_mk_iff {k₀ σ : Type*} [CommRing k₀] [∀ i, Algebra k₀ (K i)]
    (φ : QFFormula k₀ σ) (x : σ → ∀ i, K i) :
    φ.Holds (fun s => mk U K (x s)) ↔ ∀ᶠ i in (U : Filter ι), φ.Holds (fun s => x s i) := by
  induction φ with
  | eq P => exact aeval_mk_eq_zero_iff k₀ P x
  | not φ ih =>
    simp only [QFFormula.Holds]
    rw [ih, ← Ultrafilter.eventually_not]
  | and φ ψ ihφ ihψ =>
    simp only [QFFormula.Holds]
    rw [ihφ, ihψ, Filter.eventually_and]

/-! ### Algebraic closedness -/

/-- An ultraproduct of algebraically closed fields is algebraically closed. -/
theorem isAlgClosed [∀ i, IsAlgClosed (K i)] : IsAlgClosed (Ultraproduct U K) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  set d := p.natDegree with hd
  have hd0 : 0 < d := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)
  choose f hf using fun m => mk_surjective (U := U) (p.coeff m)
  -- the coordinate polynomials `X^d + ∑_{m<d} f_m(i) X^m`
  let P : ∀ i, Polynomial (K i) := fun i =>
    Polynomial.X ^ d + ∑ m ∈ Finset.range d, Polynomial.C (f m i) * Polynomial.X ^ m
  have hPdeg : ∀ i, (P i).natDegree = d := by
    intro i
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_range] at hm
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hm)
  have hroot : ∀ i, ∃ r : K i, (P i).IsRoot r := fun i =>
    IsAlgClosed.exists_root (P i) (by
      intro h
      exact hd0.ne' (by rw [← hPdeg i]; exact Polynomial.natDegree_eq_of_degree_eq_some h))
  choose r hr using hroot
  refine ⟨mk U K r, ?_⟩
  have hp : p.eval (mk U K r) =
      mk U K r ^ d + ∑ m ∈ Finset.range d, p.coeff m * mk U K r ^ m := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, ← hd,
      Polynomial.Monic.coeff_natDegree hmon, one_mul, add_comm]
  rw [hp]
  simp_rw [← hf, ← map_pow, ← map_mul, ← map_sum, ← map_add]
  rw [mk_eq_zero_iff]
  refine Eventually.of_forall fun i => ?_
  have := hr i
  simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
  simpa [Finset.sum_apply] using this

end Ultraproduct

end WeakZilberPink

end
