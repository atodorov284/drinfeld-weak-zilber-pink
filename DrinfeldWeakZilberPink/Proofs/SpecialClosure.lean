module

public import DrinfeldWeakZilberPink.Proofs.SpecialStructure
public import DrinfeldWeakZilberPink.Infra.VarDim

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `cor:closure`: the special closure `J_X` (task S5)

Task S5 of `goals/weak-zilber-pink/STATEMENTS.md` §4 (`opus-wz-s35`). `special_closure_proof` has
the exact type of the frozen `special_closure`. Proof: among the relation systems `R` with
`X ⊆ x₀ + H_R` for some `x₀ ∈ X` (nonempty: `H_{Lie G} = G`) choose one of least `dim L`. Since
`H_R` is a group, `X ⊆ x₀ + H_R` holds for every `x₀ ∈ X`. If also `X ⊆ x₀ + H_{R'}`, then
`X - x₀` is irreducible, contains `0` and lies in `H_R ∩ H_{R'}`, hence in `H_{L ∩ L'}`
(`subset_specialSet_interL`); minimality gives `dim (L ∩ L') = dim L`, so `L ⊆ L'` and
`H_R ⊆ H_{R'}` (`specialSet_mono`).

Depends on the open helpers `specialSet_add_mem`, `specialSet_lieAll`, `subset_specialSet_interL`
of `SpecialStructure.lean`.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace SpecialGeneric

variable {G : ProdModule Fq Kb}
variable (C : Type*) [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- `X ⊆ x₀ + H` for one `x₀ ∈ X` gives it for every `x₁ ∈ X`. -/
theorem subset_transl_of_mem (R : G.RelSys) {X : Set (Fin G.n → C)} {x₀ x₁ : Fin G.n → C}
    (h : X ⊆ transl x₀ (R.specialSet C)) (hx₁ : x₁ ∈ X) : X ⊆ transl x₁ (R.specialSet C) := by
  obtain ⟨h₁, hh₁, rfl⟩ := h hx₁
  intro y hy
  obtain ⟨h₂, hh₂, rfl⟩ := h hy
  refine ⟨h₂ + -h₁, specialSet_add_mem C R hh₂ (specialSet_neg_mem C R hh₁), ?_⟩
  simp only
  abel

theorem special_closure_aux (X : Set (Fin G.n → C)) (hX : IsIrred X) :
    ∃ R : G.RelSys, R.IsClosureOf C X ∧ ∀ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C) := by
  classical
  -- `X` is nonempty
  obtain ⟨a, ha⟩ : X.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hX.2.ne_top (by simp [MvPolynomial.vanishingIdeal_empty])
  let P : ℕ → Prop := fun d => ∃ R : G.RelSys, R.dim = d ∧ ∃ x₀ ∈ X,
    X ⊆ transl x₀ (R.specialSet C)
  have hP : ∃ d, P d := ⟨_, RelSys.lieAll, rfl, a, ha, by
    rw [specialSet_lieAll]
    intro y _
    exact ⟨y - a, Set.mem_univ _, by simp⟩⟩
  obtain ⟨R, hRd, x₀, hx₀, hR⟩ := Nat.find_spec hP
  have hall : ∀ x₁ ∈ X, X ⊆ transl x₁ (R.specialSet C) := fun x₁ hx₁ =>
    subset_transl_of_mem C R hR hx₁
  refine ⟨R, ⟨⟨x₀, hx₀, hR⟩, fun R' ⟨x₀', hx₀', hR'⟩ => ?_⟩, hall⟩
  have hR'' : X ⊆ transl x₀ (R'.specialSet C) := subset_transl_of_mem C R' hR' hx₀
  -- `Y = X - x₀`
  let Y : Set (Fin G.n → C) := transl (-x₀) X
  have hYprime : (MvPolynomial.vanishingIdeal C Y).IsPrime := by
    simp only [Y]
    rw [transl_eq_image_polyMap, vanishingIdeal_image_polyMap]
    have := hX.2
    exact Ideal.comap_isPrime _ _
  have hY0 : (0 : Fin G.n → C) ∈ Y := ⟨x₀, hx₀, by simp⟩
  have hYsub : Y ⊆ R.specialSet C ∩ R'.specialSet C := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h₁, hh₁, rfl⟩ := hR hy
    obtain ⟨h₂, hh₂, he⟩ := hR'' hy
    refine ⟨by simpa using hh₁, ?_⟩
    have : h₂ = h₁ := add_left_cancel he
    rw [this] at hh₂
    simpa using hh₂
  have hYI := subset_specialSet_interL C R R' Y hYprime hY0 hYsub
  have hXI : X ⊆ transl x₀ ((R.interL R').specialSet C) := by
    intro y hy
    refine ⟨-x₀ + y, hYI ⟨y, hy, rfl⟩, by simp⟩
  have hmin : R.dim ≤ (R.interL R').dim := by
    rw [hRd]
    exact Nat.find_min' hP ⟨_, rfl, x₀, hx₀, hXI⟩
  have hsub := (subspace_interL_sumL_general R R').1
  have hle : R.subspace Kb ≤ R'.subspace Kb := by
    have heq : (R.interL R').subspace Kb = R.subspace Kb :=
      Submodule.eq_of_le_of_finrank_le (hsub ▸ inf_le_left) hmin
    rw [hsub] at heq
    rw [← heq]
    exact inf_le_right
  exact specialSet_mono C hle

end SpecialGeneric

/-- **`cor:closure` (special closure)**, the frozen `special_closure`. -/
theorem special_closure_proof (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (X : Set (Fin G.n → C)) (hX : IsIrred X) :
    ∃ R : G.RelSys, R.IsClosureOf C X ∧ ∀ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C) :=
  SpecialGeneric.special_closure_aux C X hX

end

end WeakZilberPink
