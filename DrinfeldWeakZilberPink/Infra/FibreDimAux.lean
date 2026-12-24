module

public import Mathlib
public import DrinfeldWeakZilberPink.Infra.Ultraproduct
public import DrinfeldWeakZilberPink.Unified.Varieties.Hermann

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Fibre dimension, part 1: quantifier-free rank conditions (task I5, route R4)

Goal document `goals/weak-zilber-pink/INFRA.md`, route R4, and `STATEMENTS.md` §4 (I5).

This file contains the linear algebra that turns "a linear system with coefficients polynomial in
the parameters `c` has a solution of a certain shape" into a quantifier-free formula over the base
field, uniformly in the field of definition of `c`:

* `QFFormula` helpers: `qfTrue`, `qfFalse`, finite disjunctions and conjunctions.
* `rankGe_qf`, `rankLt_qf`: `r ≤ rank M(c)` and `rank A(c) < rank B(c)` are quantifier-free in `c`
  for matrices `M` with polynomial entries (via nonzero minors, lab lemma
  `DenisAxSchanuel.Var.exists_nonzero_maximal_minor`).
* `exists_ker_diff_iff`: a vector killed by a row-submatrix but not by the full matrix exists iff the
  rank drops.
* `coefMat`: the coefficient matrix of `h ↦ ∑ h_j F_j` on polynomials `h_j` with exponents `≤ B`,
  and `certificate_iff_ker`: "`∑ h_j F_j` is a nonzero polynomial in the variables `T`" is a kernel
  condition for `coefMat`.
-/

namespace WeakZilberPink.FibreDim

open MvPolynomial Matrix WeakZilberPink.Ultraproduct

noncomputable section

/-! ### 1. Quantifier-free formula helpers -/

section QF

variable {k₀ σ : Type*} [CommRing k₀]

/-- The formula `0 = 0`. -/
def qfTrue : QFFormula k₀ σ := .eq 0

/-- The formula `¬ 0 = 0`. -/
def qfFalse : QFFormula k₀ σ := .not qfTrue

/-- Finite disjunction of a list of formulas. -/
def bigOr : List (QFFormula k₀ σ) → QFFormula k₀ σ
  | [] => qfFalse
  | φ :: l => φ.or (bigOr l)

/-- Finite conjunction of a list of formulas. -/
def bigAnd : List (QFFormula k₀ σ) → QFFormula k₀ σ
  | [] => qfTrue
  | φ :: l => .and φ (bigAnd l)

variable {L : Type*} [CommRing L] [Algebra k₀ L]

theorem holds_qfTrue (v : σ → L) : (qfTrue : QFFormula k₀ σ).Holds v := by
  simp [qfTrue, QFFormula.Holds]

theorem holds_qfFalse (v : σ → L) : ¬ (qfFalse : QFFormula k₀ σ).Holds v := by
  simp [qfFalse, QFFormula.Holds, holds_qfTrue]

theorem holds_bigOr (l : List (QFFormula k₀ σ)) (v : σ → L) :
    (bigOr l).Holds v ↔ ∃ φ ∈ l, φ.Holds v := by
  induction l with
  | nil => simp [bigOr, holds_qfFalse]
  | cons φ l ih => simp [bigOr, QFFormula.holds_or, ih]

theorem holds_bigAnd (l : List (QFFormula k₀ σ)) (v : σ → L) :
    (bigAnd l).Holds v ↔ ∀ φ ∈ l, φ.Holds v := by
  induction l with
  | nil => simp [bigAnd, holds_qfTrue]
  | cons φ l ih => simp [bigAnd, QFFormula.Holds, ih]

/-- Disjunction over a finite type. -/
def finOr {α : Type*} [Fintype α] (f : α → QFFormula k₀ σ) : QFFormula k₀ σ :=
  bigOr (Finset.univ.toList.map f)

/-- Conjunction over a finite type. -/
def finAnd {α : Type*} [Fintype α] (f : α → QFFormula k₀ σ) : QFFormula k₀ σ :=
  bigAnd (Finset.univ.toList.map f)

theorem holds_finOr {α : Type*} [Fintype α] (f : α → QFFormula k₀ σ) (v : σ → L) :
    (finOr f).Holds v ↔ ∃ a, (f a).Holds v := by
  simp [finOr, holds_bigOr]

theorem holds_finAnd {α : Type*} [Fintype α] (f : α → QFFormula k₀ σ) (v : σ → L) :
    (finAnd f).Holds v ↔ ∀ a, (f a).Holds v := by
  simp [finAnd, holds_bigAnd]

end QF

/-! ### 2. Rank conditions are quantifier-free -/

section Rank

variable {k₀ σ : Type*} [Field k₀]

/-- `r ≤ rank M(c)` is quantifier-free in `c`, for a matrix `M` with polynomial entries. -/
theorem rankGe_qf {ρ κ : Type*} [Fintype ρ] [Fintype κ] (M : Matrix ρ κ (MvPolynomial σ k₀))
    (r : ℕ) : ∃ Φ : QFFormula k₀ σ, ∀ (L : Type*) [Field L] [Algebra k₀ L] (v : σ → L),
      Φ.Holds v ↔ r ≤ (M.map (aeval v)).rank := by
  classical
  let eρ := Fintype.equivFin ρ
  let eκ := Fintype.equivFin κ
  let M' : Matrix (Fin (Fintype.card ρ)) (Fin (Fintype.card κ)) (MvPolynomial σ k₀) :=
    M.submatrix eρ.symm eκ.symm
  let Idx := Σ r' : Fin (Fintype.card ρ + 1),
    (Fin r' ↪ Fin (Fintype.card ρ)) × (Fin r' ↪ Fin (Fintype.card κ))
  refine ⟨finOr (fun x : Idx => if r ≤ (x.1 : ℕ) then
    QFFormula.not (.eq (M'.submatrix x.2.1 x.2.2).det) else qfFalse), ?_⟩
  intro L _ _ v
  have hrk : (M.map (aeval v)).rank = (M'.map (aeval v)).rank := by
    simp only [M', ← Matrix.submatrix_map, Matrix.rank_submatrix]
  have hdetmap : ∀ {r' : ℕ} (R0 : Fin r' → Fin (Fintype.card ρ)) (C0 : Fin r' → Fin (Fintype.card κ)),
      aeval v (M'.submatrix R0 C0).det = ((M'.map (aeval v)).submatrix R0 C0).det := by
    intro r' R0 C0
    have := RingHom.map_det_submatrix (aeval v).toRingHom M' R0 C0
    exact this
  rw [holds_finOr, hrk]
  constructor
  · rintro ⟨⟨r', R0, C0⟩, hx⟩
    by_cases hr : r ≤ (r' : ℕ)
    · simp only [ite_eq_left_of_eq_true _ _ (eq_true hr), QFFormula.Holds] at hx
      rw [hdetmap] at hx
      calc r ≤ r' := hr
        _ = ((M'.map (aeval v)).submatrix R0 C0).rank := by
          rw [Matrix.rank_of_det_ne_zero hx, Fintype.card_fin]
        _ ≤ _ := Matrix.rank_submatrix_le _ _ _
    · simp only [ite_eq_right_of_eq_false _ _ (eq_false hr)] at hx
      exact absurd hx (holds_qfFalse _)
  · intro hr
    obtain ⟨R0, C0, hdet, -⟩ := DenisAxSchanuel.Var.exists_nonzero_maximal_minor (M'.map (aeval v))
    have hle : (M'.map (aeval v)).rank < Fintype.card ρ + 1 :=
      Nat.lt_succ_of_le (Matrix.rank_le_height _)
    refine ⟨⟨⟨_, hle⟩, R0, C0⟩, ?_⟩
    simp only [ite_eq_left_of_eq_true _ _ (eq_true hr), QFFormula.Holds]
    rw [hdetmap]
    exact hdet

/-- `rank A(c) < rank B(c)` is quantifier-free in `c`. -/
theorem rankLt_qf {ρ ρ' κ κ' : Type*} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    (A : Matrix ρ' κ' (MvPolynomial σ k₀)) (B : Matrix ρ κ (MvPolynomial σ k₀)) :
    ∃ Φ : QFFormula k₀ σ, ∀ (L : Type*) [Field L] [Algebra k₀ L] (v : σ → L),
      Φ.Holds v ↔ (A.map (aeval v)).rank < (B.map (aeval v)).rank := by
  classical
  choose ΦA hΦA using fun r : ℕ => rankGe_qf A r
  choose ΦB hΦB using fun r : ℕ => rankGe_qf B r
  refine ⟨finOr (fun r : Fin (Fintype.card ρ' + 1) =>
    QFFormula.and (ΦB ((r : ℕ) + 1)) (QFFormula.not (ΦA ((r : ℕ) + 1)))), ?_⟩
  intro L _ _ v
  rw [holds_finOr]
  constructor
  · rintro ⟨r, h1, h2⟩
    have hB := (hΦB _ L v).1 h1
    have hA : ¬ _ := fun h => h2 ((hΦA _ L v).2 h)
    omega
  · intro h
    have hle : (A.map (aeval v)).rank < Fintype.card ρ' + 1 :=
      Nat.lt_succ_of_le (Matrix.rank_le_card_height _)
    refine ⟨⟨_, hle⟩, (hΦB _ L v).2 (by simp only; omega), fun h' => ?_⟩
    have := (hΦA _ L v).1 h'
    simp only at this
    omega

end Rank

/-- A vector killed by a row-submatrix but not by the full matrix exists iff the rank drops. -/
theorem exists_ker_diff_iff {L : Type*} [Field L] {ρ ρ' κ : Type*} [Fintype ρ] [Fintype ρ']
    [Fintype κ] (M : Matrix ρ κ L) (rs : ρ' → ρ) :
    (∃ v : κ → L, M *ᵥ v ≠ 0 ∧ M.submatrix rs id *ᵥ v = 0) ↔
      (M.submatrix rs id).rank < M.rank := by
  classical
  have hsub : ∀ v, M.submatrix rs id *ᵥ v = fun i => (M *ᵥ v) (rs i) := by
    intro v; ext i; simp [Matrix.mulVec, dotProduct]
  have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker (M.submatrix rs id).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [hsub, hv]; rfl
  have rn1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have rn2 := LinearMap.finrank_range_add_finrank_ker (M.submatrix rs id).mulVecLin
  simp only [Matrix.rank]
  constructor
  · rintro ⟨v, hv1, hv2⟩
    have hlt : LinearMap.ker M.mulVecLin < LinearMap.ker (M.submatrix rs id).mulVecLin := by
      refine lt_of_le_of_ne hle fun h => hv1 ?_
      have : v ∈ LinearMap.ker (M.submatrix rs id).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv2
      rw [← h, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact this
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · intro h
    by_contra hcon
    push Not at hcon
    have hge : LinearMap.ker (M.submatrix rs id).mulVecLin ≤ LinearMap.ker M.mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      by_contra hne
      exact hcon v hne |> fun h' => h' hv
    have := Submodule.finrank_mono hge
    omega

/-! ### 3. The coefficient matrix of `h ↦ ∑ h_j F_j` -/

section CoefMat

/-- The monomial with exponent vector `β` (bounded exponents). -/
def expOf {N E : ℕ} (β : Fin N → Fin (E + 1)) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)

/-- Coefficient matrix: row `β` (exponents `≤ E`), column `(j, α)` (exponents `≤ B`), entry the
coefficient of `x^β` in `x^α F_j`. -/
def coefMat {R : Type*} [CommRing R] {N s : ℕ} (B E : ℕ) (F : Fin s → MvPolynomial (Fin N) R) :
    Matrix (Fin N → Fin (E + 1)) (Fin s × (Fin N → Fin (B + 1))) R :=
  fun β jα => (monomial (expOf jα.2) 1 * F jα.1).coeff (expOf β)

theorem coefMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N s : ℕ} (B E : ℕ)
    (F : Fin s → MvPolynomial (Fin N) R) :
    (coefMat B E F).map φ = coefMat B E (fun j => map φ (F j)) := by
  ext β jα
  simp only [coefMat, Matrix.map_apply]
  rw [← coeff_map, map_mul, map_monomial, map_one]

/-- Rows whose monomial involves a variable outside the range of `T`. -/
def OffRows {N E k : ℕ} (T : Fin k → Fin N) : Type :=
  {β : Fin N → Fin (E + 1) // ∃ i, i ∉ Set.range T ∧ (β i : ℕ) ≠ 0}

noncomputable instance {N E k : ℕ} (T : Fin k → Fin N) : Fintype (OffRows (E := E) T) := by
  classical
  unfold OffRows
  infer_instance

/-- All exponents of all monomials of `p` are at most `E`. -/
def ExpBd {N : ℕ} {R : Type*} [CommSemiring R] (E : ℕ) (p : MvPolynomial (Fin N) R) : Prop :=
  ∀ μ ∈ p.support, ∀ i, μ i ≤ E

theorem expOf_apply {N E : ℕ} (β : Fin N → Fin (E + 1)) (i : Fin N) : expOf β i = β i := by
  simp [expOf]

theorem expOf_injective {N E : ℕ} : Function.Injective (expOf (N := N) (E := E)) := by
  intro a b h
  funext i
  apply Fin.ext
  have := congrArg (fun f => f i) h
  simpa [expOf_apply] using this

theorem exists_expOf {N E : ℕ} {μ : Fin N →₀ ℕ} (h : ∀ i, μ i ≤ E) :
    ∃ β : Fin N → Fin (E + 1), expOf β = μ :=
  ⟨fun i => ⟨μ i, by have := h i; omega⟩, by ext i; simp [expOf_apply]⟩

theorem eq_zero_of_expBd {N E : ℕ} {R : Type*} [CommSemiring R] {p : MvPolynomial (Fin N) R}
    (hp : ExpBd E p) (h : ∀ β : Fin N → Fin (E + 1), p.coeff (expOf β) = 0) : p = 0 := by
  ext μ
  change p.coeff μ = 0
  by_contra hne
  have hμ : μ ∈ p.support := mem_support_iff.mpr hne
  obtain ⟨β, rfl⟩ := exists_expOf (hp μ hμ)
  exact hne (h β)

theorem expBd_mul {N B D : ℕ} {R : Type*} [CommSemiring R] {p q : MvPolynomial (Fin N) R}
    (hp : ExpBd B p) (hq : q.totalDegree ≤ D) : ExpBd (B + D) (p * q) := by
  classical
  intro μ hμ i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul p q hμ)
  have h1 := hp a ha i
  have h2 := (monomial_le_degreeOf i hb).trans ((degreeOf_le_totalDegree q i).trans hq)
  simp only [Finsupp.add_apply]
  omega

theorem expBd_sum {N E : ℕ} {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) (h : ∀ x ∈ s, ExpBd E (f x)) : ExpBd E (∑ x ∈ s, f x) := by
  classical
  intro μ hμ
  obtain ⟨x, hx, hμx⟩ := Finset.mem_biUnion.mp (support_sum hμ)
  exact h x hx μ hμx

/-- The polynomials `h_j = ∑_α v_{j,α} x^α` encoded by a vector `v`. -/
def polyOf {N s B : ℕ} {R : Type*} [CommSemiring R] (v : Fin s × (Fin N → Fin (B + 1)) → R)
    (j : Fin s) : MvPolynomial (Fin N) R :=
  ∑ α, monomial (expOf α) (v (j, α))

theorem polyOf_expBd {N s B : ℕ} {R : Type*} [CommSemiring R]
    (v : Fin s × (Fin N → Fin (B + 1)) → R) (j : Fin s) : ExpBd B (polyOf v j) := by
  refine expBd_sum _ _ fun α _ μ hμ i => ?_
  have := support_monomial_subset hμ
  rw [Finset.mem_singleton] at this
  subst this
  rw [expOf_apply]
  exact Nat.lt_succ_iff.mp (α i).2

theorem polyOf_coeff {N s B : ℕ} {R : Type*} [CommSemiring R] (h : Fin s → MvPolynomial (Fin N) R)
    (hb : ∀ j, ExpBd B (h j)) (j : Fin s) :
    polyOf (B := B) (fun jα => (h jα.1).coeff (expOf jα.2)) j = h j := by
  classical
  ext μ
  simp only [polyOf, coeff_sum, coeff_monomial]
  by_cases hμ : ∃ α : Fin N → Fin (B + 1), expOf α = μ
  · obtain ⟨α0, rfl⟩ := hμ
    rw [Finset.sum_eq_single α0]
    · simp
    · intro α _ hα
      exact if_neg (fun h' => hα (expOf_injective h'))
    · simp
  · rw [Finset.sum_eq_zero fun α _ => if_neg fun h' => hμ ⟨α, h'⟩]
    by_contra hne
    exact hμ (exists_expOf (hb j μ (mem_support_iff.mpr (Ne.symm hne))))

theorem mulVec_coefMat {R : Type*} [CommRing R] {N s : ℕ} (B E : ℕ)
    (F : Fin s → MvPolynomial (Fin N) R) (v : Fin s × (Fin N → Fin (B + 1)) → R)
    (β : Fin N → Fin (E + 1)) :
    (coefMat B E F *ᵥ v) β = (∑ j, polyOf v j * F j).coeff (expOf β) := by
  simp only [Matrix.mulVec, dotProduct, coefMat, polyOf, Finset.sum_mul, coeff_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show monomial (expOf α) (v (j, α)) = C (v (j, α)) * monomial (expOf α) 1 by
    rw [C_mul_monomial, mul_one], mul_assoc, coeff_C_mul, mul_comm]

/-- "`∑ h_j F_j` is a nonzero polynomial in the variables `T`, with all exponents of the `h_j` at
most `B`" is a kernel condition for `coefMat B (B + D) F`. -/
theorem certificate_iff_ker {L : Type*} [Field L] {N s k D : ℕ} (B : ℕ)
    (F : Fin s → MvPolynomial (Fin N) L) (hF : ∀ j, (F j).totalDegree ≤ D) (T : Fin k ↪ Fin N) :
    (∃ h : Fin s → MvPolynomial (Fin N) L, (∀ j, ∀ μ ∈ (h j).support, ∀ i, μ i ≤ B) ∧
        (∑ j, h j * F j) ≠ 0 ∧ (∑ j, h j * F j) ∈ Set.range (rename T)) ↔
      ∃ v, coefMat B (B + D) F *ᵥ v ≠ 0 ∧
        (coefMat B (B + D) F).submatrix (Subtype.val : OffRows (E := B + D) T → _) id *ᵥ v = 0 := by
  classical
  have hsubv : ∀ (v : Fin s × (Fin N → Fin (B + 1)) → L) (x : OffRows (E := B + D) T),
      ((coefMat B (B + D) F).submatrix (Subtype.val : OffRows (E := B + D) T → _) id *ᵥ v) x =
        (coefMat B (B + D) F *ᵥ v) x.1 := fun v x => rfl
  constructor
  · rintro ⟨h, hbd, hne, q, hq⟩
    set v : Fin s × (Fin N → Fin (B + 1)) → L := fun jα => (h jα.1).coeff (expOf jα.2) with hv
    have hpoly : ∀ j, polyOf v j = h j := polyOf_coeff h hbd
    have key : ∀ β, (coefMat B (B + D) F *ᵥ v) β = (∑ j, h j * F j).coeff (expOf β) := by
      intro β
      rw [mulVec_coefMat]
      simp only [hpoly]
    refine ⟨v, fun h0 => hne ?_, ?_⟩
    · refine eq_zero_of_expBd (E := B + D) (expBd_sum _ _ fun j _ => expBd_mul (hbd j) (hF j)) ?_
      intro β
      rw [← key, h0]
      rfl
    · funext x
      refine (hsubv v x).trans ?_
      show _ = (0 : L)
      rw [key, ← hq]
      obtain ⟨β, i, hi, hβ⟩ := x
      refine coeff_rename_eq_zero _ _ _ fun u hu => ?_
      exfalso
      apply hβ
      have := congrArg (fun f => f i) hu
      simp only [expOf_apply] at this
      rw [← this, Finsupp.mapDomain_of_notMem_range _ _ hi]
  · rintro ⟨v, hv1, hv2⟩
    have hbdG : ExpBd (B + D) (∑ j, polyOf v j * F j) :=
      expBd_sum _ _ fun j _ => expBd_mul (polyOf_expBd v j) (hF j)
    refine ⟨polyOf v, fun j => polyOf_expBd v j, fun h0 => hv1 ?_, ?_⟩
    · funext β
      rw [mulVec_coefMat, h0]
      rfl
    · refine exists_rename_eq_of_vars_subset_range _ T T.injective ?_
      intro i hi
      rw [Finset.mem_coe, mem_vars_iff_mem_support] at hi
      obtain ⟨d, hd, hid⟩ := hi
      by_contra hT
      obtain ⟨β, rfl⟩ := exists_expOf (hbdG d hd)
      have hβ : (β i : ℕ) ≠ 0 := by
        rw [← expOf_apply]
        exact Finsupp.mem_support_iff.mp hid
      have h0 := (hsubv v ⟨β, i, hT, hβ⟩).symm.trans (congrFun hv2 ⟨β, i, hT, hβ⟩)
      rw [mulVec_coefMat] at h0
      exact (mem_support_iff.mp hd) h0

end CoefMat

end

end WeakZilberPink.FibreDim
