module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Unified.Drinfeld.PhaseC

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# The formal criterion `lem:formal` (task S2)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Lemma `lem:formal`.
Frozen statement: `WeakZilberPink.formal_criterion` (`Statement.lean`), proved here as
`formal_criterion_proof`.

With the frozen definition of `H_L` (`RelSys.specialIdeal`: polynomials vanishing on `e_G(x)` for
every formal family with `ν(x) ∈ L`) the two directions are:

* **S2a (`⇐`)**: for `N = n` and `x = X` this is the definition. The general case reduces to it by
  the substitution `X ↦ x` (`MvPowerSeries.subst`), which commutes with additive series
  (`subst_addSubst`); the pulled back prime `𝔮` satisfies the relations because
  `C⟦X⟧ ⧸ 𝔮 ↪ C⟦Y⟧ ⧸ 𝔭`.
* **S2b (`⇒`)**: the relations themselves give polynomials in `specialIdeal`. For a relation
  `c ∈ R_λ`, clear denominators so that `c'_i = B c_i` are differentials of endomorphisms `b_i` of
  `ψ_λ`. Writing `π_i = Q_i ∘ Frob^{m_i} ∘ P_i` (normalization data), the polynomial
  `F_c(z) = ∑_i b_i(π_i(z_i))` satisfies the formal identity
  `F_c(e_G(y)) = e_{ψ_λ}(∑_i c'_i β_i y_i^{m_i}) = e_{ψ_λ}(ℓ_{c'}(y))`
  (`key_identity`: isogenies intertwine exponentials, `e_{φ^♮} = e_{φ'}^{(m)}`). Since
  `e_ψ(w) = w · unit`, `F_c ∈ specialIdeal`, and `F_c(e_G(x)) ∈ 𝔭` forces `ℓ_{c'}(x) ∈ 𝔭`.

This is the manuscript's `e_{G^♮}(L̂_0) = (Ĥ'_L)_0` in the only form needed here (the inclusion of
the germ of `H_L` in `e_G` of the germ of `S_L`), with explicit equations.
-/

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

namespace FormalCriterion

/-! ### Generic facts on additive series in power series rings -/

section Generic

variable {σ : Type*} {C : Type*} [Field C]

/-- Coefficients of total degree `≤ D` are determined modulo order `D + 1`. -/
theorem coeff_eq_of_le_order {f g : MvPowerSeries σ C} (α : σ →₀ ℕ)
    (h : ((α.degree + 1 : ℕ) : ℕ∞) ≤ (f - g).order) :
    MvPowerSeries.coeff α f = MvPowerSeries.coeff α g := by
  have : MvPowerSeries.coeff α (f - g) = 0 :=
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) h)
  rwa [map_sub, sub_eq_zero] at this

/-- `e(w) - ∑_{j ≤ D} c_j w^{Q^j}` has order `> D`. -/
theorem le_order_addSubst_sub (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C) {w : MvPowerSeries σ C}
    (hw : MvPowerSeries.constantCoeff w = 0) (D : ℕ) :
    ((D + 1 : ℕ) : ℕ∞) ≤ (DenisAxSchanuel.addSubst Q a w -
      ∑ j ∈ Finset.range (D + 1), MvPowerSeries.C (a j) * w ^ (Q ^ j)).order := by
  refine MvPowerSeries.nat_le_order fun d hd => ?_
  rw [map_sub, ← WeakZilberPink.addSubst_eq_das,
    WeakZilberPink.coeff_addSubst_eq_sum_range hQ a hw d (N := D + 1) (by omega)]
  simp [map_sum, MvPowerSeries.coeff_C_mul]

/-- Substitution commutes with additive series (I3-type fact). -/
theorem subst_addSubst {τ : Type*} [Finite σ] (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C)
    (x : σ → MvPowerSeries τ C) (hx : ∀ i, MvPowerSeries.constantCoeff (x i) = 0)
    {w : MvPowerSeries σ C} (hw : MvPowerSeries.constantCoeff w = 0) :
    MvPowerSeries.subst x (DenisAxSchanuel.addSubst Q a w) =
      DenisAxSchanuel.addSubst Q a (MvPowerSeries.subst x w) := by
  have ha : MvPowerSeries.HasSubst x := MvPowerSeries.hasSubst_of_constantCoeff_zero hx
  have hw' : MvPowerSeries.constantCoeff (MvPowerSeries.subst x w) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero ha hx hw
  ext α
  set D := α.degree
  set P := ∑ j ∈ Finset.range (D + 1), MvPowerSeries.C (a j) * w ^ (Q ^ j) with hP
  have h1 : MvPowerSeries.coeff α (MvPowerSeries.subst x (DenisAxSchanuel.addSubst Q a w)) =
      MvPowerSeries.coeff α (MvPowerSeries.subst x P) := by
    apply coeff_eq_of_le_order
    rw [← MvPowerSeries.subst_sub ha]
    refine le_trans ?_ (MvPowerSeries.le_order_subst ha _)
    have h1 : (1 : ℕ∞) ≤ ⨅ i, (x i).order :=
      le_iInf fun i => MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (hx i)
    calc ((D + 1 : ℕ) : ℕ∞) = 1 * ((D + 1 : ℕ) : ℕ∞) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' h1 (le_order_addSubst_sub Q hQ a hw D)
  have h2 : MvPowerSeries.subst x P =
      ∑ j ∈ Finset.range (D + 1), MvPowerSeries.C (a j) * (MvPowerSeries.subst x w) ^ (Q ^ j) := by
    rw [hP, ← MvPowerSeries.coe_substAlgHom ha]
    simp only [map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C]
  rw [h1, h2, ← WeakZilberPink.addSubst_eq_das,
    WeakZilberPink.coeff_addSubst_eq_sum_range hQ a hw' α le_rfl]
  simp only [map_sum, MvPowerSeries.coeff_C_mul]
  rfl

/-- Frobenius commutes with additive series: `e(w)^{p^k} = e^{(p^k)}(w^{p^k})`. -/
theorem addSubst_pow_char (Q : ℕ) (hQ : 2 ≤ Q) (p : ℕ) [Fact p.Prime] [CharP C p] (k : ℕ)
    (a : ℕ → C) {w : MvPowerSeries σ C} (hw : MvPowerSeries.constantCoeff w = 0) :
    (DenisAxSchanuel.addSubst Q a w) ^ (p ^ k) =
      DenisAxSchanuel.addSubst Q (fun j => a j ^ (p ^ k)) (w ^ (p ^ k)) := by
  have : CharP (MvPowerSeries σ C) p :=
    charP_of_injective_algebraMap (R := C) MvPowerSeries.C_injective p
  have hwp : MvPowerSeries.constantCoeff (w ^ (p ^ k)) = 0 := by
    rw [map_pow, hw, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  ext α
  set D := α.degree
  set P := ∑ j ∈ Finset.range (D + 1), MvPowerSeries.C (a j) * w ^ (Q ^ j) with hP
  have h1 : MvPowerSeries.coeff α ((DenisAxSchanuel.addSubst Q a w) ^ (p ^ k)) =
      MvPowerSeries.coeff α (P ^ (p ^ k)) := by
    apply coeff_eq_of_le_order
    obtain ⟨Y, hY⟩ := sub_dvd_pow_sub_pow (DenisAxSchanuel.addSubst Q a w) P (p ^ k)
    rw [hY]
    exact le_trans (le_trans (le_order_addSubst_sub Q hQ a hw D) le_self_add)
      MvPowerSeries.le_order_mul
  have h2 : P ^ (p ^ k) = ∑ j ∈ Finset.range (D + 1),
      MvPowerSeries.C (a j ^ (p ^ k)) * (w ^ (p ^ k)) ^ (Q ^ j) := by
    rw [hP, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm (Q ^ j)]
  rw [h1, h2, ← WeakZilberPink.addSubst_eq_das,
    WeakZilberPink.coeff_addSubst_eq_sum_range hQ _ hwp α le_rfl]
  simp only [map_sum, MvPowerSeries.coeff_C_mul]
  rfl

/-- `e(w) = w · u` with `u(0) = c_0`. -/
theorem addSubst_eq_mul (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C) {w : MvPowerSeries σ C}
    (hw : MvPowerSeries.constantCoeff w = 0) :
    ∃ u : MvPowerSeries σ C, MvPowerSeries.constantCoeff u = a 0 ∧
      DenisAxSchanuel.addSubst Q a w = w * u := by
  let u : MvPowerSeries σ C := fun μ =>
    ∑ m ∈ Finset.range (μ.degree + 1), a m * MvPowerSeries.coeff μ (w ^ (Q ^ m - 1))
  refine ⟨u, ?_, ?_⟩
  · show u 0 = a 0
    have h0 : (0 : σ →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
    simp [u, h0]
  ext μ
  set D := μ.degree
  set U := ∑ m ∈ Finset.range (D + 1), MvPowerSeries.C (a m) * w ^ (Q ^ m - 1) with hUdef
  have hU : ∀ d : σ →₀ ℕ, d.degree < D + 1 →
      MvPowerSeries.coeff d u = MvPowerSeries.coeff d U := by
    intro d hd
    show u d = _
    simp only [u, U, map_sum, MvPowerSeries.coeff_C_mul]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    have hlt : d.degree < Q ^ m - 1 := by
      have h2 : m < 2 ^ m := Nat.lt_two_pow_self
      have h3 : 2 ^ m ≤ Q ^ m := Nat.pow_le_pow_left hQ m
      omega
    rw [WeakZilberPink.coeff_pow_eq_zero_of_degree_lt hw _ d hlt, mul_zero]
  have h1 : MvPowerSeries.coeff μ (w * u) = MvPowerSeries.coeff μ (w * U) := by
    apply coeff_eq_of_le_order
    rw [← mul_sub]
    refine le_trans ?_ (le_trans le_add_self MvPowerSeries.le_order_mul)
    exact MvPowerSeries.nat_le_order fun d hd => by rw [map_sub, hU d hd, sub_self]
  have h2 : w * U = ∑ m ∈ Finset.range (D + 1), MvPowerSeries.C (a m) * w ^ (Q ^ m) := by
    rw [hUdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : 1 ≤ Q ^ m := Nat.one_le_pow _ _ (by omega)
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel this]
  rw [h1, h2, ← WeakZilberPink.addSubst_eq_das,
    WeakZilberPink.coeff_addSubst_eq_sum_range hQ a hw μ le_rfl]
  simp only [map_sum, MvPowerSeries.coeff_C_mul]
  rfl

/-- `w ∣ e(w)`, hence `e(w) ∈ I` for `w ∈ I`. -/
theorem addSubst_mem_of_mem (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C) {w : MvPowerSeries σ C}
    (hw : MvPowerSeries.constantCoeff w = 0) (I : Ideal (MvPowerSeries σ C)) (h : w ∈ I) :
    DenisAxSchanuel.addSubst Q a w ∈ I := by
  obtain ⟨u, -, hu⟩ := addSubst_eq_mul Q hQ a hw
  rw [hu]; exact I.mul_mem_right u h

/-- `e(w) ∈ I` with `c_0 ≠ 0` forces `w ∈ I`. -/
theorem mem_of_addSubst_mem' (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C) (ha : a 0 ≠ 0)
    {w : MvPowerSeries σ C} (hw : MvPowerSeries.constantCoeff w = 0)
    (I : Ideal (MvPowerSeries σ C)) (h : DenisAxSchanuel.addSubst Q a w ∈ I) : w ∈ I := by
  obtain ⟨u, hu0, hu⟩ := addSubst_eq_mul Q hQ a hw
  have hunit : IsUnit u := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hu0]; exact isUnit_iff_ne_zero.2 ha
  rw [hu] at h
  exact (Ideal.mul_unit_mem_iff_mem I hunit).1 h

end Generic

/-! ### Additive polynomials with coefficients in `Kb` -/

section AddPoly

variable {Kb : Type*} [Field Kb] (C : Type*) [Field C] [Algebra Kb C]

/-- `∑_{j ≤ B} b_j z^{Q^j}` in a `C`-algebra `A`, for coefficients `b_j ∈ Kb`. -/
def apE (A : Type*) [CommRing A] [Algebra C A] (Q : ℕ) (b : ℕ → Kb) (B : ℕ) (z : A) : A :=
  ∑ j ∈ Finset.range (B + 1), algebraMap C A (algebraMap Kb C (b j)) * z ^ (Q ^ j)

theorem apE_map {A A' : Type*} [CommRing A] [Algebra C A] [CommRing A'] [Algebra C A']
    (h : A →ₐ[C] A') (Q : ℕ) (b : ℕ → Kb) (B : ℕ) (z : A) :
    h (apE C A Q b B z) = apE C A' Q b B (h z) := by
  simp [apE, map_sum, map_mul, map_pow, AlgHom.commutes]

end AddPoly

/-! ### Isogenies intertwine exponentials, formally -/

section Morph

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable {C : Type*} [Field C] [Algebra Kb C]

/-- The coefficients of `e_χ` in `C`. -/
abbrev eC (χ : DrinfeldData Fq Kb) : ℕ → C := fun j => algebraMap Kb C (χ.expCoeff j)

/-- `b(e_χ(g)) = e_ψ(db · g)` formally, for a morphism `b : χ → ψ`. -/
theorem apE_addSubst_morph {N : ℕ} {χ ψ : DrinfeldData Fq Kb} {b : ℕ → Kb}
    (hb : IsMorphG χ ψ b) {B : ℕ} (hB : ∀ i, B < i → b i = 0) {g : MvPowerSeries (Fin N) C}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    apE C (MvPowerSeries (Fin N) C) (Fintype.card Fq) b B
        (DenisAxSchanuel.addSubst (Fintype.card Fq) (eC χ) g) =
      DenisAxSchanuel.addSubst (Fintype.card Fq) (eC ψ)
        (MvPowerSeries.C (algebraMap Kb C (b 0)) * g) := by
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  have he := IsMorphG.addCompG_expCoeff hb
  rw [addSubst_smul_arg]
  have hfun : (fun m => eC (C := C) ψ m * (algebraMap Kb C (b 0)) ^ (Fintype.card Fq ^ m)) =
      addCompG (Fintype.card Fq) (fun i => algebraMap Kb C (b i)) (eC χ) := by
    funext m
    rw [addCompG_map_hom, he]
    simp [eC, map_mul, map_pow]
  rw [hfun, addSubst_addCompG (Fq := Fq) (A := B) (fun i hi => by simp [hB i hi]) hg]
  simp [apE, MvPowerSeries.algebraMap_apply]

/-- `e_{φ^♮}(g^m) = e_{φ'}(g)^m` formally, `m` a power of `p`. -/
theorem addSubst_nat {N : ℕ} {φ : DrinfeldData Fq Kb} (Nd : NormData φ) {k : ℕ}
    (hm : Nd.m = ringChar Fq ^ k) {g : MvPowerSeries (Fin N) C}
    (hg : MvPowerSeries.constantCoeff g = 0) :
    (DenisAxSchanuel.addSubst (Fintype.card Fq) (eC Nd.φ') g) ^ Nd.m =
      DenisAxSchanuel.addSubst (Fintype.card Fq) (eC Nd.φnat) (g ^ Nd.m) := by
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  have hq : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  have : CharP C (ringChar Fq) := charP_ringChar_G (Fq := Fq)
  have hid : ∀ j, eC (C := C) Nd.φnat j = (eC (C := C) Nd.φ' j) ^ (ringChar Fq ^ k) := by
    intro j
    simp only [eC]
    rw [midentity_expCoeff_of_pow Nd hm j, map_pow, hm]
  rw [hm, addSubst_pow_char _ hq (ringChar Fq) k _ hg]
  congr 1
  funext j
  exact (hid j).symm

end Morph

/-! ### The product module -/

section Prod

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem form_apply {A : Type*} [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    G.form A lam c v = ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) * v i.1 := by
  simp [form, LinearMap.sum_apply, Algebra.smul_def]

theorem mem_subspace_iff (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A]
    (v : Fin G.n → A) : v ∈ R.subspace A ↔ ∀ lam, ∀ c ∈ R.R lam, G.form A lam c v = 0 := by
  simp [RelSys.subspace, Submodule.mem_iInf]

/-- Ring maps compatible with `Kb` commute with `ℓ_c ∘ ν`. -/
theorem map_form_nu {A A' : Type*} [CommRing A] [Algebra Kb A] [CommRing A'] [Algebra Kb A']
    (h : A →+* A') (hh : ∀ k : Kb, h (algebraMap Kb A k) = algebraMap Kb A' k)
    (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (x : Fin G.n → A) :
    h (G.form A lam c (G.nu x)) = G.form A' lam c (G.nu (fun i => h (x i))) := by
  simp [form_apply, nu, map_sum, map_mul, map_pow, hh]

/-- `m_i` is a power of `p` (`Kb` algebraically closed, so `E_{φ_i}/k` is finite). -/
theorem m_eq_pow [IsAlgClosed Kb] (i : Fin G.n) : ∃ k, G.m i = ringChar Fq ^ k := by
  obtain ⟨k, hk⟩ := finInsepDegree_eq_ringChar_pow (endField (G.φ i))
    (endField_finiteDimensional_rel (G.φ i) (G.s_eq i))
  exact ⟨k, (G.N i).m_eq.trans hk⟩

/-- Common denominators: finitely many elements of `E_ψ` become endomorphism differentials after
multiplication by one nonzero endomorphism differential. -/
theorem exists_common_denom {ψ : DrinfeldData Fq Kb} (hs : ψ.s = 1) {ι : Type*} [Fintype ι]
    (c : ι → endField ψ) :
    ∃ B ∈ endDiffs ψ, B ≠ 0 ∧ ∀ i, B * (c i : Kb) ∈ endDiffs ψ := by
  classical
  suffices h : ∀ s : Finset ι, ∃ B ∈ endDiffs ψ, B ≠ 0 ∧ ∀ i ∈ s, B * (c i : Kb) ∈ endDiffs ψ by
    obtain ⟨B, hB, hB0, h⟩ := h Finset.univ
    exact ⟨B, hB, hB0, fun i => h i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, ⟨addIdG, (isMorphG_id ψ hs).1, by simp [addIdG]⟩, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨B, hB, hB0, h⟩ := ih
    obtain ⟨d, hd, b, hb, hb0, hc⟩ := endField_le_endFrac hs (c a).2
    refine ⟨B * b, endDiffs_mul hB hb, mul_ne_zero hB0 hb0, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [hc]
      have : B * b * (d / b) = B * d := by field_simp
      rw [this]
      exact endDiffs_mul hB hd
    · rw [mul_right_comm]
      exact endDiffs_mul (h i hi) hb

theorem m_ne_zero' [IsAlgClosed Kb] (i : Fin G.n) : G.m i ≠ 0 := by
  obtain ⟨k, hk⟩ := m_eq_pow G i
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  rw [hk]; exact pow_ne_zero _ hp.ne_zero

theorem Q0_eq (i : Fin G.n) : (G.φ i).Q0 = Fintype.card Fq := by
  simp [DrinfeldData.Q0, G.s_eq i]

variable (C : Type*) [Field C] [Algebra Kb C]

/-- `e_G(X)_i = e_{φ_i}(X_i)`: `expSubst` at a variable is `expSeries`. -/
theorem expSubst_X (i : Fin G.n) :
    G.expSubst C i (MvPowerSeries.X i) = G.expSeries C i := by
  have hq : 2 ≤ (G.φ i).Q0 := by
    rw [Q0_eq]; have := Fintype.one_lt_card (α := Fq); omega
  exact addSubst_X_eq_addX _ hq _ i

theorem expSubst_eq (i : Fin G.n) {N : ℕ} (y : MvPowerSeries (Fin N) C) :
    G.expSubst C i y = DenisAxSchanuel.addSubst (Fintype.card Fq) (eC (G.φ i)) y := by
  rw [expSubst, Q0_eq]; rfl

omit [Algebra Kb C] in
/-- Evaluation in a quotient is the image of the evaluation in the power series ring. -/
theorem eval₂_mk {N : ℕ} (I : Ideal (MvPowerSeries (Fin N) C)) (e : Fin G.n → MvPowerSeries (Fin N) C)
    (F : MvPolynomial (Fin G.n) C) :
    MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin N) C ⧸ I))
        (fun j => Ideal.Quotient.mk I (e j)) F =
      Ideal.Quotient.mk I (MvPolynomial.aeval e F) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

theorem mk_C_algebraMap {N : ℕ} (I : Ideal (MvPowerSeries (Fin N) C)) (k : Kb) :
    Ideal.Quotient.mk I (MvPowerSeries.C (algebraMap Kb C k)) =
      algebraMap Kb (MvPowerSeries (Fin N) C ⧸ I) k := by
  rw [← Ideal.Quotient.mk_algebraMap, MvPowerSeries.algebraMap_apply]

/-- The image in `S = C⟦Y⟧ ⧸ I` of `ℓ_c(y) = ∑ c_i β_i y_i^{m_i}` is `ℓ_c(ν(y mod I))`. -/
theorem mk_ell {N : ℕ} (I : Ideal (MvPowerSeries (Fin N) C)) (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) (y : Fin G.n → MvPowerSeries (Fin N) C) :
    Ideal.Quotient.mk I (∑ i : G.Idx lam,
        MvPowerSeries.C (algebraMap Kb C ((c i : Kb) * G.β i.1)) * y i.1 ^ G.m i.1) =
      G.form (MvPowerSeries (Fin N) C ⧸ I) lam c (G.nu (fun j => Ideal.Quotient.mk I (y j))) := by
  rw [form_apply]
  simp only [map_sum, map_mul, map_pow, nu]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mk_C_algebraMap C I, mk_C_algebraMap C I, mul_assoc]

/-- **Key identity (S2b).** For a relation `c'` with entries endomorphism differentials of `ψ_λ`
there is a polynomial `F` over `C` (coefficients in `Kb`) with
`F(e_G(y)) = e_{ψ_λ}(∑_i c'_i β_i y_i^{m_i})` for every `y` without constant term. -/
theorem exists_relation_poly [IsAlgClosed Kb] (lam : Fin G.cd.ℓ) (c' : G.Idx lam → Kb)
    (hc' : ∀ i, c' i ∈ endDiffs (G.cd.ψ lam)) :
    ∃ F : MvPolynomial (Fin G.n) C, ∀ {N : ℕ} (y : Fin G.n → MvPowerSeries (Fin N) C),
      (∀ i, MvPowerSeries.constantCoeff (y i) = 0) →
      MvPolynomial.aeval (fun j => G.expSubst C j (y j)) F =
        DenisAxSchanuel.addSubst (Fintype.card Fq) (eC (G.cd.ψ lam))
          (∑ i : G.Idx lam, MvPowerSeries.C (algebraMap Kb C (c' i * G.β i.1)) * y i.1 ^ G.m i.1) := by
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  choose bb hbb hbb0 using hc'
  choose Bb hBb using fun i => (hbb i).2.2.1
  have hQm : ∀ i : G.Idx lam, IsMorphG (G.N i.1).φnat (G.cd.ψ lam) (G.cd.iso i.1) := by
    intro i
    have h := G.cd.iso_morph i.1
    rwa [i.2] at h
  choose BQ hBQ using fun i : G.Idx lam => (hQm i).2.2.1
  choose BP hBP using fun i : Fin G.n => (G.N i).P_morph.2.2.1
  choose km hkm using m_eq_pow G
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  let A := MvPolynomial (Fin G.n) C
  refine ⟨∑ i : G.Idx lam, apE C A (Fintype.card Fq) (bb i) (Bb i)
    (apE C A (Fintype.card Fq) (G.cd.iso i.1) (BQ i)
      ((apE C A (Fintype.card Fq) (G.N i.1).P (BP i.1) (MvPolynomial.X i.1)) ^ G.m i.1)), ?_⟩
  intro N y hy
  rw [map_sum, addSubst_sum_arg]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm0 : G.m i.1 ≠ 0 := by rw [hkm]; exact pow_ne_zero _ hp.ne_zero
  have hy0 : MvPowerSeries.constantCoeff (y i.1 ^ G.m i.1) = 0 := by
    rw [map_pow, hy, zero_pow hm0]
  have hy1 : MvPowerSeries.constantCoeff
      (MvPowerSeries.C (algebraMap Kb C (G.cd.iso i.1 0)) * y i.1 ^ G.m i.1) = 0 := by
    rw [map_mul, hy0, mul_zero]
  have hn : (DenisAxSchanuel.addSubst (Fintype.card Fq) (eC (C := C) (G.N i.1).φ') (y i.1)) ^
      G.m i.1 = DenisAxSchanuel.addSubst (Fintype.card Fq) (eC (G.N i.1).φnat)
        (y i.1 ^ G.m i.1) := addSubst_nat (G.N i.1) (hkm i.1) (hy i.1)
  rw [apE_map, apE_map, map_pow, apE_map, MvPolynomial.aeval_X, expSubst_eq,
    apE_addSubst_morph (G.N i.1).P_morph (hBP i.1) (hy i.1), (G.N i.1).P_zero, map_one,
    map_one, one_mul, hn,
    apE_addSubst_morph (hQm i) (hBQ i) hy0, apE_addSubst_morph (hbb i) (hBb i) hy1, hbb0,
    ← mul_assoc, ← map_mul, ← map_mul]
  rfl

end Prod

end FormalCriterion

/-! ### The formal criterion -/

open FormalCriterion

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type*} [Field C] [IsAlgClosed C] [Algebra Kb C]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsAlgClosed C] in
/-- **S2a, base case** (definitional): for `N = n`, `x = X`. -/
theorem formal_criterion_base (R : G.RelSys) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C))
    [𝔭.IsPrime] (hsat : R.Sat (G.xS C 𝔭)) :
    ∀ f ∈ R.specialIdeal C, MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin G.n) C ⧸ 𝔭))
      (G.eS C 𝔭) f = 0 := by
  intro f hf
  have := (Submodule.mem_iInf _).1 hf ⟨𝔭, inferInstance, hsat⟩
  simpa [RingHom.mem_ker] using this

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsAlgClosed C] in
/-- **S2a (`⇐` of `lem:formal`).** -/
theorem formal_criterion_mpr (R : G.RelSys) {N : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin N) C))
    [𝔭.IsPrime] (x : Fin G.n → MvPowerSeries (Fin N) C)
    (hx : ∀ i, MvPowerSeries.constantCoeff (x i) = 0)
    (hsat : R.Sat (fun i => Ideal.Quotient.mk 𝔭 (x i))) :
    ∀ f ∈ R.specialIdeal C, MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin N) C ⧸ 𝔭))
        (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (x i))) f = 0 := by
  intro f hf
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  have ha : MvPowerSeries.HasSubst x := MvPowerSeries.hasSubst_of_constantCoeff_zero hx
  let ψ : MvPowerSeries (Fin G.n) C →ₐ[C] MvPowerSeries (Fin N) C :=
    MvPowerSeries.substAlgHom ha
  let 𝔮 : Ideal (MvPowerSeries (Fin G.n) C) := 𝔭.comap ψ
  have h𝔮 : 𝔮.IsPrime := Ideal.comap_isPrime ψ 𝔭
  let h : (MvPowerSeries (Fin G.n) C ⧸ 𝔮) →+* (MvPowerSeries (Fin N) C ⧸ 𝔭) :=
    Ideal.quotientMap 𝔭 ψ.toRingHom le_rfl
  have hinj : Function.Injective h := Ideal.quotientMap_injective
  have hmk : ∀ g, h (Ideal.Quotient.mk 𝔮 g) = Ideal.Quotient.mk 𝔭 (ψ g) := fun g =>
    Ideal.quotientMap_mk
  have hψX : ∀ i, ψ (MvPowerSeries.X i) = x i := fun i => MvPowerSeries.substAlgHom_X ha i
  have hψe : ∀ i, ψ (G.expSeries C i) = G.expSubst C i (x i) := by
    intro i
    rw [← expSubst_X, expSubst_eq, expSubst_eq, MvPowerSeries.coe_substAlgHom,
      subst_addSubst _ hQ _ x hx (by simp), MvPowerSeries.subst_X ha]
  have hC : ∀ c : C, h (algebraMap C _ c) = algebraMap C _ c := by
    intro c
    rw [← Ideal.Quotient.mk_algebraMap, hmk, AlgHom.commutes, Ideal.Quotient.mk_algebraMap]
  have hKb : ∀ k : Kb, h (algebraMap Kb _ k) = algebraMap Kb _ k := by
    intro k
    rw [IsScalarTower.algebraMap_apply Kb C, hC, ← IsScalarTower.algebraMap_apply]
  have hsat' : R.Sat (G.xS C 𝔮) := by
    rw [RelSys.Sat, mem_subspace_iff] at hsat ⊢
    intro lam c hc
    apply hinj
    rw [map_zero, map_form_nu G h hKb, ← hsat lam c hc]
    congr 3
    funext i
    rw [xS, hmk, hψX]
  have h0 := formal_criterion_base G R 𝔮 hsat' f hf
  have h1 := congrArg h h0
  rw [map_zero, MvPolynomial.eval₂_comp_left] at h1
  rw [← h1]
  congr 1
  · ext c; exact (hC c).symm
  · funext i
    simp only [Function.comp_apply, eS, hmk, hψe]

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsAlgClosed C] in
/-- **S2b (`⇒` of `lem:formal`).** Uses only that `Kb` is algebraically closed (so `m_i` is a
power of `p`). -/
theorem formal_criterion_mp (R : G.RelSys) {N : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin N) C))
    [𝔭.IsPrime] (x : Fin G.n → MvPowerSeries (Fin N) C)
    (hx : ∀ i, MvPowerSeries.constantCoeff (x i) = 0)
    (h : ∀ f ∈ R.specialIdeal C, MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin N) C ⧸ 𝔭))
        (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (x i))) f = 0) :
    R.Sat (fun i => Ideal.Quotient.mk 𝔭 (x i)) := by
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  rw [RelSys.Sat, mem_subspace_iff]
  intro lam c hc
  obtain ⟨B, hB, hB0, hBc⟩ := exists_common_denom (G.cd.ψ_s lam) c
  let Bm : G.E lam := ⟨B, IntermediateField.subset_adjoin _ _ hB⟩
  have hc' : Bm • c ∈ R.R lam := Submodule.smul_mem _ _ hc
  obtain ⟨F, hF⟩ := exists_relation_poly G C lam (fun i => B * (c i : Kb)) hBc
  have hcoe : ∀ i, (((Bm • c) i : G.E lam) : Kb) = B * (c i : Kb) := fun i => rfl
  have he0 : eC (C := C) (G.cd.ψ lam) 0 ≠ 0 := by
    simp [eC, DrinfeldData.expCoeff]
  have hell0 : ∀ {N' : ℕ} (y : Fin G.n → MvPowerSeries (Fin N') C),
      (∀ i, MvPowerSeries.constantCoeff (y i) = 0) →
      MvPowerSeries.constantCoeff (∑ i : G.Idx lam,
        MvPowerSeries.C (algebraMap Kb C (B * (c i : Kb) * G.β i.1)) * y i.1 ^ G.m i.1) = 0 := by
    intro N' y hy
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, map_pow, hy, zero_pow (m_ne_zero' G i.1), mul_zero]
  -- `F ∈ specialIdeal`
  have hFmem : F ∈ R.specialIdeal C := by
    refine Submodule.mem_iInf _ |>.2 fun 𝔭' => ?_
    obtain ⟨𝔭', h𝔭', hsat'⟩ := 𝔭'
    rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom]
    have hE : G.eS C 𝔭' = fun j => Ideal.Quotient.mk 𝔭' (G.expSubst C j (MvPowerSeries.X j)) := by
      funext j; rw [expSubst_X]; rfl
    rw [hE, eval₂_mk, hF _ (fun i => by simp), Ideal.Quotient.eq_zero_iff_mem]
    refine addSubst_mem_of_mem _ hQ _ (hell0 _ (fun i => by simp)) _ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hm := mk_ell G C 𝔭' lam (Bm • c) (fun j => MvPowerSeries.X j)
    simp only [hcoe] at hm
    refine hm.trans ?_
    exact (mem_subspace_iff G R _).1 hsat' lam _ hc'
  have h1 := h F hFmem
  rw [eval₂_mk, hF x hx, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h2 := mem_of_addSubst_mem' _ hQ _ he0 (hell0 x hx) _ h1
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h2
  have h3 : G.form _ lam (Bm • c) (G.nu (fun j => Ideal.Quotient.mk 𝔭 (x j))) = 0 := by
    have hm := mk_ell G C 𝔭 lam (Bm • c) x
    simp only [hcoe] at hm
    exact hm.symm.trans h2
  rw [form_apply] at h3 ⊢
  simp only [hcoe, map_mul, mul_assoc] at h3
  rw [← Finset.mul_sum] at h3
  refine (mul_eq_zero.1 h3).resolve_left ?_
  exact ((IsUnit.mk0 B hB0).map (algebraMap Kb _)).ne_zero

/-- **`lem:formal` (formal criterion)**, the frozen `formal_criterion`. -/
theorem formal_criterion_proof (R : G.RelSys) {N : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin N) C))
    [𝔭.IsPrime] (x : Fin G.n → MvPowerSeries (Fin N) C)
    (hx : ∀ i, MvPowerSeries.constantCoeff (x i) = 0) :
    (∀ f ∈ R.specialIdeal C, MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin N) C ⧸ 𝔭))
        (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (x i))) f = 0) ↔
      R.Sat (fun i => Ideal.Quotient.mk 𝔭 (x i)) :=
  ⟨formal_criterion_mp G R 𝔭 x hx, formal_criterion_mpr G R 𝔭 x hx⟩

end

end WeakZilberPink
