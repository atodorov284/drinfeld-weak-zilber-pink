module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Infra.HasseSchmidt
public import DrinfeldWeakZilberPink.Infra.HSFormal
public import DrinfeldWeakZilberPink.Infra.FiniteComplete
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Ring.Subgroup
public import TauCeti.RingTheory.AdicCompletion.Pi
public import TauCeti.RingTheory.AdicCompletion.Pow
public import TauCeti.RingTheory.Ideal.GoingUp
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Order
public import TauCeti.RingTheory.LocalRing.Monogenic
public import TauCeti.RingTheory.Regular.Pair

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Manuscript `lem:HSformal`(iii), Frobenius clause (b)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, `lem:HSformal`(iii) and
the proof of `lem:ultra`(b) (route R3.6 of `goals/weak-zilber-pink/INFRA.md`, no Nagata).

Let `S = C⟦X⟧/𝔭`, `K = Frac S`, `u = f mod 𝔭 ∈ 𝔪_S` and `g ∈ K` with `g^{p^e} = u`. Then `g` is
integral over `R = C⟦X⟧` (root of `Y^{p^e} - f`), so `B = R[g] ⊆ K` is a finite `R`-module and
hence `(X)`-adically complete (Tau Ceti `IsAdicComplete.of_finite`). Since `g^{p^e} ∈ (X)B`, the
series `E = ∑_j c'_j g^{q^j}` converges in `B` (`exists_lim`), `E^{p^e} = e_ψ(u)` because
Frobenius commutes with the limit (Krull: `B` is Hausdorff), and the tails of `E` are `q^N`-th
powers of the analogous limits with coefficients `c'_{j+N}^{1/q^N}`. Then `(g, E)` is an
exponential pair for `ψ'` by `HSStructure.isExpPair_of_tail`.

Main result: `WeakZilberPink.HSformal_frob_b`, clause (b) of the frozen
`WeakZilberPink.HSformal_frob` (`StatementAux.lean`), and `HSformal_frob_proof`, the full frozen
statement.
-/

universe u v

namespace WeakZilberPink

open MvPowerSeries

noncomputable section

section Abstract

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (I : Ideal R)

theorem mem_pow_smul_top_iff (n : ℕ) (x : B) :
    x ∈ (I ^ n • ⊤ : Submodule R B) ↔ x ∈ (I.map (algebraMap R B)) ^ n := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]

/-- Krull/Hausdorff: an element in every power of the extended ideal is zero. -/
theorem eq_of_forall_sub_mem_pow [IsHausdorff I B] {x y : B}
    (h : ∀ n, x - y ∈ (I.map (algebraMap R B)) ^ n) : x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun n => ?_
  rw [SModEq.zero]
  exact (mem_pow_smul_top_iff I n _).2 (h n)

/-- Convergence of `∑_j d_j g^{Q^j}` in an adically precomplete algebra, when `g^{Q^j}` lies in
the `m`-th power of the extended ideal as soon as `j ≥ m + e`. -/
theorem exists_lim [IsPrecomplete I B] (g : B) (Q e : ℕ)
    (hg : ∀ m j, m + e ≤ j → g ^ (Q ^ j) ∈ (I.map (algebraMap R B)) ^ m) (d : ℕ → B) :
    ∃ L : B, ∀ n, L - ∑ j ∈ Finset.range (n + e), d j * g ^ (Q ^ j) ∈
      (I.map (algebraMap R B)) ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance
    (f := fun n => ∑ j ∈ Finset.range (n + e), d j * g ^ (Q ^ j)) (fun {m n} hmn => by
      rw [SModEq.sub_mem, mem_pow_smul_top_iff]
      rw [← Finset.sum_range_add_sum_Ico _ (show m + e ≤ n + e by omega), sub_add_cancel_left,
        neg_mem_iff]
      exact Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (hg m j (Finset.mem_Ico.1 hj).1))
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rw [SModEq.sub_mem, mem_pow_smul_top_iff] at this
  rw [← neg_sub]
  exact neg_mem this

end Abstract


section Main
open DenisAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Manuscript `lem:HSformal`(iii), clause (b) of the frozen `HSformal_frob`.** If
`u = f mod 𝔭 ∈ 𝔪_S` equals `g^{p^e}` in `K`, then for every Hasse-Schmidt structure `H` on `K`
and coefficients with `c'_j^{p^e} = c_j`, `e_ψ(u) = E^{p^e}` for some `E ∈ K` with `(g, E)` an
exponential pair for `e_{ψ'}`. -/
theorem HSformal_frob_b {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {n h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] :
    ∀ (H : HSField Kb (LL C n 𝔭) h) (c c' : ℕ → Kb) (e : ℕ),
      (∀ j, c' j ^ (ringChar Fq ^ e) = c j) →
      ∀ f : MvPowerSeries (Fin n) C, MvPowerSeries.constantCoeff f = 0 →
      ∀ g : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 f) = g ^ (ringChar Fq ^ e) →
      ∃ E : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭
          (DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f)) =
            E ^ (ringChar Fq ^ e) ∧
        H E = algebraMap (LL C n 𝔭) _ E +
          DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb (LL C n 𝔭) (c' j))
            (H g - algebraMap (LL C n 𝔭) _ g) := by
  classical
  intro H c c' e hcc f hf0 g hg
  set p := ringChar Fq with hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  have hpp : p.Prime := Fact.out
  haveI : CharP (RatFunc Fq) p :=
    charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  haveI : CharP Kb p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Kb).injective p
  haveI : CharP C p := charP_of_injective_algebraMap (algebraMap Kb C).injective p
  haveI : CharP (LL C n 𝔭) p :=
    charP_of_injective_algebraMap (algebraMap C (LL C n 𝔭)).injective p
  obtain ⟨s, -, hq⟩ := FiniteField.card Fq p
  set q := Fintype.card Fq with hqdef
  have hs1 : 1 ≤ (s : ℕ) := s.pos
  have hpq : p ≤ q := by
    rw [hq]; exact le_self_pow₀ hpp.one_lt.le (by omega)
  have hq2 : 2 ≤ q := le_trans hpp.two_le hpq
  let I : Ideal (MvPowerSeries (Fin n) C) := Ideal.span (Set.range X)
  have hgK : g ^ (p ^ e) = algebraMap (MvPowerSeries (Fin n) C) (LL C n 𝔭) f := by
    rw [← hg, IsScalarTower.algebraMap_apply (MvPowerSeries (Fin n) C) (SS C n 𝔭) (LL C n 𝔭)]; rfl
  let B : Subalgebra (MvPowerSeries (Fin n) C) (LL C n 𝔭) := Algebra.adjoin (MvPowerSeries (Fin n) C) {g}
  have hint : IsIntegral (MvPowerSeries (Fin n) C) g := isIntegral_of_pow_eq g (pow_pos hpp.pos e) f hgK
  haveI : Module.Finite (MvPowerSeries (Fin n) C) B := Module.Finite.iff_fg.2 hint.fg_adjoin_singleton
  haveI : IsAdicComplete I B := IsAdicComplete.of_finite I B
  haveI : CharP B p := RingHom.charP B.val.toRingHom Subtype.val_injective p
  let gB : B := ⟨g, Algebra.self_mem_adjoin_singleton (MvPowerSeries (Fin n) C) g⟩
  set J := I.map (algebraMap (MvPowerSeries (Fin n) C) B) with hJ
  have hfI : f ∈ I := MvPowerSeries.mem_span_range_X_iff.2 hf0
  have hgB : gB ^ (p ^ e) = algebraMap (MvPowerSeries (Fin n) C) B f := Subtype.ext (by simpa using hgK)
  have hgJ : ∀ m j, m + e ≤ j → gB ^ (q ^ j) ∈ J ^ m := by
    intro m j hmj
    have hle : p ^ e * m ≤ q ^ j := by
      calc p ^ e * m ≤ q ^ e * q ^ m :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hpq e) (Nat.lt_pow_self (by omega)).le
        _ = q ^ (e + m) := (pow_add _ _ _).symm
        _ ≤ q ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    rw [hr, pow_add, pow_mul, hgB]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hfI) m)
  -- coefficients in `R`
  let cR : ℕ → MvPowerSeries (Fin n) C := fun j => MvPowerSeries.C (algebraMap Kb C (c j))
  let c'R : ℕ → MvPowerSeries (Fin n) C := fun j => MvPowerSeries.C (algebraMap Kb C (c' j))
  have hcR : ∀ j, c'R j ^ (p ^ e) = cR j := fun j => by
    simp only [c'R, cR, ← map_pow, hcc]
  -- the tails of `e_ψ(f)` in `R`
  have htailR : ∀ N, DenisAxSchanuel.addSubst q (fun j => algebraMap Kb C (c j)) f -
      ∑ j ∈ Finset.range N, cR j * f ^ (q ^ j) ∈ I ^ N := by
    intro N
    rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order]
    refine MvPowerSeries.nat_le_order fun d hd => ?_
    rw [map_sub, ← addSubst_eq_das, coeff_addSubst_eq_sum_range hq2 _ hf0 d (N := N) (by omega),
      map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul]
  obtain ⟨E0, hE0⟩ := exists_lim I gB q e hgJ
    (fun j => algebraMap (MvPowerSeries (Fin n) C) B (c'R j))
  -- `E^{p^e} = e_ψ(u)`
  have h1 : E0 ^ (p ^ e) = algebraMap (MvPowerSeries (Fin n) C) B
      (DenisAxSchanuel.addSubst q (fun j => algebraMap Kb C (c j)) f) := by
    refine eq_of_forall_sub_mem_pow I fun N => ?_
    have hA := hE0 N
    set P := ∑ j ∈ Finset.range (N + e),
      algebraMap (MvPowerSeries (Fin n) C) B (c'R j) * gB ^ (q ^ j) with hPdef
    have hP : P ^ (p ^ e) = algebraMap (MvPowerSeries (Fin n) C) B
        (∑ j ∈ Finset.range (N + e), cR j * f ^ (q ^ j)) := by
      rw [hPdef, sum_pow_char_pow, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_pow, hcR, ← pow_mul, mul_comm (q ^ j), pow_mul, hgB, map_mul, map_pow]
    have hsplit : E0 ^ (p ^ e) - algebraMap (MvPowerSeries (Fin n) C) B
        (DenisAxSchanuel.addSubst q (fun j => algebraMap Kb C (c j)) f) =
        (E0 - P) ^ (p ^ e) - algebraMap (MvPowerSeries (Fin n) C) B
          (DenisAxSchanuel.addSubst q (fun j => algebraMap Kb C (c j)) f -
            ∑ j ∈ Finset.range (N + e), cR j * f ^ (q ^ j)) := by
      rw [sub_pow_char_pow, hP, map_sub]; ring
    rw [hsplit]
    refine sub_mem (Ideal.pow_mem_of_mem _ hA _ (pow_pos hpp.pos e)) ?_
    refine Ideal.pow_le_pow_right (show N ≤ N + e by omega) ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (htailR (N + e))
  -- tails of `E` are `q^N`-th powers
  have h2 : ∀ N, ∃ G0 : B, E0 = ∑ j ∈ Finset.range N,
      algebraMap (MvPowerSeries (Fin n) C) B (c'R j) * gB ^ (q ^ j) + G0 ^ (q ^ N) := by
    intro N
    have hqN : q ^ N = p ^ ((s : ℕ) * N) := by rw [hq, ← pow_mul]
    let dN : ℕ → C := fun j =>
      (iterateFrobeniusEquiv C p ((s : ℕ) * N)).symm (algebraMap Kb C (c' (N + j)))
    have hdN : ∀ j, dN j ^ (q ^ N) = algebraMap Kb C (c' (N + j)) := by
      intro j
      rw [hqN, ← iterateFrobenius_def, ← coe_iterateFrobeniusEquiv, RingEquiv.apply_symm_apply]
    obtain ⟨G0, hG0⟩ := exists_lim I gB q e hgJ
      (fun j => algebraMap (MvPowerSeries (Fin n) C) B (MvPowerSeries.C (dN j)))
    refine ⟨G0, eq_of_forall_sub_mem_pow I fun m => ?_⟩
    have hA := hE0 (N + m)
    have hB := hG0 m
    set P' := ∑ j ∈ Finset.range (m + e), algebraMap (MvPowerSeries (Fin n) C) B
      (MvPowerSeries.C (dN j)) * gB ^ (q ^ j) with hP'def
    have hkey : ∑ j ∈ Finset.range (N + m + e),
        algebraMap (MvPowerSeries (Fin n) C) B (c'R j) * gB ^ (q ^ j) =
        ∑ j ∈ Finset.range N, algebraMap (MvPowerSeries (Fin n) C) B (c'R j) * gB ^ (q ^ j) +
          P' ^ (q ^ N) := by
      rw [show N + m + e = N + (m + e) by omega, Finset.sum_range_add, hP'def, hqN,
        sum_pow_char_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_pow, ← map_pow, ← hqN, hdN, ← pow_mul, ← pow_add, add_comm j N]
    have hsplit : E0 - (∑ j ∈ Finset.range N,
        algebraMap (MvPowerSeries (Fin n) C) B (c'R j) * gB ^ (q ^ j) + G0 ^ (q ^ N)) =
        (E0 - ∑ j ∈ Finset.range (N + m + e),
          algebraMap (MvPowerSeries (Fin n) C) B (c'R j) * gB ^ (q ^ j)) -
          (G0 - P') ^ (q ^ N) := by
      rw [hkey, hqN, sub_pow_char_pow, ← hqN]; ring
    rw [hsplit]
    refine sub_mem (Ideal.pow_le_pow_right (show m ≤ N + m by omega) hA) ?_
    exact Ideal.pow_mem_of_mem _ hB _ (pow_pos (by omega) N)
  -- back in `K`
  have hcoe : ∀ x : MvPowerSeries (Fin n) C,
      ((algebraMap (MvPowerSeries (Fin n) C) B x : B) : LL C n 𝔭) =
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 x) := by
    intro x
    change algebraMap (MvPowerSeries (Fin n) C) (LL C n 𝔭) x = _
    rw [IsScalarTower.algebraMap_apply (MvPowerSeries (Fin n) C) (SS C n 𝔭) (LL C n 𝔭)]
    rfl
  have hcoe' : ∀ j, ((algebraMap (MvPowerSeries (Fin n) C) B (c'R j) : B) : LL C n 𝔭) =
      algebraMap Kb (LL C n 𝔭) (c' j) := by
    intro j
    rw [hcoe, IsScalarTower.algebraMap_apply Kb C (LL C n 𝔭),
      IsScalarTower.algebraMap_apply C (SS C n 𝔭) (LL C n 𝔭)]
    rfl
  refine ⟨(E0 : LL C n 𝔭), ?_, ?_⟩
  · rw [← hcoe, ← h1]
    rfl
  · have hexp := H.isExpPair_of_tail p ⟨s, hq⟩ hq2 (fun j => algebraMap Kb (LL C n 𝔭) (c' j))
      (fun j => H.algebraMap_mem_constField _) g (E0 : LL C n 𝔭) (fun N => by
        obtain ⟨G0, hG⟩ := h2 N
        refine ⟨(G0 : LL C n 𝔭), ?_⟩
        have := congrArg B.val hG
        rw [map_add, map_sum, map_pow] at this
        simp only [map_mul, map_pow, Subalgebra.coe_val] at this
        rw [this]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcoe' j])
    exact hexp

/-- **Manuscript `lem:HSformal`(iii), Frobenius clauses** (statement of the frozen
`WeakZilberPink.HSformal_frob`): clause (a) is `HSformal_frob_a`, clause (b) `HSformal_frob_b`. -/
theorem HSformal_frob_proof {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {n h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] :
    (∀ f : MvPowerSeries (Fin n) C, MvPowerSeries.constantCoeff f = 0 →
      Ideal.Quotient.mk 𝔭 f ≠ 0 →
      ∃ e : ℕ, ∀ g : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 f) ≠ g ^ (ringChar Fq ^ e)) ∧
    (∀ (H : HSField Kb (LL C n 𝔭) h) (c c' : ℕ → Kb) (e : ℕ),
      (∀ j, c' j ^ (ringChar Fq ^ e) = c j) →
      ∀ f : MvPowerSeries (Fin n) C, MvPowerSeries.constantCoeff f = 0 →
      ∀ g : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 f) = g ^ (ringChar Fq ^ e) →
      ∃ E : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭
          (DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f)) =
            E ^ (ringChar Fq ^ e) ∧
        H E = algebraMap (LL C n 𝔭) _ E +
          DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb (LL C n 𝔭) (c' j))
            (H g - algebraMap (LL C n 𝔭) _ g)) :=
  ⟨HSformal_frob_a (Fq := Fq) (Kb := Kb) 𝔭, HSformal_frob_b (Fq := Fq) 𝔭⟩

/-- **Manuscript `lem:HSE`** for formal families (statement of the frozen `WeakZilberPink.HSE`):
the case `e = 0`, `g = u` of `HSformal_frob_b`. -/
theorem HSE_proof {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {N h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin N) C)) [𝔭.IsPrime] (H : HSField Kb (LL C N 𝔭) h)
    (c : ℕ → Kb) (f : MvPowerSeries (Fin N) C) (hf : MvPowerSeries.constantCoeff f = 0) :
    H (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭
        (DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f))) =
      algebraMap (LL C N 𝔭) _ (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭
        (DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f))) +
      DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb (LL C N 𝔭) (c j))
        (H (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭 f)) -
          algebraMap (LL C N 𝔭) _ (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭 f))) := by
  obtain ⟨E, hE, hH⟩ := HSformal_frob_b (Fq := Fq) 𝔭 H c c 0 (fun j => by simp) f hf
    (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭 f)) (by simp)
  rw [pow_zero, pow_one] at hE
  rw [hE]
  exact hH

end Main

end

end WeakZilberPink
