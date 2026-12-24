module

public import DrinfeldWeakZilberPink.Foundations.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Basic facts on formal additive substitution (task I3)

Goal document `goals/weak-zilber-pink/STATEMENTS.md` §4, task I3. For
`DenisAxSchanuel.addSubst Q a f = ∑_m a_m f^{Q^m}` (coefficientwise) and the frozen
`ProdModule.expSubst`, `ProdModule.expSeries`, `ProdModule.eS`:

* `addSubst_X`: `addSubst Q a (X i) = addX Q a i` for `Q ≥ 2` (the proof is the one of the lab
  lemma `DenisAxSchanuel.addSubst_X_eq_addX` in `Drinfeld/PhaseC.lean`, reproduced here to avoid
  importing that module), and `ProdModule.expSubst_X : e_{φ_i}(X_i) = expSeries i`.
* Additivity in the argument when `Q` is a power of the characteristic `p`: `addSubst_add`,
  `addSubst_zero`, `addSubst_neg`, `addSubst_sub`, `addSubst_sum`, and additivity in the
  coefficients `addSubst_add_coeff` (no hypothesis), for an arbitrary index type `σ`.
* For `G`: `ProdModule.expSubst_add` (`e_G(x + y) = e_G(x) + e_G(y)` componentwise for formal
  arguments), `expSubst_sub`, `expSubst_sum`, `expSubst_zero`, and the version
  `ProdModule.eS_eq_mk_expSubst` identifying `eS` with `e_{φ_i}(X_i) mod 𝔭`.
-/

namespace WeakZilberPink

open MvPowerSeries

noncomputable section

section General

variable {C : Type*} [Field C]

/-- `addSubst Q a (X_i) = addX Q a i` for `Q ≥ 2`. -/
theorem addSubst_X {n : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → C) (i : Fin n) :
    DenisAxSchanuel.addSubst Q a (MvPowerSeries.X i) = DenisAxSchanuel.addX Q a i := by
  classical
  funext μ
  simp only [DenisAxSchanuel.addSubst, DenisAxSchanuel.addX, MvPowerSeries.coeff_X_pow]
  have hinj : Function.Injective (fun k : ℕ => Q ^ k) := Nat.pow_right_injective hQ
  split_ifs with h
  · have hk := Nat.find_spec h
    set k := Nat.find h
    rw [Finset.sum_eq_single k]
    · rw [if_pos hk, mul_one]
    · intro m _ hm
      rw [if_neg, mul_zero]
      intro h'
      rw [hk] at h'
      exact hm (hinj (Finsupp.single_injective i h').symm)
    · intro hk'
      exfalso; apply hk'
      rw [Finset.mem_range, hk, Finsupp.degree_single]
      have := Nat.lt_pow_self (n := k) (by omega : 1 < Q)
      omega
  · apply Finset.sum_eq_zero
    intro m _
    rw [if_neg, mul_zero]
    intro h'; exact h ⟨m, h'⟩

variable {σ : Type*}

/-- Additivity in the coefficient sequence. -/
theorem addSubst_add_coeff (Q : ℕ) (a a' : ℕ → C) (f : MvPowerSeries σ C) :
    DenisAxSchanuel.addSubst Q (a + a') f =
      DenisAxSchanuel.addSubst Q a f + DenisAxSchanuel.addSubst Q a' f := by
  funext μ
  change _ = MvPowerSeries.coeff μ (DenisAxSchanuel.addSubst Q a f) +
    MvPowerSeries.coeff μ (DenisAxSchanuel.addSubst Q a' f)
  simp only [DenisAxSchanuel.addSubst, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP C p]

/-- `(f + g)^{p^e} = f^{p^e} + g^{p^e}` in `C⟦σ⟧`. -/
theorem add_pow_char_pow_mvPowerSeries (e : ℕ) (f g : MvPowerSeries σ C) :
    (f + g) ^ (p ^ e) = f ^ (p ^ e) + g ^ (p ^ e) := by
  have : CharP (MvPowerSeries σ C) p :=
    charP_of_injective_algebraMap (algebraMap C (MvPowerSeries σ C)).injective p
  exact add_pow_char_pow f g p e

/-- Additivity in the argument for `Q = p^s`. -/
theorem addSubst_add {Q : ℕ} (hQ : ∃ s, Q = p ^ s) (a : ℕ → C) (f g : MvPowerSeries σ C) :
    DenisAxSchanuel.addSubst Q a (f + g) =
      DenisAxSchanuel.addSubst Q a f + DenisAxSchanuel.addSubst Q a g := by
  obtain ⟨s, rfl⟩ := hQ
  funext μ
  show _ = DenisAxSchanuel.addSubst (p ^ s) a f μ + DenisAxSchanuel.addSubst (p ^ s) a g μ
  unfold DenisAxSchanuel.addSubst
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (p ^ s) ^ m = p ^ (s * m) := (pow_mul p s m).symm
  rw [hm, add_pow_char_pow_mvPowerSeries p, map_add, mul_add]

theorem addSubst_zero (Q : ℕ) (hQ : 0 < Q) (a : ℕ → C) :
    DenisAxSchanuel.addSubst Q a (0 : MvPowerSeries σ C) = 0 := by
  funext μ
  simp only [DenisAxSchanuel.addSubst]
  refine (Finset.sum_eq_zero fun m _ => ?_).trans (map_zero (MvPowerSeries.coeff μ)).symm
  rw [zero_pow (pow_ne_zero _ hQ.ne'), map_zero, mul_zero]

theorem addSubst_neg {Q : ℕ} (hQ : ∃ s, Q = p ^ s) (a : ℕ → C) (f : MvPowerSeries σ C) :
    DenisAxSchanuel.addSubst Q a (-f) = -DenisAxSchanuel.addSubst Q a f := by
  have hQ0 : 0 < Q := by
    obtain ⟨s, rfl⟩ := hQ
    exact pow_pos (Fact.out : p.Prime).pos s
  have h := addSubst_add p hQ a (-f) f
  rw [neg_add_cancel, addSubst_zero Q hQ0] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

theorem addSubst_sub {Q : ℕ} (hQ : ∃ s, Q = p ^ s) (a : ℕ → C) (f g : MvPowerSeries σ C) :
    DenisAxSchanuel.addSubst Q a (f - g) =
      DenisAxSchanuel.addSubst Q a f - DenisAxSchanuel.addSubst Q a g := by
  rw [sub_eq_add_neg, addSubst_add p hQ, addSubst_neg p hQ, ← sub_eq_add_neg]

theorem addSubst_sum {Q : ℕ} (hQ : ∃ s, Q = p ^ s) (a : ℕ → C) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ C) :
    DenisAxSchanuel.addSubst Q a (∑ i ∈ s, f i) = ∑ i ∈ s, DenisAxSchanuel.addSubst Q a (f i) := by
  classical
  have hQ0 : 0 < Q := by
    obtain ⟨s, rfl⟩ := hQ
    exact pow_pos (Fact.out : p.Prime).pos s
  induction s using Finset.induction_on with
  | empty => simp [addSubst_zero Q hQ0]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, addSubst_add p hQ, ih]

end General

/-! ### The exponential of `G` -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]

namespace ProdModule

variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
variable (C : Type*) [Field C] [Algebra Kb C]

omit [Fintype Fq] in
/-- The characteristic of `C ⊇ Kb ⊇ 𝔽_q(T)` is that of `𝔽_q`. -/
theorem charP_ringChar (Kb : Type*) [Field Kb] [Algebra (RatFunc Fq) Kb] (C : Type*) [Field C]
    [Algebra Kb C] : CharP C (ringChar Fq) := by
  have : CharP (RatFunc Fq) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective _
  have : CharP Kb (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Kb).injective _
  exact charP_of_injective_algebraMap (algebraMap Kb C).injective _

/-- `Q_0(φ_i) = q` is a power of the characteristic `p` of `𝔽_q`. -/
theorem Q0_eq_pow (i : Fin G.n) : ∃ s, (G.φ i).Q0 = ringChar Fq ^ s := by
  obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
  refine ⟨k, ?_⟩
  rw [DenisAxSchanuel.DrinfeldData.Q0, G.s_eq i, pow_one, hk]

theorem two_le_Q0 (i : Fin G.n) : 2 ≤ (G.φ i).Q0 := by
  rw [DenisAxSchanuel.DrinfeldData.Q0, G.s_eq i, pow_one]
  exact Fintype.one_lt_card

/-- `e_{φ_i}(X_i) = expSeries i`. -/
theorem expSubst_X (i : Fin G.n) :
    G.expSubst C i (MvPowerSeries.X i) = G.expSeries C i :=
  addSubst_X _ (G.two_le_Q0 i) _ i

/-- `e_G(x)_i = e_{φ_i}(X_i) mod 𝔭`. -/
theorem eS_eq_mk_expSubst (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (i : Fin G.n) :
    G.eS C 𝔭 i = Ideal.Quotient.mk 𝔭 (G.expSubst C i (MvPowerSeries.X i)) := by
  rw [expSubst_X]
  rfl

variable {σ : Type*}

/-- `e_{φ_i}(f + g) = e_{φ_i}(f) + e_{φ_i}(g)`. -/
theorem expSubst_add (i : Fin G.n) (f g : MvPowerSeries σ C) :
    G.expSubst C i (f + g) = G.expSubst C i f + G.expSubst C i g := by
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have := charP_ringChar (Fq := Fq) Kb C
  exact addSubst_add (ringChar Fq) (G.Q0_eq_pow i) _ f g

theorem expSubst_zero (i : Fin G.n) : G.expSubst C i (0 : MvPowerSeries σ C) = 0 :=
  addSubst_zero _ (by have := G.two_le_Q0 i; omega) _

theorem expSubst_neg (i : Fin G.n) (f : MvPowerSeries σ C) :
    G.expSubst C i (-f) = -G.expSubst C i f := by
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have := charP_ringChar (Fq := Fq) Kb C
  exact addSubst_neg (ringChar Fq) (G.Q0_eq_pow i) _ f

theorem expSubst_sub (i : Fin G.n) (f g : MvPowerSeries σ C) :
    G.expSubst C i (f - g) = G.expSubst C i f - G.expSubst C i g := by
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have := charP_ringChar (Fq := Fq) Kb C
  exact addSubst_sub (ringChar Fq) (G.Q0_eq_pow i) _ f g

theorem expSubst_sum (i : Fin G.n) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ C) :
    G.expSubst C i (∑ j ∈ s, f j) = ∑ j ∈ s, G.expSubst C i (f j) := by
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have := charP_ringChar (Fq := Fq) Kb C
  exact addSubst_sum (ringChar Fq) (G.Q0_eq_pow i) _ s f

/-- `e_G(x + y) = e_G(x) + e_G(y)` for vectors `x, y` of formal arguments. -/
theorem expSubst_add_vec (x y : Fin G.n → MvPowerSeries σ C) :
    (fun i => G.expSubst C i ((x + y) i)) =
      (fun i => G.expSubst C i (x i)) + (fun i => G.expSubst C i (y i)) := by
  funext i
  exact G.expSubst_add C i (x i) (y i)

end ProdModule

end

end WeakZilberPink
