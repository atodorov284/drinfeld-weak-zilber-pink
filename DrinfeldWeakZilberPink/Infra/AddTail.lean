module

public import DrinfeldWeakZilberPink.Infra.HasseSchmidt
public import Mathlib.FieldTheory.Perfect
set_option warningAsError false

/-!
# Tails of additive series in a variable are high `p`-th powers

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, proof of `lem:HSE`:
"Since `k̄` is perfect and Frobenius commutes with convergent sums in `S`, the tail is a `q^N`-th
power". Here this is proved for the additive series substituted at a variable `X_i` of
`C⟦X⟧` (`addVar`, the same definition as `DenisAxSchanuel.addX`), over a perfect field `C`:

`addVar Q a i = ∑_{j<N} a_j X_i^{Q^j} + (addVar Q a' i)^{Q^N}`, `a'_j = (a_{j+N})^{1/Q^N}`.

Pushed along any ring homomorphism (for instance `C⟦X⟧ → Frac(C⟦X⟧/𝔭)`), this is the
hypothesis `htail` of `HSStructure.isExpPair_of_tail`, so `(x_i, e(x_i))` is an exponential pair
(`HSStructure.isExpPair_addVar`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WeakZilberPink

open MvPowerSeries

variable {C : Type*} [Field C] {n : ℕ}

/-- The additive series `∑_j a_j Z^{Q^j}` substituted at `X_i`, by coefficients. This is
literally the body of `DenisAxSchanuel.addX`. -/
def addVar (Q : ℕ) (a : ℕ → C) (i : Fin n) : MvPowerSeries (Fin n) C := fun m =>
  open Classical in if h : ∃ k, m = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0

theorem coeff_addVar_single {Q : ℕ} (hQ : 2 ≤ Q) (a : ℕ → C) (i : Fin n) (k : ℕ) :
    coeff (Finsupp.single i (Q ^ k)) (addVar Q a i) = a k := by
  classical
  have h : ∃ k', Finsupp.single i (Q ^ k) = Finsupp.single i (Q ^ k') := ⟨k, rfl⟩
  change (if h : ∃ k', Finsupp.single i (Q ^ k) = Finsupp.single i (Q ^ k') then
    a (Nat.find h) else 0) = a k
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  have hk := Nat.find_spec h
  rw [Finsupp.single_eq_single_iff] at hk
  rcases hk with ⟨_, hk⟩ | ⟨hk, _⟩
  · exact (Nat.pow_right_injective hQ hk).symm
  · exact absurd hk (by positivity)

theorem coeff_addVar_of_not {Q : ℕ} (a : ℕ → C) (i : Fin n) {m : Fin n →₀ ℕ}
    (hm : ¬ ∃ k, m = Finsupp.single i (Q ^ k)) : coeff m (addVar Q a i) = 0 := by
  classical
  change (if h : ∃ k, m = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false hm)]

variable (p : ℕ) [Fact p.Prime] [CharP C p] [PerfectRing C p]

/-- **Tails of additive series are high `p`-th powers** (proof of manuscript `lem:HSE`). -/
theorem addVar_eq_head_add_pow {s : ℕ} (hs : 1 ≤ s) (a : ℕ → C) (i : Fin n) (N : ℕ) :
    addVar (p ^ s) a i = ∑ j ∈ Finset.range N, MvPowerSeries.C (a j) * X i ^ ((p ^ s) ^ j) +
      (addVar (p ^ s) (fun j => (iterateFrobeniusEquiv C p (s * N)).symm (a (j + N))) i) ^
        ((p ^ s) ^ N) := by
  classical
  set Q := p ^ s with hQdef
  have hp : p.Prime := Fact.out
  have hQ : 2 ≤ Q := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
  have hQN : Q ^ N = p ^ (s * N) := by rw [hQdef, ← pow_mul]
  set a' : ℕ → C := fun j => (iterateFrobeniusEquiv C p (s * N)).symm (a (j + N)) with ha'
  have hpn : p ^ (s * N) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hG : (addVar Q a' i) ^ (Q ^ N) = MvPowerSeries.map (iterateFrobenius C p (s * N))
      (expand (p ^ (s * N)) hpn (addVar Q a' i)) := by
    rw [hQN, map_iterateFrobenius_expand p hp.ne_zero]
  rw [hG]
  refine MvPowerSeries.ext fun m => ?_
  rw [map_add, coeff_map, map_sum]
  simp_rw [coeff_C_mul, coeff_X_pow]
  by_cases hm : ∃ k, m = Finsupp.single i (Q ^ k)
  · obtain ⟨k, rfl⟩ := hm
    rw [coeff_addVar_single hQ]
    have hsum : ∑ j ∈ Finset.range N,
        a j * (if Finsupp.single i (Q ^ k) = Finsupp.single i (Q ^ j) then 1 else 0) =
        if k < N then a k else 0 := by
      have hinj : ∀ j, Finsupp.single i (Q ^ k) = Finsupp.single i (Q ^ j) → j = k := by
        intro j h
        rw [Finsupp.single_eq_single_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact (Nat.pow_right_injective hQ h).symm
        · exact absurd h (by positivity)
      by_cases hk : k < N
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          rw [if_neg (fun h => hjk (hinj j h)), mul_zero]
        · intro hk'
          exact absurd (Finset.mem_range.2 hk) hk'
      · rw [if_neg hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [if_neg, mul_zero]
        intro h
        have := hinj j h
        rw [Finset.mem_range] at hj
        omega
    rw [hsum]
    by_cases hk : k < N
    · rw [if_pos hk, coeff_expand_of_not_dvd (i := i), map_zero, add_zero]
      rw [Finsupp.single_eq_same, ← hQN]
      intro hdvd
      have h1 : Q ^ N ≤ Q ^ k := Nat.le_of_dvd (by positivity) hdvd
      have h2 : Q ^ k < Q ^ N := Nat.pow_lt_pow_right hQ hk
      omega
    · rw [if_neg hk, zero_add]
      have hm' : Finsupp.single i (Q ^ k) = p ^ (s * N) • Finsupp.single i (Q ^ (k - N)) := by
        rw [Finsupp.smul_single, smul_eq_mul, ← hQN, ← pow_add]
        congr 2
        omega
      rw [hm', coeff_expand_smul, coeff_addVar_single hQ, ha']
      simp only
      rw [Nat.sub_add_cancel (by omega), ← coe_iterateFrobeniusEquiv,
        RingEquiv.apply_symm_apply]
  · rw [coeff_addVar_of_not a i hm]
    have hsum : ∑ j ∈ Finset.range N,
        a j * (if m = Finsupp.single i (Q ^ j) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [if_neg (fun h => hm ⟨j, h⟩), mul_zero]
    rw [hsum, zero_add]
    by_cases hdiv : ∀ l, p ^ (s * N) ∣ m l
    · set m' : Fin n →₀ ℕ := Finsupp.mapRange (fun x => x / p ^ (s * N)) (Nat.zero_div _) m
      have hmm' : m = p ^ (s * N) • m' := by
        ext l
        simp only [Finsupp.smul_apply, smul_eq_mul, m', Finsupp.mapRange_apply]
        exact (Nat.mul_div_cancel' (hdiv l)).symm
      have hm'not : ¬ ∃ k, m' = Finsupp.single i (Q ^ k) := by
        rintro ⟨k, hk⟩
        apply hm
        refine ⟨k + N, ?_⟩
        rw [hmm', hk, Finsupp.smul_single, smul_eq_mul, ← hQN, ← pow_add, add_comm]
      rw [hmm', coeff_expand_smul, coeff_addVar_of_not a' i hm'not, map_zero]
    · push Not at hdiv
      obtain ⟨l, hl⟩ := hdiv
      rw [coeff_expand_of_not_dvd (i := l) _ _ _ hl, map_zero]

/-- **Manuscript `lem:HSE` for formal families.** Let `ι : C⟦X⟧ →+* K` be a ring homomorphism
into a field (for instance `C⟦X⟧ → Frac(C⟦X⟧/𝔭)`), `D` a Hasse-Schmidt structure on `K` for which
the coefficients `ι(a_j)` are constants (e.g. `D` is `C`-linear). Then `(ι X_i, ι e(X_i))` is an
exponential pair, where `e = ∑ a_j Z^{(p^s)^j}`. -/
theorem HSStructure.isExpPair_addVar {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K]
    [CharP K p] (D : HSStructure k₀ K σ) (ι : MvPowerSeries (Fin n) C →+* K) {s : ℕ}
    (hs : 1 ≤ s) (a : ℕ → C) (i : Fin n) (hc : ∀ j, ι (MvPowerSeries.C (a j)) ∈ D.constField) :
    D.IsExpPair (p ^ s) (fun j => ι (MvPowerSeries.C (a j))) (ι (X i)) (ι (addVar (p ^ s) a i)) := by
  have hp : p.Prime := Fact.out
  have hQ : 2 ≤ p ^ s := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs
  refine D.isExpPair_of_tail p ⟨s, rfl⟩ hQ _ hc _ _ fun N => ?_
  refine ⟨ι (addVar (p ^ s) (fun j => (iterateFrobeniusEquiv C p (s * N)).symm (a (j + N))) i),
    ?_⟩
  conv_lhs => rw [addVar_eq_head_add_pow p hs a i N]
  rw [map_add, map_sum, map_pow]
  simp_rw [map_mul, map_pow]

end WeakZilberPink

end
