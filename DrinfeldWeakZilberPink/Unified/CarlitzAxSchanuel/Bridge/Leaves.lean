module

public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Defs
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Bridge.InitialForm

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Layer L3, wave 2: power-series facts for the bridge (leaf tasks)

Goal document `goals/carlitz-ax-schanuel/README.md`, tasks L3.1, L3.2, L3.3a, L3.3b, L3.6.
Throughout, `C` is a perfect field of characteristic `p`.
-/

namespace CarlitzAxSchanuel.Bridge

variable {C : Type*} [Field C] (p : ℕ) [Fact p.Prime] [CharP C p] [PerfectRing C p]

/-- Coefficient of a `p`-th power at an exponent not divisible by `p` in some coordinate
vanishes. -/
private lemma coeff_pow_eq_zero_of_not_dvd {n : ℕ} {g : MvPowerSeries (Fin n) C}
    {m : Fin n →₀ ℕ} {i : Fin n} (h : ¬ p ∣ m i) :
    MvPowerSeries.coeff m (g ^ p) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← MvPowerSeries.map_frobenius_expand p hp (f := g), MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_of_not_dvd p hp g h, map_zero]

/-- Coefficient of a `p`-th power at an exponent `p • q` is the `p`-th power of the
coefficient at `q`. -/
private lemma coeff_pow_eq_of_smul {n : ℕ} {g : MvPowerSeries (Fin n) C}
    {q m : Fin n →₀ ℕ} (hm : p • q = m) :
    MvPowerSeries.coeff m (g ^ p) = (MvPowerSeries.coeff q g) ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← hm, ← MvPowerSeries.map_frobenius_expand p hp (f := g), MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_smul]
  simp [frobenius_def]

/-- L3.1. Decomposition by exponent classes: every power series equals `Σ_ε X^ε · g_ε^p`, the sum
over exponent vectors `ε` with entries `< p`. -/
theorem exists_frobenius_decomposition {n : ℕ} (f : MvPowerSeries (Fin n) C) :
    ∃ g : (Fin n → Fin p) → MvPowerSeries (Fin n) C,
      f = ∑ ε : Fin n → Fin p,
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C) *
          g ε ^ p := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let root : C → C := fun c => (frobeniusEquiv C p).symm c
  have hroot : ∀ c : C, (root c) ^ p = c := by
    intro c
    have h := (frobeniusEquiv C p).apply_symm_apply c
    simp [root]
  let enc : (Fin n → Fin p) → (Fin n →₀ ℕ) :=
    fun ε => Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))
  let g : (Fin n → Fin p) → MvPowerSeries (Fin n) C :=
    fun ε q => root (f (p • q + enc ε))
  refine ⟨g, ?_⟩
  ext m
  let r : Fin n →₀ ℕ := m.mapRange (· % p) (Nat.zero_mod p)
  let q : Fin n →₀ ℕ := m.mapRange (· / p) (Nat.zero_div p)
  let εm : Fin n → Fin p := fun i => ⟨m i % p, Nat.mod_lt (m i) hp_pos⟩
  have henc : enc εm = r := by
    ext i
    simp [enc, r, εm]
  have hqr : p • q + r = m := by
    ext i
    simp only [Finsupp.add_apply, Finsupp.nsmul_apply, r, q, Finsupp.mapRange_apply,
      smul_eq_mul]
    exact Nat.div_add_mod (m i) p
  have hrm : r ≤ m := fun i => Nat.mod_le (m i) p
  have hsum : (∑ ε : Fin n → Fin p,
      MvPowerSeries.coeff m
        (MvPowerSeries.monomial (enc ε) (1 : C) * g ε ^ p)) =
      MvPowerSeries.coeff m
        (MvPowerSeries.monomial (enc εm) (1 : C) * g εm ^ p) := by
    apply Finset.sum_eq_single εm
    · intro ε _ hε
      rw [MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · by_cases hall : ∀ i, p ∣ (m - enc ε) i
        · exfalso
          apply hε
          funext i
          apply Fin.ext
          have hle_i : (enc ε) i ≤ m i := hle i
          have hmod : m i % p = (enc ε) i := by
            have hzero : (m i - (enc ε) i) % p = 0 :=
              Nat.mod_eq_zero_of_dvd (hall i)
            have hlt : (enc ε) i < p := (ε i).isLt
            calc m i % p = ((m i - (enc ε) i) + (enc ε) i) % p := by
                  rw [Nat.sub_add_cancel hle_i]
              _ = (enc ε) i := by
                  rw [Nat.add_mod, hzero, Nat.zero_add]
                  simpa only [Nat.mod_eq_of_lt hlt]
          simp only [εm]
          exact hmod.symm
        · obtain ⟨i, hi⟩ := not_forall.mp hall
          rw [one_mul]
          exact coeff_pow_eq_zero_of_not_dvd p hi
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ εm) hnot
  rw [map_sum, hsum, MvPowerSeries.coeff_monomial_mul]
  have hle : enc εm ≤ m := by rw [henc]; exact hrm
  rw [if_pos hle, one_mul]
  have hsub : m - enc εm = p • q := by
    rw [henc]
    ext i
    rw [Finsupp.tsub_apply]
    simp only [Finsupp.nsmul_apply, r, q, Finsupp.mapRange_apply, smul_eq_mul]
    have h := Nat.div_add_mod (m i) p
    have hle_i : m i % p ≤ m i := Nat.mod_le (m i) p
    omega
  rw [hsub, coeff_pow_eq_of_smul p rfl]
  have harg : p • q + enc εm = m := by rw [henc, hqr]
  have hcoeff : MvPowerSeries.coeff q (g εm) = root (f m) := by
    change root (f (p • q + enc εm)) = root (f m)
    rw [harg]
  rw [hcoeff, hroot]
  rfl

/-- Coefficient of a `p^b`-th power at an exponent not divisible by `p^b` in some coordinate
vanishes. -/
private lemma coeff_pow_pow_eq_zero_of_not_dvd {n b : ℕ} {g : MvPowerSeries (Fin n) C}
    {M : Fin n →₀ ℕ} {j : Fin n} (h : ¬ p ^ b ∣ M j) :
    MvPowerSeries.coeff M (g ^ (p ^ b)) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← MvPowerSeries.map_iterateFrobenius_expand p hp g b, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_of_not_dvd (p ^ b) (pow_ne_zero b hp) g h, map_zero]

/-- Coefficient of a `p^b`-th power at an exponent `(p^b) • q` is the `p^b`-th power of the
coefficient at `q`. -/
private lemma coeff_pow_pow_eq_of_smul {n b : ℕ} {g : MvPowerSeries (Fin n) C}
    {q M : Fin n →₀ ℕ} (hM : (p ^ b) • q = M) :
    MvPowerSeries.coeff M (g ^ (p ^ b)) = (MvPowerSeries.coeff q g) ^ (p ^ b) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← hM, ← MvPowerSeries.map_iterateFrobenius_expand p hp g b, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_smul]
  simp [iterateFrobenius_def]

/-- The Carlitz exponential coefficient at an exponent `q^a` is `D_a⁻¹`. -/
private lemma expCoeff_pow_card {Fq : Type*} [Field Fq] [Fintype Fq] (a : ℕ) :
    expCoeff Fq (Fintype.card Fq ^ a) = (Dk Fq a)⁻¹ := by
  have hq2 : 2 ≤ Fintype.card Fq := by
    have := Fintype.one_lt_card (α := Fq)
    omega
  unfold expCoeff
  have hex : ∃ k : ℕ, Fintype.card Fq ^ a = Fintype.card Fq ^ k := ⟨a, rfl⟩
  rw [dif_pos hex]
  have hfind : Nat.find hex = a :=
    Nat.pow_right_injective hq2 (Nat.find_spec hex).symm
  rw [hfind]

/-- Coefficient of a constant times a power of a variable. -/
private lemma coeff_const_mul_X_pow {n : ℕ} (c : C) (i : Fin n) (r : ℕ) (M : Fin n →₀ ℕ) :
    MvPowerSeries.coeff M
      (algebraMap C (MvPowerSeries (Fin n) C) c * MvPowerSeries.X i ^ r) =
      if M = Finsupp.single i r then c else 0 := by
  rw [MvPowerSeries.algebraMap_apply]
  simp only [Algebra.algebraMap_self_apply]
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
  by_cases h : M = Finsupp.single i r <;> simp [h]

/-- L3.2. Tails of the Carlitz exponential are `p^b`-th powers: removing from `E(Xᵢ)` the terms
`D_a⁻¹ Xᵢ^{q^a}` with `q^a < p^b` leaves a `p^b`-th power. (Since `q ≥ p`, these `a` are `≤ b`.) -/
theorem expX_sub_trunc_eq_pow {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (RatFunc Fq) C]
    {n : ℕ} (i : Fin n) (b : ℕ) :
    ∃ g : MvPowerSeries (Fin n) C,
      expX (Fq := Fq) i -
        ∑ a ∈ (Finset.range (b + 1)).filter (fun a => Fintype.card Fq ^ a < p ^ b),
          algebraMap C (MvPowerSeries (Fin n) C)
              (algebraMap (RatFunc Fq) C (Dk Fq a)⁻¹) *
            MvPowerSeries.X i ^ (Fintype.card Fq ^ a) = g ^ (p ^ b) := by
  classical
  have hcharFq : CharP Fq p := by
    obtain ⟨r, hr⟩ := CharP.exists Fq
    have hr_prime : Nat.Prime r := by
      rcases CharP.char_is_prime_or_zero Fq r with h | h
      · exact h
      · exact absurd h (CharP.char_ne_zero_of_finite Fq r)
    have hf_inj : Function.Injective
        ((algebraMap (RatFunc Fq) C).comp (algebraMap Fq (RatFunc Fq))) :=
      RingHom.injective _
    have hdvd : p ∣ r :=
      CharP.dvd_of_ringHom ((algebraMap (RatFunc Fq) C).comp (algebraMap Fq (RatFunc Fq))) r p
    have hp_ne_one : p ≠ 1 := by
      have := (Fact.out : p.Prime).one_lt
      omega
    have hrp : r = p :=
      (Nat.Prime.dvd_iff_eq hr_prime hp_ne_one).mp hdvd
    rw [← hrp]
    exact hr
  haveI : CharP Fq p := hcharFq
  obtain ⟨f, hf_prime, hcard⟩ := FiniteField.card Fq p
  let qcard : ℕ := Fintype.card Fq
  have hqcard : qcard = p ^ (f : ℕ) := hcard
  have hq2 : 2 ≤ qcard := by
    have := Fintype.one_lt_card (α := Fq)
    exact this
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let S : Finset ℕ := (Finset.range (b + 1)).filter (fun a => qcard ^ a < p ^ b)
  let T : MvPowerSeries (Fin n) C :=
    ∑ a ∈ S, algebraMap C (MvPowerSeries (Fin n) C)
      (algebraMap (RatFunc Fq) C (Dk Fq a)⁻¹) *
        MvPowerSeries.X i ^ (qcard ^ a)
  let h : MvPowerSeries (Fin n) C := expX (Fq := Fq) (C := C) i - T
  let rootb : C → C := fun c => (iterateFrobeniusEquiv C p b).symm c
  have hrootb : ∀ c : C, (rootb c) ^ (p ^ b) = c := by
    intro c
    have hh := (iterateFrobeniusEquiv C p b).apply_symm_apply c
    have hh' : (iterateFrobeniusEquiv C p b) (rootb c) = c := hh
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at hh'
    exact hh' 
  let g : MvPowerSeries (Fin n) C := fun m => rootb (h ((p ^ b) • m))
  refine ⟨g, ?_⟩
  change h = g ^ (p ^ b)
  ext M
  change h M = (MvPowerSeries.coeff M) (g ^ (p ^ b))
  by_cases hdiv : ∀ j, p ^ b ∣ M j
  · let qM : Fin n →₀ ℕ := M.mapRange (· / p ^ b) (Nat.zero_div (p ^ b))
    have hM : (p ^ b) • qM = M := by
      ext j
      rw [Finsupp.nsmul_apply, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdiv j)
    rw [coeff_pow_pow_eq_of_smul p hM]
    have hcoeff : MvPowerSeries.coeff qM g = rootb (h M) := by
      change rootb (h ((p ^ b) • qM)) = rootb (h M)
      rw [hM]
    rw [hcoeff, hrootb]
  · obtain ⟨j, hj⟩ := not_forall.mp hdiv
    rw [coeff_pow_pow_eq_zero_of_not_dvd p (b := b) (g := g) hj]
    have hzero : h M = 0 := by
      by_cases hex : ∃ a : ℕ, M = Finsupp.single i (qcard ^ a)
      · obtain ⟨a, hMa⟩ := hex
        by_cases hlt : qcard ^ a < p ^ b
        · have haS : a ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hlt⟩
            have h1 : p ^ a ≤ qcard ^ a := by
              rw [hqcard, ← pow_mul]
              exact Nat.pow_le_pow_right hp_pos (Nat.le_mul_of_pos_left a f.pos)
            have h2 : p ^ a < p ^ b := lt_of_le_of_lt h1 hlt
            have hab : a < b := (Nat.pow_lt_pow_iff_right hp1).mp h2
            omega
          have hT : MvPowerSeries.coeff M T =
              algebraMap (RatFunc Fq) C (Dk Fq a)⁻¹ := by
            change MvPowerSeries.coeff M
              (∑ a' ∈ S, algebraMap C (MvPowerSeries (Fin n) C)
                (algebraMap (RatFunc Fq) C (Dk Fq a')⁻¹) *
                  MvPowerSeries.X i ^ (qcard ^ a')) = _
            rw [map_sum]
            rw [Finset.sum_eq_single a]
            · rw [coeff_const_mul_X_pow]
              simp [hMa]
            · intro a' _ hne
              rw [coeff_const_mul_X_pow]
              have hne' : M ≠ Finsupp.single i (qcard ^ a') := by
                intro hEq
                have hpow : qcard ^ a = qcard ^ a' := by
                  have hsingle := congrArg (fun v : Fin n →₀ ℕ => v i) (hMa.symm.trans hEq)
                  simpa using hsingle
                exact hne (Nat.pow_right_injective hq2 hpow).symm
              simp [hne']
            · intro hnot
              exact absurd haS hnot
          have hexpX : expX (Fq := Fq) (C := C) i M =
              algebraMap (RatFunc Fq) C (Dk Fq a)⁻¹ := by
            have hMi : M i = qcard ^ a := by
              rw [hMa]
              simp
            have hsingle : M = Finsupp.single i (M i) := by
              rw [hMi]
              exact hMa
            change (if M = Finsupp.single i (M i) then
              algebraMap (RatFunc Fq) C (expCoeff Fq (M i)) else 0) = _
            rw [if_pos hsingle, hMi, expCoeff_pow_card]
          change expX (Fq := Fq) (C := C) i M - MvPowerSeries.coeff M T = 0
          rw [hexpX, hT, sub_self]
        · exfalso
          have hpb_le : p ^ b ≤ qcard ^ a := le_of_not_gt hlt
          have hpb_dvd : p ^ b ∣ qcard ^ a := by
            rw [hqcard, ← pow_mul]
            rw [Nat.pow_dvd_pow_iff_le_right hp1]
            have hle : p ^ b ≤ p ^ ((f : ℕ) * a) := by
              rwa [hqcard, ← pow_mul] at hpb_le
            exact (Nat.pow_le_pow_iff_right hp1).mp hle
          apply hdiv
          intro j
          by_cases hji : j = i
          · subst hji
            rw [hMa]
            simpa using hpb_dvd
          · rw [hMa]
            simp [Finsupp.single_apply, hji]
      · have hT0 : MvPowerSeries.coeff M T = 0 := by
          change MvPowerSeries.coeff M
            (∑ a' ∈ S, algebraMap C (MvPowerSeries (Fin n) C)
              (algebraMap (RatFunc Fq) C (Dk Fq a')⁻¹) *
                MvPowerSeries.X i ^ (qcard ^ a')) = 0
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro a' _
          rw [coeff_const_mul_X_pow]
          have hne : M ≠ Finsupp.single i (qcard ^ a') := fun h => hex ⟨a', h⟩
          simp [hne]
        have hexp0 : expX (Fq := Fq) (C := C) i M = 0 := by
          change (if M = Finsupp.single i (M i) then
            algebraMap (RatFunc Fq) C (expCoeff Fq (M i)) else 0) = 0
          split_ifs with hsingle
          · by_cases hEx : ∃ a : ℕ, M i = Fintype.card Fq ^ a
            · obtain ⟨a, ha⟩ := hEx
              exfalso
              apply hex
              exact ⟨a, by rw [hsingle, ha]⟩
            · have hzeroCoeff : expCoeff Fq (M i) = 0 := by
                unfold expCoeff
                rw [dif_neg hEx]
              simp [hzeroCoeff]
          · simp
        change expX (Fq := Fq) (C := C) i M - MvPowerSeries.coeff M T = 0
        rw [hexp0, hT0, sub_self]
    exact hzero

/-- L3.3a-1. **Support argument in the ring.** A power series that is a `p^b`-th power in
`C⟦t⟧` for every `b` is a constant. (`g^{p^b}` has support in `p^b ℕ^h`, since `C` is perfect and
the characteristic is `p`.) -/
theorem mem_range_C_of_forall_pow_ring {h : ℕ} (f : MvPowerSeries (Fin h) C)
    (hf : ∀ b : ℕ, ∃ g : MvPowerSeries (Fin h) C, f = g ^ (p ^ b)) :
    ∃ c : C, f = MvPowerSeries.C c := by
  classical
  refine ⟨MvPowerSeries.constantCoeff f, ?_⟩
  ext M
  by_cases hM : M = 0
  · subst M
    simp
  · have hcoord : ∃ i : Fin h, M i ≠ 0 := by
      by_contra hn
      push_neg at hn
      exact hM (Finsupp.ext hn)
    obtain ⟨i, hi⟩ := hcoord
    have hpos : 0 < M i := Nat.pos_of_ne_zero hi
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (M i) hp1
    obtain ⟨g, hg⟩ := hf b
    have hcoeff : MvPowerSeries.coeff M f = 0 := by
      rw [hg]
      apply coeff_pow_pow_eq_zero_of_not_dvd p
      intro hdvd
      exact (not_le_of_gt hb) (Nat.le_of_dvd hpos hdvd)
    rw [hcoeff]
    simp [MvPowerSeries.coeff_C, hM]

/-- L3.3a-2. **From the fraction field to the ring.** If `y ∈ Frac C⟦t⟧` is a `p^b`-th power for
every `b`, then `y` lies in `C⟦t⟧`. Route: `C⟦t⟧` is integrally closed and `y^{p^b}`-roots are
integral over ... ; alternatively use a valuation-ring argument. Hard: strong agent. -/
theorem mem_ring_of_forall_pow {h : ℕ} (y : FractionRing (MvPowerSeries (Fin h) C))
    (hy : ∀ b : ℕ, ∃ z, y = z ^ (p ^ b)) :
    ∃ f : MvPowerSeries (Fin h) C,
      y = algebraMap (MvPowerSeries (Fin h) C) (FractionRing (MvPowerSeries (Fin h) C)) f ∧ ∀ b : ℕ, ∃ g : MvPowerSeries (Fin h) C,
      f = g ^ (p ^ b) := by
  exact InitialForm.E14main p y hy

/-- Helper for L3.3b: `monomial ε 1 = ∏ Xᵢ^{εᵢ}`. -/
lemma monomial_eq_prod_X {n : ℕ} (ε : Fin n → Fin p) :
    MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C)
      = ∏ i, MvPowerSeries.X i ^ (ε i : ℕ) := by
  have h1 : ∏ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) C) ^ (ε i : ℕ) =
      ∏ i, MvPowerSeries.monomial (Finsupp.single i (ε i : ℕ)) (1 : C) :=
    Finset.prod_congr rfl fun i _ => MvPowerSeries.X_pow_eq i _
  have hfs : Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ)) =
      ∑ i, Finsupp.single i (ε i : ℕ) := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h1, MvPowerSeries.prod_monomial, hfs]
  simp

/-- Helper for L3.3b-1: the ring-level independence. If `Σ_ε t^ε · a_ε^p = 0` then all `a_ε = 0`
(different `ε` live in different residue classes mod `p`). -/
lemma ring_monomials_independent {n : ℕ}
    (a : (Fin n → Fin p) → MvPowerSeries (Fin n) C)
    (h : ∑ ε : Fin n → Fin p, MvPowerSeries.monomial
      (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C) * a ε ^ p = 0) :
    ∀ ε, a ε = 0 := by
  classical
  intro ε0
  ext q
  rw [map_zero]
  set e : (Fin n → Fin p) → (Fin n →₀ ℕ) :=
    fun ε => Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ)) with he
  set m : Fin n →₀ ℕ := e ε0 + p • q with hm
  have h1 := congrArg (MvPowerSeries.coeff m) h
  rw [map_sum, map_zero] at h1
  rw [Finset.sum_eq_single ε0] at h1
  · have hle : e ε0 ≤ m := le_self_add
    rw [show MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun i => (ε0 i : ℕ))) (1 : C)
        = MvPowerSeries.monomial (e ε0) 1 from rfl,
      MvPowerSeries.coeff_monomial_mul, if_pos hle, one_mul,
      show m - e ε0 = p • q by rw [hm]; exact add_tsub_cancel_left _ _,
      coeff_pow_eq_of_smul p rfl] at h1
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp h1
  · intro ε _ hne
    rw [show MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C)
        = MvPowerSeries.monomial (e ε) 1 from rfl, MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨i, hi⟩ : ∃ i, ε i ≠ ε0 i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rw [one_mul]
      apply coeff_pow_eq_zero_of_not_dvd p (i := i)
      intro hdvd
      have hle_i : (ε i : ℕ) ≤ (e ε0 + p • q) i := by
        have := hle i; simpa [he, hm] using this
      have hval : (m - e ε) i = (ε0 i : ℕ) + p * q i - ε i := by
        simp [hm, he, Finsupp.tsub_apply]
      rw [hval] at hdvd
      have hmod : (ε i : ℕ) ≡ (ε0 i : ℕ) + p * q i [MOD p] := by
        have hle' : (ε i : ℕ) ≤ (ε0 i : ℕ) + p * q i := by simpa [he, hm] using hle_i
        exact (Nat.modEq_iff_dvd' hle').mpr hdvd
      have : (ε i : ℕ) % p = (ε0 i : ℕ) % p := by
        have := hmod
        unfold Nat.ModEq at this
        rw [this, Nat.add_mul_mod_self_left]
      rw [Nat.mod_eq_of_lt (ε i).2, Nat.mod_eq_of_lt (ε0 i).2] at this
      exact hi (Fin.ext this)
    · rfl
  · intro hnot
    exact absurd (Finset.mem_univ ε0) hnot

/-- L3.3b-1. The monomials `t^ε` (`εᵢ < p`) are independent over `L₀^p`. -/
theorem linearIndependent_monomials_frac {h : ℕ}
    [CharP (FractionRing (MvPowerSeries (Fin h) C)) p] :
    LinearIndependent (frobenius (FractionRing (MvPowerSeries (Fin h) C)) p).fieldRange
      (fun ε : Fin h → Fin p => algebraMap (MvPowerSeries (Fin h) C)
        (FractionRing (MvPowerSeries (Fin h) C))
        (∏ i, MvPowerSeries.X i ^ (ε i : ℕ))) := by
  classical
  set L := FractionRing (MvPowerSeries (Fin h) C) with hL
  rw [Fintype.linearIndependent_iff]
  intro g hg ε0
  -- write `g ε = (y ε)^p`
  have hy : ∀ ε, ∃ y : L, y ^ p = (g ε : L) := fun ε => by
    obtain ⟨y, hy⟩ := (g ε).2
    exact ⟨y, by simpa [frobenius_def] using hy⟩
  choose y hy using hy
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPowerSeries (Fin h) C)) (Finset.univ : Finset (Fin h → Fin p)) y
  choose a ha using fun ε => hb ε (Finset.mem_univ ε)
  have hb0 : algebraMap (MvPowerSeries (Fin h) C) L (b : MvPowerSeries (Fin h) C) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (nonZeroDivisors.ne_zero b.2)
  -- the relation in the ring
  have hsum : ∑ ε : Fin h → Fin p, MvPowerSeries.monomial
      (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C) * a ε ^ p = 0 := by
    apply IsFractionRing.injective (MvPowerSeries (Fin h) C) L
    rw [map_sum, map_zero]
    have hmon : ∀ ε : Fin h → Fin p, MvPowerSeries.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C)
        = ∏ i, MvPowerSeries.X i ^ (ε i : ℕ) := fun ε => monomial_eq_prod_X p ε
    have hterm : ∀ ε : Fin h → Fin p,
        algebraMap (MvPowerSeries (Fin h) C) L (MvPowerSeries.monomial
          (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C) * a ε ^ p) =
        algebraMap (MvPowerSeries (Fin h) C) L (b : MvPowerSeries (Fin h) C) ^ p *
          ((g ε : L) * algebraMap (MvPowerSeries (Fin h) C) L
            (∏ i, MvPowerSeries.X i ^ (ε i : ℕ))) := by
      intro ε
      rw [map_mul, map_pow, hmon, ha ε, Algebra.smul_def, mul_pow, ← hy ε]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have h0 : ∑ ε : Fin h → Fin p, (g ε : L) * algebraMap (MvPowerSeries (Fin h) C) L
        (∏ i, MvPowerSeries.X i ^ (ε i : ℕ)) = 0 := by simpa [Subfield.smul_def] using hg
    rw [h0, mul_zero]
  have haε := ring_monomials_independent p a hsum ε0
  have hy0 : y ε0 = 0 := by
    have := ha ε0
    rw [haε, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hb0
  apply Subtype.ext
  rw [← hy ε0, hy0]
  simp [(Fact.out : p.Prime).ne_zero]

/-- L3.3b-2. The monomials `t^ε` (`εᵢ < p`) span `L₀` over `L₀^p` (uses L3.1 for numerator and
denominator, and `1/b = b^{p−1}/b^p`). -/
theorem span_monomials_frac {h : ℕ} [CharP (FractionRing (MvPowerSeries (Fin h) C)) p] :
    Submodule.span (frobenius (FractionRing (MvPowerSeries (Fin h) C)) p).fieldRange
      (Set.range (fun ε : Fin h → Fin p => algebraMap (MvPowerSeries (Fin h) C)
        (FractionRing (MvPowerSeries (Fin h) C))
        (∏ i, MvPowerSeries.X i ^ (ε i : ℕ)))) = ⊤ := by
  classical
  set L := FractionRing (MvPowerSeries (Fin h) C) with hL
  set Fr := (frobenius L p).fieldRange with hFr
  set S := Submodule.span Fr
      (Set.range (fun ε : Fin h → Fin p => algebraMap (MvPowerSeries (Fin h) C) L
        (∏ i, MvPowerSeries.X i ^ (ε i : ℕ)))) with hS
  -- every power series lies in `S`
  have hring : ∀ f : MvPowerSeries (Fin h) C, algebraMap (MvPowerSeries (Fin h) C) L f ∈ S := by
    intro f
    obtain ⟨g, hg⟩ := exists_frobenius_decomposition p f
    rw [hg, map_sum]
    refine S.sum_mem fun ε _ => ?_
    have hmon : MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C)
        = ∏ i, MvPowerSeries.X i ^ (ε i : ℕ) := by
      have h1 : ∏ i, (MvPowerSeries.X i : MvPowerSeries (Fin h) C) ^ (ε i : ℕ) =
          ∏ i, MvPowerSeries.monomial (Finsupp.single i (ε i : ℕ)) (1 : C) :=
        Finset.prod_congr rfl fun i _ => MvPowerSeries.X_pow_eq i _
      have hfs : Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ)) =
          ∑ i, Finsupp.single i (ε i : ℕ) := by
        ext j
        simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [h1, MvPowerSeries.prod_monomial, hfs]
      simp
    rw [hmon, map_mul, map_pow]
    have hmem : algebraMap (MvPowerSeries (Fin h) C) L (g ε) ^ p ∈ Fr := ⟨_, rfl⟩
    have : algebraMap (MvPowerSeries (Fin h) C) L (∏ i, MvPowerSeries.X i ^ (ε i : ℕ)) *
        algebraMap (MvPowerSeries (Fin h) C) L (g ε) ^ p =
        (⟨_, hmem⟩ : Fr) • algebraMap (MvPowerSeries (Fin h) C) L (∏ i, MvPowerSeries.X i ^ (ε i : ℕ)) := by
      rw [mul_comm]; rfl
    rw [this]
    exact S.smul_mem _ (Submodule.subset_span ⟨ε, rfl⟩)
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPowerSeries (Fin h) C) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb0' : algebraMap (MvPowerSeries (Fin h) C) L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hb0
  have hp1 : p = (p - 1) + 1 := by have := (Fact.out : p.Prime).pos; omega
  have hmem : (algebraMap (MvPowerSeries (Fin h) C) L b ^ p)⁻¹ ∈ Fr := by
    refine Fr.inv_mem ⟨_, rfl⟩
  have key : algebraMap (MvPowerSeries (Fin h) C) L a / algebraMap (MvPowerSeries (Fin h) C) L b =
      (⟨_, hmem⟩ : Fr) • algebraMap (MvPowerSeries (Fin h) C) L (a * b ^ (p - 1)) := by
    show _ = (algebraMap (MvPowerSeries (Fin h) C) L b ^ p)⁻¹ * _
    rw [map_mul, map_pow]
    have hpb : algebraMap (MvPowerSeries (Fin h) C) L b ^ p =
        algebraMap (MvPowerSeries (Fin h) C) L b * algebraMap (MvPowerSeries (Fin h) C) L b ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
    rw [hpb]
    have : algebraMap (MvPowerSeries (Fin h) C) L b ^ (p - 1) ≠ 0 := pow_ne_zero _ hb0'
    field_simp
  rw [key]
  exact S.smul_mem _ (hring _)

/-- L3.3a. In `L₀ = Frac C⟦t₁,…,t_h⟧`, an element that is a `p^b`-th power for every `b` is a
constant. -/
theorem mem_range_of_forall_pow {h : ℕ} (y : FractionRing (MvPowerSeries (Fin h) C))
    (hy : ∀ b : ℕ, ∃ z, y = z ^ (p ^ b)) :
    ∃ c : C, y = algebraMap C (FractionRing (MvPowerSeries (Fin h) C)) c := by
  obtain ⟨f, hyf, hf⟩ := mem_ring_of_forall_pow p y hy
  obtain ⟨c, hc⟩ := mem_range_C_of_forall_pow_ring p f hf
  refine ⟨c, ?_⟩
  rw [hyf, hc]
  rfl

/-- L3.3b. `[L₀ : L₀^p] = p^h` for `L₀ = Frac C⟦t₁,…,t_h⟧`. -/
theorem finrank_over_frobenius_range {h : ℕ}
    [CharP (FractionRing (MvPowerSeries (Fin h) C)) p] :
    Module.finrank (frobenius (FractionRing (MvPowerSeries (Fin h) C)) p).fieldRange
      (FractionRing (MvPowerSeries (Fin h) C)) = p ^ h := by
  classical
  have hli := linearIndependent_monomials_frac (C := C) p (h := h)
  have hsp := span_monomials_frac (C := C) p (h := h)
  let bs := Module.Basis.mk hli (le_of_eq hsp.symm)
  rw [Module.finrank_eq_card_basis bs]
  simp

/-- L3.6. The coefficientwise `E(Xᵢ)` agrees with Mathlib's substitution of `Xᵢ` into the
one-variable Carlitz exponential. -/
theorem expX_eq_subst {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (RatFunc Fq) C]
    {n : ℕ} (i : Fin n) :
    expX (Fq := Fq) (C := C) i = PowerSeries.subst (MvPowerSeries.X i) (carlitzExp Fq) := by
  classical
  ext m
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X i)]
  by_cases hm : m = Finsupp.single i (m i)
  · rw [finsum_eq_single _ (m i)]
    · rw [MvPowerSeries.coeff_apply, MvPowerSeries.coeff_X_pow, if_pos hm]
      rw [Algebra.smul_def, mul_one, carlitzExp, PowerSeries.coeff_mk]
      change (if m = Finsupp.single i (m i) then
        algebraMap (RatFunc Fq) C (expCoeff Fq (m i)) else 0) = _
      rw [if_pos hm]
    · intro d hd
      have hne : m ≠ Finsupp.single i d := by
        intro h
        apply hd
        have := congrArg (fun v : Fin n →₀ ℕ => v i) (hm.symm.trans h)
        simpa using this.symm
      rw [MvPowerSeries.coeff_X_pow]
      simp [hne]
  · have hsum0 : (∑ᶠ d : ℕ, (PowerSeries.coeff d) (carlitzExp Fq) •
        ((MvPowerSeries.coeff m) (MvPowerSeries.X i ^ d) : C)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      have hne : m ≠ Finsupp.single i d := by
        intro h
        apply hm
        rw [h]
        simp
      rw [MvPowerSeries.coeff_X_pow, if_neg hne, smul_zero]
    rw [hsum0]
    change (if m = Finsupp.single i (m i) then
      algebraMap (RatFunc Fq) C (expCoeff Fq (m i)) else 0) = 0
    rw [if_neg hm]
end CarlitzAxSchanuel.Bridge
