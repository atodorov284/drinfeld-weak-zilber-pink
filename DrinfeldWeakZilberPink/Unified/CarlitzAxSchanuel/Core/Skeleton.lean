module

public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Interfaces
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Field.Leaves
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Bridge.Leaves
public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Bridge.Normalization

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Layer L1: the field-level core (ms §2), split into tasks

Goal document `goals/carlitz-ax-schanuel/README.md`, tasks L1.3–L1.7.

Setting: `C` is algebraically closed of characteristic `p`, `L ⊇ C` is a field, `g : Fin r → L`
are generators, and `K = C(g)` is an intermediate field. An element of the inverse limit
`K̂ = lim K/K^{p^b}` is a sequence `s : ℕ → K` with `s (b+1) − s b ∈ K^{p^b}` for `b ≥ 1`. Index 0
is unused. `H` (ms §2) consists of the sequences with `s b ∈ L^{p^b}`.
-/

namespace CarlitzAxSchanuel.Core

open SkewSeries

variable {C : Type*} [Field C] {p : ℕ} [Fact p.Prime] [CharP C p]
variable {L : Type*} [Field L] [Algebra C L] [CharP L p]

/-- Truncated evaluation of an operator row `A` on `g`: `Σᵢ Σ_{t<N} (Aᵢ)_t gᵢ^{p^t}`.
These are the partial sums `S_N` of ms Lemma `finite`. -/
def evalTrunc {r : ℕ} (A : Fin r → SkewSeries C p) (g : Fin r → L) (N : ℕ) : L :=
  ∑ i, ∑ t ∈ Finset.range N, algebraMap C L ((A i).coeff t) * g i ^ (p ^ t)

/-- A polynomial row annihilates `g`. -/
def PolyAnnihilates {r : ℕ} (P : Fin r → SkewSeries C p) (g : Fin r → L) : Prop :=
  ∃ N, (∀ i, ∀ t ≥ N, (P i).coeff t = 0) ∧ evalTrunc P g N = 0

/-- `y` is a `p^b`-th power of an element of `K`. -/
def IsPowIn (K : IntermediateField C L) (b : ℕ) (y : L) : Prop := ∃ z ∈ K, y = z ^ (p ^ b)

/-- Membership in `H ⊆ K̂` (ms §2): a compatible sequence in `K` whose terms are `p^b`-th
powers in `L`. -/
def InH (K : IntermediateField C L) (s : ℕ → K) : Prop :=
  (∀ b ≥ 1, IsPowIn (p := p) K b ((s (b + 1) : L) - s b)) ∧
    ∀ b ≥ 1, ∃ z : L, (s b : L) = z ^ (p ^ b)

omit [CharP C p] in
/-- **E6e helper.** For a sequence in `H`, the difference `s (b+1) - s 1` is a `p`-th
power of an element of `K`. This transports its first differential from level `b+1` back to level
one. -/
theorem InH.sub_one_isPowIn_one (K : IntermediateField C L) (s : ℕ → K)
    (hs : InH (p := p) K s) (b : ℕ) :
    IsPowIn (p := p) K 1 ((s (b + 1) : L) - s 1) := by
  classical
  induction b with
  | zero =>
      refine ⟨0, K.zero_mem, ?_⟩
      simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | succ b ih =>
      obtain ⟨z, hzK, hz⟩ := hs.1 (b + 1) (by omega)
      let x : K := (⟨z, hzK⟩ : K) ^ (p ^ b)
      obtain ⟨y, hyK, hy⟩ := ih
      have hy' : (s (b + 1) : L) - s 1 = y ^ p := by simpa [pow_one] using hy
      have hx : ((x : K) : L) ^ p = z ^ (p ^ (b + 1)) := by
        simp [x, ← pow_mul, pow_succ]
      have hadd : ((x : L) + y) ^ p = ((x : K) : L) ^ p + y ^ p := by
        simpa [pow_one] using (add_pow_char_pow (x : L) y p 1)
      refine ⟨(x : L) + y, K.toSubfield.add_mem x.2 hyK, ?_⟩
      · calc
          ((s (b + 2) : L) - s 1) =
              ((s (b + 2) : L) - s (b + 1)) +
                ((s (b + 1) : L) - s 1) := by ring
          _ = ((x : K) : L) ^ p + (y : L) ^ p := by rw [hz, hx, hy']
          _ = ((x : L) + y) ^ p := hadd.symm
          _ = ((x : L) + y) ^ (p ^ 1) := by simp

/-- **E6e helper.** Every derivation of `K/C` gives the same coordinate on `s (b+1)` as on
`s 1`; this is the differential transport used when passing from the `L^{p^b}` relation to the
coordinates in `L^d`. -/
theorem InH.derivation_sub_one_eq (K : IntermediateField C L) (s : ℕ → K)
    (hs : InH (p := p) K s) (b : ℕ) (D : Derivation C K K) :
    D (s (b + 1)) = D (s 1) := by
  haveI hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  obtain ⟨z, hzK, hz⟩ := InH.sub_one_isPowIn_one (p := p) K s hs b
  let w : K := ⟨z, hzK⟩
  have hsub : s (b + 1) - s 1 = w ^ p := by
    apply Subtype.ext
    change ((s (b + 1) : K) : L) - s 1 = (w : L) ^ p
    simpa [w, pow_one] using hz
  have hpow : D (w ^ p) = 0 := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  have hD := congrArg D hsub
  rw [map_sub, hpow, sub_eq_zero] at hD
  exact hD

/-- **E6e helper.** A finite linear dependence over a subfield remains a dependence after an
`F`-linear map into an `L`-vector space, when `F ⊆ L`; the coefficients are sent through
`algebraMap F L`. -/
theorem not_linearIndependent_after_scalarExtension
    {F L W V : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V] [Module L V]
    [IsScalarTower F L V] {r : ℕ} (u : Fin r → W) (f : W →ₗ[F] V)
    (hdep : ¬ LinearIndependent F u) :
    ¬ LinearIndependent L (fun i => f (u i)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, i, hci⟩ := hdep
  intro hli
  have hsumV : ∑ j, c j • f (u j) = 0 := by
    have := congrArg f hsum
    simpa only [map_sum, map_smul, map_zero] using this
  have hsumL : ∑ j, algebraMap F L (c j) • f (u j) = 0 := by
    simpa only [IsScalarTower.algebraMap_smul] using hsumV
  have hzero := (Fintype.linearIndependent_iff.mp hli) (fun j => algebraMap F L (c j)) hsumL i
  apply hci
  exact (algebraMap F L).injective (by simpa using hzero)

/-- Helper for L1.3a: in characteristic `p`, `(-1)^p = -1`. -/
private lemma neg_one_pow_prime {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] :
    (-1 : L) ^ p = -1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with hp2 | hpodd
  · subst hp2
    have hneg : (-1 : L) = 1 := by
      rw [neg_one_eq_one_iff]
      exact ringChar.eq L 2
    rw [hneg, one_pow]
  · exact Odd.neg_one_pow hpodd

/-- Helper for L1.3a: in characteristic `p`, `(-1)^(p^b) = -1`. -/
private lemma neg_one_pow_prime_pow {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (b : ℕ) : (-1 : L) ^ (p ^ b) = -1 := by
  induction b with
  | zero => simp
  | succ b ih =>
      rw [pow_succ, pow_mul, ih, neg_one_pow_prime]

/-- Helper for L1.3a: in characteristic `p`, `(-z)^(p^b) = -z^(p^b)`. -/
private lemma neg_pow_prime_pow {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    (z : L) (b : ℕ) : (-z) ^ (p ^ b) = - z ^ (p ^ b) := by
  rw [neg_pow, neg_one_pow_prime_pow b]
  ring

/-- Helper for L1.3a: every element of an algebraically closed field has a `p^b`-th root. -/
private lemma exists_root_pow_prime_pow {C : Type*} [Field C] [IsAlgClosed C] (p : ℕ)
    [Fact p.Prime] (c : C) (b : ℕ) : ∃ r : C, r ^ (p ^ b) = c := by
  exact IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos b)

/-- Helper for L1.3a: the `p^b`-th power map is additive in characteristic `p`. -/
private lemma sum_pow_prime_pow {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    {ι : Type*} (s : Finset ι) (f : ι → L) (b : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ b) = ∑ i ∈ s, (f i) ^ (p ^ b) := by
  rw [← iterateFrobenius_def p b, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iterateFrobenius_def]

/-- **L1.3a. Graph rows give elements of `H`.** Under `FieldData`, the `j`-th row
`[F_j, −e_j]` gives `b ↦ Σᵢ Σ_{t<b} (F j i)_t uᵢ^{p^t} − Fu j`, which lies in `H`
(the terms are in `K = C(u, Fu)` by construction). -/
theorem graphRow_mem_H [IsAlgClosed C] {n m h : ℕ} {F : Matrix (Fin m) (Fin n) (SkewSeries C p)}
    {u : Fin n → L} {Fu : Fin m → L} (hD : FieldData F L u Fu h)
    (K : IntermediateField C L) (hu : ∀ i, u i ∈ K) (hFu : ∀ j, Fu j ∈ K) (j : Fin m) :
    ∃ s : ℕ → K, InH (p := p) K s ∧ ∀ b, (s b : L) =
      ∑ i, ∑ t ∈ Finset.range b, algebraMap C L ((F j i).coeff t) * u i ^ (p ^ t) - Fu j := by
  let A : ℕ → L := fun b =>
    ∑ i, ∑ t ∈ Finset.range b, algebraMap C L ((F j i).coeff t) * u i ^ (p ^ t)
  let expr : ℕ → L := fun b => A b - Fu j
  have hexpr_mem : ∀ b, expr b ∈ K := by
    intro b
    apply K.toSubfield.sub_mem
    · apply K.toSubfield.sum_mem
      intro i _
      apply K.toSubfield.sum_mem
      intro t _
      exact K.toSubfield.mul_mem (K.algebraMap_mem _) (K.toSubfield.pow_mem (hu i) _)
    · exact hFu j
  let s : ℕ → K := fun b => ⟨expr b, hexpr_mem b⟩
  refine ⟨s, ?_, ?_⟩
  · constructor
    · intro b hb
      have hA : A (b + 1) = A b + ∑ i, algebraMap C L ((F j i).coeff b) * u i ^ (p ^ b) := by
        simp only [A]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_range_succ]
      have hdiff : ((s (b + 1) : K) : L) - (s b : L) =
          ∑ i, algebraMap C L ((F j i).coeff b) * u i ^ (p ^ b) := by
        change expr (b + 1) - expr b = _
        simp only [expr]
        rw [hA]
        ring
      have hrootC : ∀ i, ∃ r : C, r ^ (p ^ b) = (F j i).coeff b :=
        fun i => exists_root_pow_prime_pow p ((F j i).coeff b) b
      choose r hr using hrootC
      let zL : L := ∑ i, algebraMap C L (r i) * u i
      have hzL_mem : zL ∈ K := by
        apply K.toSubfield.sum_mem
        intro i _
        exact K.toSubfield.mul_mem (K.algebraMap_mem _) (hu i)
      refine ⟨zL, hzL_mem, ?_⟩
      rw [hdiff]
      rw [show zL ^ (p ^ b) = ∑ i, (algebraMap C L (r i) * u i) ^ (p ^ b) from by
        rw [sum_pow_prime_pow Finset.univ (fun i => algebraMap C L (r i) * u i) b]]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, ← map_pow, hr i]
    · intro b hb
      obtain ⟨z, hz⟩ := hD.compat j b
      refine ⟨-z, ?_⟩
      change expr b = (-z) ^ (p ^ b)
      rw [neg_pow_prime_pow]
      simp only [expr, A]
      rw [← hz]
      ring
  · intro b
    rfl

/-- **L1.4b. Stabilization (pure linear algebra).** Vectors `v : Fin r → (Fin d → L)` that are
dependent over every member of a decreasing chain of subfields `F_b ⊇ C`, with `⋂ F_b = C`, are
dependent over `C`. Route: a maximal independent subfamily over `F_b` stabilizes (rank is bounded
and nondecreasing in `b`); the unique coefficients for the remaining vectors lie in every `F_b`. -/
theorem not_linearIndependent_of_chain {rv dv : ℕ} (v : Fin rv → (Fin dv → L))
    (F : ℕ → Subfield L) (hanti : Antitone F)
    (hC : ∀ b, Set.range (algebraMap C L) ⊆ F b)
    (hint : ∀ y : L, (∀ b, y ∈ F b) → y ∈ Set.range (algebraMap C L))
    (hdep : ∀ b, ¬ LinearIndependent (F b) v) : ¬ LinearIndependent C v := by
  classical
  intro hCind
  -- `Dep F' I`: a nontrivial relation with coefficients in `F'` supported on `I`
  let Dep : Subfield L → Finset (Fin rv) → Prop := fun F' I =>
    ∃ g : Fin rv → L, (∀ i, g i ∈ F') ∧ (∀ i, i ∉ I → g i = 0) ∧ (∑ i, g i • v i = 0) ∧
      ∃ i, g i ≠ 0
  have hDepMono : ∀ (F1 F2 : Subfield L) (I : Finset (Fin rv)), F1 ≤ F2 → Dep F1 I → Dep F2 I := by
    rintro F1 F2 I hle ⟨g, hg1, hg2, hg3, hg4⟩
    exact ⟨g, fun i => hle (hg1 i), hg2, hg3, hg4⟩
  have hdepUniv : ∀ b, Dep (F b) Finset.univ := by
    intro b
    have h := hdep b
    rw [Fintype.linearIndependent_iff] at h
    push Not at h
    obtain ⟨g, hg, i, hi⟩ := h
    refine ⟨fun j => (g j : L), fun j => (g j).2, fun j hj => absurd (Finset.mem_univ j) hj, hg, i, ?_⟩
    simpa using hi
  let Pn : ℕ → Prop := fun n => ∃ b, ∃ I : Finset (Fin rv), I.card = n ∧ ¬ Dep (F b) I
  have hP0 : Pn 0 := ⟨0, ∅, by simp, by
    rintro ⟨g, _, hg2, _, i, hi⟩
    exact hi (hg2 i (by simp))⟩
  have hm : Pn (Nat.findGreatest Pn rv) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨b0, I, hIcard, hIndep⟩ := hm
  obtain ⟨k, hkI⟩ : ∃ k, k ∉ I := by
    by_contra h
    push Not at h
    have : I = Finset.univ := Finset.eq_univ_of_forall h
    exact hIndep (this ▸ hdepUniv b0)
  have hIb : ∀ b ≥ b0, ¬ Dep (F b) I := fun b hb hd => hIndep (hDepMono _ _ _ (hanti hb) hd)
  have hins : ∀ b ≥ b0, Dep (F b) (insert k I) := by
    intro b hb
    by_contra hnd
    have hcard : (insert k I).card = Nat.findGreatest Pn rv + 1 := by
      rw [Finset.card_insert_of_notMem hkI, hIcard]
    have hle : Nat.findGreatest Pn rv + 1 ≤ rv := by
      have := Finset.card_le_univ (insert k I)
      simpa [hcard] using this
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle ⟨b, insert k I, hcard, hnd⟩
  have hrel : ∀ b, ∃ c : Fin rv → L, b ≥ b0 → ((∀ i, c i ∈ F b) ∧
      (∀ i, i ∉ insert k I → c i = 0) ∧ c k = 1 ∧ ∑ i, c i • v i = 0) := by
    intro b
    by_cases hb : b ≥ b0
    · obtain ⟨g, hg1, hg2, hg3, i0, hi0⟩ := hins b hb
      have hgk : g k ≠ 0 := by
        intro h0
        apply hIb b hb
        refine ⟨g, hg1, ?_, hg3, i0, hi0⟩
        intro i hi
        by_cases hik : i = k
        · subst hik; exact h0
        · exact hg2 i (by simp [hik, hi])
      refine ⟨fun i => (g k)⁻¹ * g i, fun _ => ⟨fun i => (F b).mul_mem ((F b).inv_mem (hg1 k)) (hg1 i),
        fun i hi => by simp [hg2 i hi], by simp [hgk], ?_⟩⟩
      have : ∑ i, ((g k)⁻¹ * g i) • v i = (g k)⁻¹ • ∑ i, g i • v i := by
        rw [Finset.smul_sum]; simp [mul_smul]
      rw [this, hg3, smul_zero]
    · exact ⟨0, fun h => absurd h hb⟩
  choose c hc using hrel
  have huniq : ∀ b ≥ b0, ∀ i, c b i = c b0 i := by
    intro b hb
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hc b hb
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hc b0 le_rfl
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    apply hIndep
    refine ⟨fun i => c b i - c b0 i, fun i => (F b0).sub_mem (hanti hb (hc1 i)) (hd1 i), ?_, ?_,
      i0, sub_ne_zero.mpr hi0⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik; simp [hc3, hd3]
      · have : i ∉ insert k I := by simp [hik, hi]
        simp [hc2 i this, hd2 i this]
    · simp only [sub_smul, Finset.sum_sub_distrib, hc4, hd4, sub_zero]
  have hmem : ∀ i, c b0 i ∈ Set.range (algebraMap C L) := by
    intro i
    apply hint
    intro b
    by_cases hb : b ≥ b0
    · rw [← huniq b hb i]; exact (hc b hb).1 i
    · exact hanti (le_of_lt (not_le.mp hb)) ((hc b0 le_rfl).1 i)
  choose a ha using hmem
  have hsum : ∑ i, a i • v i = 0 := by
    funext j
    have h := congrFun (hc b0 le_rfl).2.2.2 j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ha i]
  have := Fintype.linearIndependent_iff.mp hCind a hsum k
  have h1 := (hc b0 le_rfl).2.2.1
  rw [← ha k, this, map_zero] at h1
  exact zero_ne_one h1


/-- **L1.4c. Kähler differentials are detected by p-basis derivations.** For a p-basis `t` of
`K` (f.g. over perfect `C`) and derivations `derⱼ` with `derⱼ tᵢ = δᵢⱼ`, an element of `Ω_{K/C}`
killed by all the induced `K`-linear maps is zero. (`Ω_{K/C}` is spanned by the `d tᵢ`, because
`K = K^p[t]` and `d` kills `K^p`.) -/
theorem kaehler_eq_zero_of_derivations [IsAlgClosed C] (K : IntermediateField C L) {d : ℕ}
    (t : Fin d → K) (ht : CarlitzAxSchanuel.Field.IsPBasis K p t)
    (der : Fin d → Derivation C K K) (hder : ∀ i j, der j (t i) = if i = j then 1 else 0)
    (ω : Ω[K⁄C]) (hω : ∀ j, (KaehlerDifferential.linearMapEquivDerivation C K).symm (der j) ω = 0) :
    ω = 0 := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  set N : Submodule K Ω[K⁄C] :=
    Submodule.span K (Set.range fun i => KaehlerDifferential.D C K (t i)) with hN
  let S : Subring K :=
    { carrier := {x | KaehlerDifferential.D C K x ∈ N}
      mul_mem' := fun {x y} hx hy => by
        have : KaehlerDifferential.D C K (x * y) = x • KaehlerDifferential.D C K y +
            y • KaehlerDifferential.D C K x := Derivation.leibniz _ _ _
        show KaehlerDifferential.D C K (x * y) ∈ N
        rw [this]
        exact N.add_mem (N.smul_mem _ hy) (N.smul_mem _ hx)
      one_mem' := by
        show KaehlerDifferential.D C K 1 ∈ N
        rw [Derivation.map_one_eq_zero]; exact N.zero_mem
      add_mem' := fun {x y} hx hy => by
        show KaehlerDifferential.D C K (x + y) ∈ N
        rw [map_add]; exact N.add_mem hx hy
      zero_mem' := by
        show KaehlerDifferential.D C K 0 ∈ N
        rw [map_zero]; exact N.zero_mem
      neg_mem' := fun {x} hx => by
        show KaehlerDifferential.D C K (-x) ∈ N
        rw [map_neg]; exact N.neg_mem hx }
  have hpow : ∀ y : K, y ^ p ∈ S := by
    intro y
    show KaehlerDifferential.D C K (y ^ p) ∈ N
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
    exact N.zero_mem
  have hSall : ∀ x : K, KaehlerDifferential.D C K x ∈ N := by
    intro x
    have hx : x ∈ Submodule.span (frobenius K p).fieldRange
        (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) := by rw [ht.2]; trivial
    have : x ∈ S := by
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨e, rfl⟩ := hz
        refine Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _
        show KaehlerDifferential.D C K (t i) ∈ N
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact S.zero_mem
      | add u v _ _ hu hv => exact S.add_mem hu hv
      | smul c u _ hu =>
        obtain ⟨y, hy⟩ := c.2
        have hc : (c : K) ∈ S := by rw [← hy]; exact hpow y
        exact S.mul_mem hc hu
    exact this
  have hω' : ω ∈ N := by
    have : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D C K)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    exact (Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hSall x)) this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hω'
  have hcj : ∀ j, c j = 0 := by
    intro j
    have := hω j
    rw [← hc, map_sum] at this
    simp only [map_smul, KaehlerDifferential.linearMapEquivDerivation_symm_apply,
      Derivation.liftKaehlerDifferential_comp_D, hder, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  rw [← hc]
  simp [hcj]

/-- Helper for L1.4d (E5). -/
theorem common_denominator {C K : Type*} [Field C] [Field K] [Algebra C K] {n : ℕ} (s : Fin n → K)
    {ι : Type*} [Fintype ι] (a : ι → K) (ha : ∀ i, a i ∈ IntermediateField.adjoin C (Set.range s)) :
    ∃ (Q : MvPolynomial (Fin n) C) (P : ι → MvPolynomial (Fin n) C),
      MvPolynomial.aeval s Q ≠ 0 ∧ ∀ i, a i * MvPolynomial.aeval s Q = MvPolynomial.aeval s (P i) := by
  classical
  have h1 : ∀ i, ∃ r q : MvPolynomial (Fin n) C, MvPolynomial.aeval s q ≠ 0 ∧
      a i = MvPolynomial.aeval s r / MvPolynomial.aeval s q := by
    intro i
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_range_iff C s (a i)).mp (ha i)
    by_cases hq : MvPolynomial.aeval s q = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [h, hq]; simp
    · exact ⟨r, q, hq, h⟩
  choose r q hq hr using h1
  refine ⟨∏ i, q i, fun i => r i * ∏ j ∈ Finset.univ.erase i, q j, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  · rw [map_mul, map_prod, hr i, ← Finset.mul_prod_erase Finset.univ (fun j => MvPolynomial.aeval s (q j)) (Finset.mem_univ i)]
    field_simp [hq i]
    rw [map_prod]

/-- Helper for L1.4d (E5). -/
theorem L0indep {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ) [Fact p.Prime]
    [CharP C p] [PerfectRing C p] [CharP K p] {n : ℕ} (s : Fin n → K)
    (hs : AlgebraicIndependent C s) (a : (Fin n → Fin p) → K)
    (ha : ∀ ε, a ε ∈ IntermediateField.adjoin C (Set.range s))
    (h : ∑ ε : Fin n → Fin p, a ε ^ p * ∏ i, s i ^ (ε i : ℕ) = 0) : ∀ ε, a ε = 0 := by
  classical
  obtain ⟨Q, P, hQ, hP⟩ := common_denominator (C := C) s a ha
  have h1 : ∑ ε : Fin n → Fin p, MvPolynomial.aeval s (P ε) ^ p * ∏ i, s i ^ (ε i : ℕ) = 0 := by
    have : ∀ ε, MvPolynomial.aeval s (P ε) ^ p * ∏ i, s i ^ (ε i : ℕ) =
        (MvPolynomial.aeval s Q) ^ p * (a ε ^ p * ∏ i, s i ^ (ε i : ℕ)) := by
      intro ε; rw [← hP ε, mul_pow]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, h, mul_zero]
  have h2 : MvPolynomial.aeval s (∑ ε : Fin n → Fin p, P ε ^ p * ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) C) ^ (ε i : ℕ)) = 0 := by
    simpa [map_sum, map_mul, map_pow, map_prod, MvPolynomial.aeval_X] using h1
  have h3 := hs (h2.trans (map_zero (MvPolynomial.aeval s)).symm)
  let φ : MvPolynomial (Fin n) C →+* MvPowerSeries (Fin n) C := MvPolynomial.coeToMvPowerSeries.ringHom
  have hφ : ∀ f : MvPolynomial (Fin n) C, φ f = (f : MvPowerSeries (Fin n) C) := fun f => rfl
  have h4 : ∑ ε : Fin n → Fin p, MvPowerSeries.monomial
      (Finsupp.equivFunOnFinite.symm (fun i => (ε i : ℕ))) (1 : C) *
        ((P ε : MvPowerSeries (Fin n) C)) ^ p = 0 := by
    have := congrArg φ h3
    simp only [map_sum, map_mul, map_pow, map_prod, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [CarlitzAxSchanuel.Bridge.monomial_eq_prod_X p ε]
    simp only [hφ, MvPolynomial.coe_X]
    ring
  have h5 := CarlitzAxSchanuel.Bridge.ring_monomials_independent p (fun ε => (P ε : MvPowerSeries (Fin n) C)) h4
  intro ε
  have hP0 : P ε = 0 := (by simpa using h5 ε)
  have := hP ε
  rw [hP0, map_zero] at this
  exact (mul_eq_zero.mp this).resolve_right hQ

/-- Helper for L1.4d (E5). -/
theorem E5indep {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ) [Fact p.Prime]
    [CharP C p] [PerfectRing C p] [CharP K p] {n : ℕ} (s : Fin n → K)
    (hs : AlgebraicIndependent C s)
    [Algebra.IsSeparable (IntermediateField.adjoin C (Set.range s)) K] :
    LinearIndependent (frobenius K p).fieldRange
      (fun e : Fin n → Fin p => ∏ i, s i ^ (e i : ℕ)) := by
  classical
  set L0 := IntermediateField.adjoin C (Set.range s) with hL0
  haveI : CharP L0 p := (RingHom.charP_iff (algebraMap L0 K) (algebraMap L0 K).injective p).mpr ‹_›
  haveI : ExpChar L0 p := ExpChar.prime (Fact.out)
  have hsL : ∀ i, s i ∈ L0 := fun i => IntermediateField.subset_adjoin C _ ⟨i, rfl⟩
  have hML : ∀ e : Fin n → Fin p, ∏ i, s i ^ (e i : ℕ) ∈ L0 := fun e =>
    L0.toSubfield.prod_mem fun i _ => L0.toSubfield.pow_mem (hsL i) _
  rw [Fintype.linearIndependent_iff]
  intro c hc ε0
  have hy : ∀ ε, ∃ y : K, y ^ p = (c ε : K) := fun ε => by
    obtain ⟨y, hy⟩ := (c ε).2
    exact ⟨y, by simpa [frobenius_def] using hy⟩
  choose y hy using hy
  let V : Submodule L0 K := Submodule.span L0 (Set.range y)
  haveI : FiniteDimensional L0 V := FiniteDimensional.span_of_finite L0 (Set.finite_range y)
  let bV := Module.finBasis L0 V
  let u : Fin (Module.finrank L0 V) → K := fun j => (bV j : K)
  have hu : LinearIndependent L0 u := bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hpu : LinearIndependent L0 (fun j => u j ^ p) := by
    simpa using hu.map_pow_expChar_pow_of_isSeparable p 1
  let a : (Fin n → Fin p) → Fin (Module.finrank L0 V) → L0 := fun ε j =>
    bV.repr ⟨y ε, Submodule.subset_span ⟨ε, rfl⟩⟩ j
  have hyexp : ∀ ε, y ε = ∑ j, (a ε j : L0) • u j := by
    intro ε
    have := bV.sum_repr ⟨y ε, Submodule.subset_span ⟨ε, rfl⟩⟩
    have h2 := congrArg (fun z : V => (z : K)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm
  have hcexp : ∀ ε, (c ε : K) = ∑ j, (a ε j : K) ^ p * u j ^ p := by
    intro ε
    rw [← hy ε, hyexp ε, sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_pow]
    rfl
  set γ : Fin (Module.finrank L0 V) → L0 := fun j =>
    ∑ ε, (a ε j) ^ p * ⟨∏ i, s i ^ (ε i : ℕ), hML ε⟩ with hγ
  have hsum0 : ∑ j, γ j • (u j ^ p) = 0 := by
    have h1 : ∑ ε, (c ε : K) * ∏ i, s i ^ (ε i : ℕ) = 0 := by simpa [Subfield.smul_def] using hc
    rw [← h1]
    simp_rw [hcexp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hγ, Algebra.smul_def, map_sum, map_mul, map_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [IntermediateField.algebraMap_apply]
    ring
  have hγ0 := Fintype.linearIndependent_iff.mp hpu γ hsum0
  have ha0 : ∀ j ε, (a ε j : K) = 0 := by
    intro j
    have hj : ∑ ε, (a ε j : K) ^ p * ∏ i, s i ^ (ε i : ℕ) = 0 := by
      have := congrArg (fun z : L0 => (z : K)) (hγ0 j)
      simpa [hγ] using this
    exact L0indep p s hs (fun ε => (a ε j : K)) (fun ε => (a ε j).2) hj
  have hy0 : y ε0 = 0 := by
    rw [hyexp ε0]
    exact Finset.sum_eq_zero fun j _ => by
      have : a ε0 j = 0 := Subtype.ext (ha0 j ε0)
      rw [this, zero_smul]
  apply Subtype.ext
  rw [← hy ε0, hy0]
  simp [(Fact.out : p.Prime).ne_zero]

/-- Helper for L1.4d (E5). -/
theorem E5span {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ) [Fact p.Prime]
    [CharP C p] [PerfectRing C p] [CharP K p] {n : ℕ} (s : Fin n → K)
    [Algebra.IsSeparable (IntermediateField.adjoin C (Set.range s)) K] :
    Submodule.span (frobenius K p).fieldRange
      (Set.range (fun e : Fin n → Fin p => ∏ i, s i ^ (e i : ℕ))) = ⊤ := by
  classical
  set F := (frobenius K p).fieldRange with hF
  have hpow : ∀ i, ∃ a : F, algebraMap F K a = s i ^ p := fun i => ⟨⟨s i ^ p, s i, rfl⟩, rfl⟩
  haveI : CharP F p := (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective p).mpr ‹_›
  apply CarlitzAxSchanuel.Field.span_monomials_of_field_generators (F := F) p s hpow
  -- adjoin F (range s) = ⊤
  set L0 := IntermediateField.adjoin C (Set.range s) with hL0
  set M := IntermediateField.adjoin F (Set.range s) with hM
  have hCM : ∀ c : C, algebraMap C K c ∈ M.toSubfield := fun c =>
    M.algebraMap_mem ⟨algebraMap C K c, CarlitzAxSchanuel.Field.algebraMap_mem_frobenius_fieldRange p c⟩
  let M' : IntermediateField C K := M.toSubfield.toIntermediateField hCM
  have hL0M : L0 ≤ M' := by
    rw [hL0, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
  have hL0M2 : ∀ l : L0, algebraMap L0 K l ∈ M.toSubfield := fun l => hL0M l.2
  let M'' : IntermediateField L0 K := M.toSubfield.toIntermediateField hL0M2
  have htop : IntermediateField.adjoin L0 ((· ^ p) '' (Set.univ : Set K)) = ⊤ := by
    have := IntermediateField.adjoin_eq_adjoin_pow_expChar_pow_of_isSeparable L0 K (Set.univ : Set K) p 1
    simpa [IntermediateField.adjoin_univ, pow_one] using this.symm
  have hle : IntermediateField.adjoin L0 ((· ^ p) '' (Set.univ : Set K)) ≤ M'' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, -, rfl⟩
    exact M.algebraMap_mem ⟨x ^ p, x, rfl⟩
  rw [htop] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField L0 K))

/-- Helper for L1.4d (E5). -/
theorem finrank_of_pBasis {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {d : ℕ}
    {t : Fin d → K} (ht : CarlitzAxSchanuel.Field.IsPBasis K p t) :
    Module.finrank (frobenius K p).fieldRange K = p ^ d := by
  let bs := Module.Basis.mk ht.1 (le_of_eq ht.2.symm)
  rw [Module.finrank_eq_card_basis bs]
  simp


/-- **L1.4d. Length of a p-basis is the transcendence degree** (`K = C(g)` f.g. over perfect `C`).
The hypothesis `hK` was added after LemmaFinch's counterexample (msg 557): an algebraically closed `K` is perfect, so the
empty family is a p-basis while `trdeg = 1`.
Route: a separating transcendence basis is a p-basis (Mathlib: separable generation over perfect
fields), and all p-bases have the same length `log_p [K : K^p]`. -/
theorem pBasis_length_eq_trdeg [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g)) {d d' : ℕ}
    (t : Fin d → K) (ht : CarlitzAxSchanuel.Field.IsPBasis K p t)
    (t' : Fin d' → K) (ht' : IsTranscendenceBasis C t') : d = d' := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  have hfg : (⊤ : IntermediateField C K).FG := by
    rw [IntermediateField.fg_top_iff, IntermediateField.essFiniteType_iff, hK]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g)
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨S, hSt, hSsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField C K
  let e := S.equivFin
  let s : Fin S.card → K := fun i => (e.symm i : K)
  have hrange : Set.range s = (S : Set K) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [s]⟩
  have hsi : AlgebraicIndependent C s := by
    have := hSt.1.comp (fun i : Fin S.card => e.symm i) e.symm.injective
    exact this
  haveI hsep : Algebra.IsSeparable (IntermediateField.adjoin C (Set.range s)) K := by
    rw [hrange]; exact hSsep
  have hpb : CarlitzAxSchanuel.Field.IsPBasis K p s := ⟨E5indep (C := C) p s hsi, E5span (C := C) p s⟩
  have h1 := finrank_of_pBasis p hpb
  have h2 := finrank_of_pBasis p ht
  have hdS : d = S.card := by
    have : p ^ d = p ^ S.card := h2.symm.trans h1
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le this
  have hcard := hSt.lift_cardinalMk_eq ht'
  have hd' : S.card = d' := by
    simpa using hcard
  omega


/-- Helper for E6a/E6b: a p-basis of length `d` gives `dim_K Ω_{K/C} = d` (`C` perfect). -/
theorem finrank_kaehler_of_pBasis {C K : Type*} [Field C] [Field K] [Algebra C K] (p : ℕ)
    [Fact p.Prime] [CharP C p] [PerfectRing C p] [CharP K p] {d : ℕ} {t : Fin d → K}
    (ht : CarlitzAxSchanuel.Field.IsPBasis K p t) : Module.finrank K (Ω[K⁄C]) = d := by
  classical
  set N : Submodule K Ω[K⁄C] :=
    Submodule.span K (Set.range fun i => KaehlerDifferential.D C K (t i)) with hN
  let S : Subring K :=
    { carrier := {x | KaehlerDifferential.D C K x ∈ N}
      mul_mem' := fun {x y} hx hy => by
        have : KaehlerDifferential.D C K (x * y) = x • KaehlerDifferential.D C K y +
            y • KaehlerDifferential.D C K x := Derivation.leibniz _ _ _
        show KaehlerDifferential.D C K (x * y) ∈ N
        rw [this]
        exact N.add_mem (N.smul_mem _ hy) (N.smul_mem _ hx)
      one_mem' := by
        show KaehlerDifferential.D C K 1 ∈ N
        rw [Derivation.map_one_eq_zero]; exact N.zero_mem
      add_mem' := fun {x y} hx hy => by
        show KaehlerDifferential.D C K (x + y) ∈ N
        rw [map_add]; exact N.add_mem hx hy
      zero_mem' := by
        show KaehlerDifferential.D C K 0 ∈ N
        rw [map_zero]; exact N.zero_mem
      neg_mem' := fun {x} hx => by
        show KaehlerDifferential.D C K (-x) ∈ N
        rw [map_neg]; exact N.neg_mem hx }
  have hpow : ∀ y : K, y ^ p ∈ S := by
    intro y
    show KaehlerDifferential.D C K (y ^ p) ∈ N
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
    exact N.zero_mem
  have hSall : ∀ x : K, KaehlerDifferential.D C K x ∈ N := by
    intro x
    have hx : x ∈ Submodule.span (frobenius K p).fieldRange
        (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) := by rw [ht.2]; trivial
    have : x ∈ S := by
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨e, rfl⟩ := hz
        refine Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _
        show KaehlerDifferential.D C K (t i) ∈ N
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact S.zero_mem
      | add u v _ _ hu hv => exact S.add_mem hu hv
      | smul c u _ hu =>
        obtain ⟨y, hy⟩ := c.2
        have hc : (c : K) ∈ S := by rw [← hy]; exact hpow y
        exact S.mul_mem hc hu
    exact this
  have hspan : N = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation]
    exact Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hSall x)
  choose der hder1 hder0 using fun j : Fin d => CarlitzAxSchanuel.Field.exists_derivation_pBasis (C := C) (K := K) p ht j
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D C K (t i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg ((KaehlerDifferential.linearMapEquivDerivation C K).symm (der j)) hc
    rw [map_sum, map_zero] at this
    have h1 : ∀ i, (KaehlerDifferential.linearMapEquivDerivation C K).symm (der j)
        (c i • KaehlerDifferential.D C K (t i)) = c i * der j (t i) := by
      intro i
      rw [map_smul]
      simp [KaehlerDifferential.linearMapEquivDerivation_symm_apply,
        Derivation.liftKaehlerDifferential_comp_D]
    simp only [h1] at this
    rw [Finset.sum_eq_single j] at this
    · simpa [hder1 j] using this
    · intro i _ hij
      rw [hder0 j i hij, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  let bs := Module.Basis.mk hli (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis bs]
  simp

/-- Helper for E6b: finite p-degree gives a p-basis. -/
theorem exists_pBasis_of_finrank {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {h' : ℕ}
    (hp' : Module.finrank (frobenius K p).fieldRange K = p ^ h') :
    ∃ (d : ℕ) (t : Fin d → K), CarlitzAxSchanuel.Field.IsPBasis K p t := by
  classical
  set F := (frobenius K p).fieldRange with hF
  haveI : CharP F p := (RingHom.charP_iff (algebraMap F K) (algebraMap F K).injective p).mpr ‹_›
  haveI : FiniteDimensional F K :=
    Module.finite_of_finrank_pos (by rw [hp']; exact pow_pos (Fact.out : p.Prime).pos _)
  let b := Module.finBasis F K
  have hex : ∃ d, ∃ t : Fin d → K, Submodule.span F
      (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) = ⊤ := by
    refine ⟨_, fun i => b i, ?_⟩
    apply CarlitzAxSchanuel.Field.span_monomials_of_field_generators (F := F) p (fun i => b i)
    · intro i; exact ⟨⟨b i ^ p, b i, rfl⟩, rfl⟩
    · rw [eq_top_iff]
      intro x _
      rw [← b.sum_repr x]
      refine IntermediateField.sum_mem _ fun i _ => ?_
      refine IntermediateField.smul_mem _ (IntermediateField.subset_adjoin F (Set.range fun i => b i) ⟨i, rfl⟩)
  obtain ⟨t, ht⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, t, CarlitzAxSchanuel.Field.linearIndependent_monomials_of_minimal p t ht ?_, ht⟩
  intro d' hd' t' ht'
  exact Nat.find_min hex hd' ⟨t', ht'⟩


include p in
/-- **E6a. `dim Ω = trdeg` for finitely generated fields.** For `K = C(g)` over a perfect `C` with a
transcendence basis of size `d`, `dim_K Ω_{K/C} = d`. Route: p-basis (L1.1a-1, E5) plus E4 (the
`d tᵢ` span) and E3 (dual derivations make them independent). -/
theorem finrank_kaehler_eq_trdeg [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g)) {d : ℕ}
    (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t) :
    Module.finrank K (Ω[K⁄C]) = d := by
  classical
  obtain ⟨t', ht'⟩ := hd
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  have hfg : (⊤ : IntermediateField C K).FG := by
    rw [IntermediateField.fg_top_iff, IntermediateField.essFiniteType_iff, hK]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g)
  obtain ⟨d0, t0, ht0⟩ := CarlitzAxSchanuel.Field.exists_pBasis p hfg
  have hd0 : d0 = d := pBasis_length_eq_trdeg g K hK t0 ht0 t' ht'
  subst hd0
  exact finrank_kaehler_of_pBasis p ht0

/-- **E6b. `dim Ω = p-degree`.** If `[L : L^p] = p^{h'}` and `C ⊆ L` is perfect, then
`dim_L Ω_{L/C} = h'`. (A p-basis `τ` of `L` gives the basis `dτᵢ`; C ⊆ L^p.) Applied to
`L^{p^b} ≅ L` (Frobenius) this is the rank statement of ms Lemma `differential`. -/
theorem finrank_kaehler_eq_pdeg [IsAlgClosed C] {h' : ℕ}
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h') :
    Module.finrank L (Ω[L⁄C]) = h' := by
  obtain ⟨d, t, ht⟩ := exists_pBasis_of_finrank p hp'
  have h1 := finrank_of_pBasis p ht
  have : d = h' := Nat.pow_right_injective (Fact.out : p.Prime).two_le (h1.symm.trans hp')
  rw [← this]
  exact finrank_kaehler_of_pBasis p ht

/-- **E6c. `d` kills `p`-th powers.** -/
theorem kaehlerD_pow_char (x : L) : KaehlerDifferential.D C L (x ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]

/-- **E18f. Generators contain a transcendence basis.** If every algebraically independent
subfamily of the finite family `v` has fewer than `N` elements, then `C(v)` has a transcendence
basis of size `< N`. (Mathlib: `exists_isTranscendenceBasis'` / bases inside spanning sets.) -/
theorem exists_small_transcendenceBasis {ι : Type*} [Fintype ι] (v : ι → L) (N : ℕ)
    (hsmall : ∀ s : Finset ι, AlgebraicIndependent C (fun i : s => v i) → s.card < N) :
    ∃ (d : ℕ) (t : Fin d → IntermediateField.adjoin C (Set.range v)),
      d < N ∧ IsTranscendenceBasis C t := by
  classical
  set K' := IntermediateField.adjoin C (Set.range v) with hK'
  let g : ι → K' := fun i => ⟨v i, IntermediateField.subset_adjoin C _ ⟨i, rfl⟩⟩
  have hgen : IntermediateField.adjoin C (Set.range g) = ⊤ := by
    apply IntermediateField.map_injective K'.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    have : (K'.val ∘ g) = v := rfl
    rw [this]
    ext x
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C (Set.range g)) K' := by
    rw [hgen]
    exact ⟨fun x => isAlgebraic_algebraMap (R := (⊤ : IntermediateField C K')) (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField C K'))⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin C (Set.range g)) K' := by
    open scoped IntermediateField.algebraAdjoinAdjoin in exact (IntermediateField.isAlgebraic_adjoin_iff_top).mp this
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := C) (Set.range g)
  haveI : Finite t := (Set.finite_range g).subset hts |>.to_subtype
  haveI : Fintype t := Fintype.ofFinite t
  have hex : ∀ x : t, ∃ i, g i = x.1 := fun x => by
    obtain ⟨i, hi⟩ := hts x.2
    exact ⟨i, hi⟩
  choose idx hidx using hex
  have hinj : Function.Injective idx := fun x y h => Subtype.ext (by rw [← hidx x, ← hidx y, h])
  let S : Finset ι := Finset.univ.image idx
  let e0 : t ≃ S := Equiv.ofInjective idx hinj |>.trans (Equiv.subtypeEquivRight (by intro i; simp [S]))
  have hge : ∀ i : S, g i = (e0.symm i : K') := by
    intro i
    have h1 : idx (e0.symm i) = i.1 := congrArg Subtype.val (e0.apply_symm_apply i)
    rw [← h1]; exact hidx _
  have hSind : AlgebraicIndependent C (fun i : S => g i) := by
    have := ht.1.comp (fun i : S => (e0.symm i : t)) e0.symm.injective
    convert this using 1
    funext i
    exact hge i
  have hSv : AlgebraicIndependent C (fun i : S => v i) :=
    hSind.map' (f := K'.val) K'.val.injective
  have hcard := hsmall S hSv
  have hc : S.card = Fintype.card t := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr e0).symm
  let eF : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  refine ⟨Fintype.card t, fun i => (eF.symm i : K'), by omega, ?_⟩
  exact (isTranscendenceBasis_equiv (R := C) eF.symm (f := ((↑) : t → K'))).mpr ht


/-- **E6d. Rank–nullity dependence** (pure linear algebra). Vectors in the kernel of a linear map
from a `d`-dimensional space whose image has dimension `≥ h'` are dependent when `r > d − h'`. -/
theorem not_linearIndependent_of_ker {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] (f : V →ₗ[F] W) {d h' r : ℕ}
    (hV : Module.finrank F V = d) (himg : h' ≤ Module.finrank F (LinearMap.range f))
    (v : Fin r → V) (hker : ∀ k, f (v k) = 0) (hr : d < r + h') : ¬ LinearIndependent F v := by
  intro hli
  let v' : Fin r → LinearMap.ker f := fun k => ⟨v k, hker k⟩
  have hli' : LinearIndependent F v' := LinearIndependent.of_comp (LinearMap.ker f).subtype hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  simp only [Fintype.card_fin] at h1
  omega

/-- **E18a. The `C⟦τ⟧` action on sequences**: `(B·s)_b = Σ_{t<b} B_t · s_{b−t}^{p^t}`. -/
def actSeq (K : IntermediateField C L) (B : SkewSeries C p) (s : ℕ → K) : ℕ → K :=
  fun b => ∑ t ∈ Finset.range b, algebraMap C K (B.coeff t) * s (b - t) ^ (p ^ t)

/-- **E18a-1. The action preserves `H`.** Route: `(B·s)_{b+1} − (B·s)_b = B_b s₁^{p^b} +
Σ_{t<b} B_t (s_{b+1−t} − s_{b−t})^{p^t}`; `B_b ∈ C = C^{p^b}` (perfect) and the differences lie in
`K^{p^{b−t}}`. The `L^{p^b}` condition holds termwise. -/
theorem actSeq_mem_H [IsAlgClosed C] (K : IntermediateField C L) (B : SkewSeries C p) (s : ℕ → K)
    (hs : InH (p := p) K s) : InH (p := p) K (actSeq K B s) := by
  classical
  obtain ⟨hdiff, hpow⟩ := hs
  have hroot : ∀ (c : C) (b : ℕ), ∃ r : C, r ^ (p ^ b) = c := fun c b =>
    exists_root_pow_prime_pow p c b
  have hKC : ∀ c : C, ((algebraMap C K c : K) : L) = algebraMap C L c := fun c => rfl
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · -- differences
    have hw : ∀ t : ℕ, ∃ z : L, t < b → z ∈ K ∧
        ((s (b - t + 1) : K) : L) - (s (b - t) : K) = z ^ (p ^ (b - t)) := by
      intro t
      by_cases ht : t < b
      · obtain ⟨z, hzK, hz⟩ := hdiff (b - t) (by omega)
        exact ⟨z, fun _ => ⟨hzK, hz⟩⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose w hw using hw
    have hr : ∀ t : ℕ, ∃ r : C, r ^ (p ^ b) = B.coeff t := fun t => hroot _ b
    choose r hr using hr
    refine ⟨∑ t ∈ Finset.range b, algebraMap C L (r t) * w t +
      algebraMap C L (r b) * (s 1 : L), ?_, ?_⟩
    · refine K.toSubfield.add_mem (K.toSubfield.sum_mem fun t ht => ?_)
        (K.toSubfield.mul_mem (K.algebraMap_mem _) (s 1).2)
      exact K.toSubfield.mul_mem (K.algebraMap_mem _) (hw t (Finset.mem_range.mp ht)).1
    · simp only [actSeq]
      push_cast
      rw [Finset.sum_range_succ (fun t => algebraMap C L (B.coeff t) * ((s (b + 1 - t) : K) : L) ^ p ^ t) b]
      have key : ∀ t ∈ Finset.range b,
          algebraMap C L (B.coeff t) * ((s (b + 1 - t) : K) : L) ^ p ^ t -
            algebraMap C L (B.coeff t) * ((s (b - t) : K) : L) ^ p ^ t =
          (algebraMap C L (r t) * w t) ^ p ^ b := by
        intro t ht
        have htb : t < b := Finset.mem_range.mp ht
        obtain ⟨_, hwt⟩ := hw t htb
        have h1 : b + 1 - t = b - t + 1 := by omega
        rw [h1, ← mul_sub, ← hr t, map_pow, mul_pow]
        congr 1
        rw [← sub_pow_char_pow, hwt, ← pow_mul, ← pow_add, Nat.sub_add_cancel htb.le]
      rw [add_pow_char_pow, sum_pow_prime_pow (Finset.range b) _ b]
      have h2 : b + 1 - b = 1 := by omega
      rw [h2, add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_congr rfl key, ← hr b, map_pow, mul_pow]
  · have hz : ∀ t : ℕ, ∃ z : L, t < b → ((s (b - t) : K) : L) = z ^ (p ^ (b - t)) := by
      intro t
      by_cases ht : t < b
      · obtain ⟨z, hz⟩ := hpow (b - t) (by omega)
        exact ⟨z, fun _ => hz⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose z hz using hz
    have hr : ∀ t : ℕ, ∃ r : C, r ^ (p ^ b) = B.coeff t := fun t => hroot _ b
    choose r hr using hr
    refine ⟨∑ t ∈ Finset.range b, algebraMap C L (r t) * z t, ?_⟩
    simp only [actSeq]
    push_cast
    rw [sum_pow_prime_pow (Finset.range b) _ b]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htb : t < b := Finset.mem_range.mp ht
    rw [hz t htb, ← hr t, map_pow, mul_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel htb.le]

/-! ### E6 split (claude-formal, 2026-12-18)

Fix `b ≥ 1`, `F_b = L^{p^b}` (`frobField b`) and `K_b = K ⊓ F_b`. E6e-2 gives a p-basis `t` of
`K_b` of length `d`, with dual derivations `∂ᵢ` (E3). E6e-3 gives an `F_b`-linear map
`f : F_b^d → Ω_{F_b/C}` of rank `≥ h'` killing `(∂ᵢ x)ᵢ` for `x ∈ K_b ∩ L^{p^{b+1}}`. For
`w_k = s_k(b+1)` this is the case, so E6d makes the `(∂ᵢ w_k)ᵢ` dependent over `F_b`; E6e-1 turns
`(∂ᵢ w_k)ᵢ` into `(der_j w_k)_j = (der_j s_k(1))_j` (`InH.derivation_sub_one_eq`) by a fixed
`L`-linear map, which keeps the dependence. -/

/-- **E6e-0.** `L^{p^b}` as an intermediate field over the perfect `C`. -/
def frobField [IsAlgClosed C] (b : ℕ) : IntermediateField C L :=
  { (iterateFrobenius L p b).fieldRange with
    algebraMap_mem' := fun c => by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos b)
      exact ⟨algebraMap C L r, by rw [iterateFrobenius_def, ← map_pow, hr]⟩ }

/-- A derivation into an `E`-module vanishing on a p-basis vanishes. -/
theorem derivation_eq_zero_of_pBasis {E M : Type*} [Field E] [Algebra C E] [CharP E p]
    [AddCommGroup M] [Module E M] [Module C M] [IsScalarTower C E M] {d : ℕ} {t : Fin d → E}
    (ht : CarlitzAxSchanuel.Field.IsPBasis E p t) (D : Derivation C E M)
    (hD : ∀ i, D (t i) = 0) (x : E) : D x = 0 := by
  classical
  have hpow : ∀ y : E, D (y ^ p) = 0 := by
    intro y
    rw [Derivation.leibniz_pow]
    have : ((p : ℕ) : E) = 0 := CharP.cast_eq_zero E p
    rw [← Nat.cast_smul_eq_nsmul E, this, zero_smul]
  have hmono : ∀ e : Fin d → Fin p, D (∏ i, t i ^ (e i : ℕ)) = 0 := by
    intro e
    refine Finset.prod_induction _ (fun y => D y = 0) ?_ ?_ ?_
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact D.map_one_eq_zero
    · intro i _
      rw [Derivation.leibniz_pow, hD i, smul_zero, smul_zero]
  have hx : x ∈ Submodule.span (frobenius E p).fieldRange
      (Set.range (fun e : Fin d → Fin p => ∏ i, t i ^ (e i : ℕ))) := by
    rw [ht.2]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨e, rfl⟩ := hy
      exact hmono e
  | zero => exact D.map_zero
  | add y z _ _ hy hz => rw [D.map_add, hy, hz, add_zero]
  | smul c y _ hy =>
      obtain ⟨c, hc⟩ := c
      obtain ⟨w, rfl⟩ := hc
      show D ((frobenius E p w) * y) = 0
      rw [Derivation.leibniz, hy, smul_zero, zero_add, frobenius_def, hpow, smul_zero]


/-- **E6e-1. Derivations are determined by a p-basis:** `D x = Σᵢ ∂ᵢ x • D tᵢ` (both sides are
derivations agreeing on `t`; derivations kill `E^p`, and `E = E^p[t]`, `IsPBasis`). -/
theorem derivation_eq_sum_pBasis {E M : Type*} [Field E] [Algebra C E] [CharP E p]
    [AddCommGroup M] [Module E M] [Module C M] [IsScalarTower C E M] {d : ℕ} {t : Fin d → E}
    (ht : CarlitzAxSchanuel.Field.IsPBasis E p t) (der : Fin d → Derivation C E E)
    (hder : ∀ i j, der j (t i) = if i = j then 1 else 0) (D : Derivation C E M) (x : E) :
    D x = ∑ i, der i x • D (t i) := by
  classical
  let D' : Derivation C E M := D - ∑ i, (LinearMap.toSpanSingleton E M (D (t i))).compDer (der i)
  have hval : ∀ y, D' y = D y - ∑ i, der i y • D (t i) := by
    intro y
    show (D - _) y = _
    rw [Derivation.sub_apply, ← Derivation.coeFnAddMonoidHom_apply (∑ i, _), map_sum,
      Finset.sum_apply]
    rfl
  have hD' : ∀ j, D' (t j) = 0 := by
    intro j
    rw [hval]
    simp only [hder, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq]
    simp
  have := derivation_eq_zero_of_pBasis ht D' hD' x
  rwa [hval, sub_eq_zero] at this

/-- **E6e-2a-1.** `gᵢ^{p^b} ∈ K ⊓ L^{p^b}`. -/
theorem gpow_mem_inf [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g)) (b : ℕ)
    (i : Fin rg) : g i ^ (p ^ b) ∈ K ⊓ frobField (C := C) (L := L) (p := p) b := by
  refine ⟨?_, ?_⟩
  · rw [hK]
    have hg : g i ∈ IntermediateField.adjoin C (Set.range g) :=
      IntermediateField.subset_adjoin C (Set.range g) ⟨i, rfl⟩
    have hpow := (IntermediateField.adjoin C (Set.range g)).pow_mem hg ((p ^ b : ℕ) : ℤ)
    rwa [zpow_natCast] at hpow
  · refine ⟨g i, ?_⟩
    rw [iterateFrobenius_def]

/-- **E6e-2a-2.** `x^{p^b} ∈ C(g^{p^b})` for `x ∈ K = C(g)` (Frobenius^b maps `C(g)` onto
`C^{p^b}(g^{p^b}) = C(g^{p^b})`, `C` perfect). -/
theorem pow_mem_adjoin_gpow [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g)) (b : ℕ)
    (x : L) (hx : x ∈ K) :
    x ^ (p ^ b) ∈ IntermediateField.adjoin C (Set.range fun i => g i ^ (p ^ b)) := by
  let A : IntermediateField C L := IntermediateField.adjoin C (Set.range fun i => g i ^ (p ^ b))
  have hxA : x ∈ IntermediateField.adjoin C (Set.range g) := by rwa [← hK]
  refine IntermediateField.adjoin_induction (F := C) (s := Set.range g)
    (motive := fun y _ => y ^ (p ^ b) ∈ A) ?_ ?_ ?_ ?_ ?_ hxA
  · rintro y ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin C (Set.range fun i => g i ^ (p ^ b)) ⟨i, rfl⟩
  · intro c
    rw [← map_pow]
    exact A.algebraMap_mem (c ^ (p ^ b))
  · intro y z hy hz ihy ihz
    rw [show (y + z) ^ (p ^ b) = y ^ (p ^ b) + z ^ (p ^ b) by
      simpa only [iterateFrobenius_def] using map_add (iterateFrobenius L p b) y z]
    exact A.add_mem ihy ihz
  · intro y hy ihy
    rw [show y⁻¹ ^ (p ^ b) = (y ^ (p ^ b))⁻¹ by
      simpa only [iterateFrobenius_def] using map_inv₀ (iterateFrobenius L p b) y]
    exact A.inv_mem ihy
  · intro y z hy hz ihy ihz
    rw [mul_pow]
    exact A.mul_mem ihy ihz

/-- **E6e-2a-3. Squeezed intermediate fields are finitely generated.** If `A ≤ B ≤ K`, `A` and `K`
are finitely generated and `x^{p^e} ∈ A` for all `x ∈ K`, then `K/A` is finite, hence so is `B/A`,
and `B` is finitely generated. -/
theorem fg_of_squeeze (A B K : IntermediateField C L) (hAB : A ≤ B) (hBK : B ≤ K) (hA : A.FG)
    (hK : K.FG) (e : ℕ) (hpow : ∀ x ∈ K, x ^ (p ^ e) ∈ A) : B.FG := by
  classical
  have hAK : A ≤ K := le_trans hAB hBK
  obtain ⟨s, hs⟩ := hK
  have hint : ∀ x ∈ K, IsIntegral (↥A) x := by
    intro x hx
    refine ⟨Polynomial.X ^ (p ^ e) - Polynomial.C (⟨x ^ (p ^ e), hpow x hx⟩ : A), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp
  have hadj : IntermediateField.adjoin (↥A) (s : Set L) =
      IntermediateField.extendScalars hAK := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      show x ∈ (K : Set L)
      rw [← hs]
      exact IntermediateField.subset_adjoin C _ hx
    · intro x hx
      have hxK : x ∈ K := by simpa using hx
      have hle : IntermediateField.adjoin C (s : Set L) ≤
          (IntermediateField.adjoin (↥A) (s : Set L)).restrictScalars C := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        show y ∈ (IntermediateField.adjoin (↥A) (s : Set L) : Set L)
        exact IntermediateField.subset_adjoin (↥A) _ hy
      have hx' := hle (by rw [hs]; exact hxK)
      simpa using hx'
  have hfin : FiniteDimensional (↥A) (IntermediateField.extendScalars hAK) := by
    rw [← hadj]
    have : Finite ((s : Finset L) : Set L) :=
      Set.finite_coe_iff.mpr (Finset.finite_toSet s)
    exact IntermediateField.finiteDimensional_adjoin (S := (s : Set L))
      (fun x hx => hint x (by rw [← hs]; exact IntermediateField.subset_adjoin C _ hx))
  let K' : IntermediateField (↥A) L := IntermediateField.extendScalars hAK
  let B' : IntermediateField (↥A) L := IntermediateField.extendScalars hAB
  let SK : Submodule (↥A) L := K'.toSubalgebra.toSubmodule
  let SB : Submodule (↥A) L := B'.toSubalgebra.toSubmodule
  have hfinK : FiniteDimensional (↥A) SK := hfin
  have hle : SB ≤ SK := by
    intro x hx
    simp only [SK, SB, Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra] at hx ⊢
    exact hBK hx
  have hfinB : FiniteDimensional (↥A) SB := Submodule.finiteDimensional_of_le hle
  letI : Algebra (↥A) (↥B) := (IntermediateField.inclusion hAB).toAlgebra
  haveI : IsScalarTower C (↥A) (↥B) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      apply Subtype.ext
      change (algebraMap C L) c = ((IntermediateField.inclusion hAB (algebraMap C (↥A) c) : ↥B) : L)
      rw [IntermediateField.coe_inclusion]
      rfl)
  haveI : Module.Finite (↥A) (↥B) := hfinB
  haveI : Algebra.EssFiniteType C (↥A) := (IntermediateField.essFiniteType_iff).mpr hA
  haveI : Algebra.EssFiniteType (↥A) (↥B) := inferInstance
  haveI : Algebra.EssFiniteType C (↥B) :=
    Algebra.EssFiniteType.comp (R := C) (S := ↥A) (T := ↥B)
  exact (IntermediateField.essFiniteType_iff).mp (by assumption)

/-- **E6e-2a. `K_b` is finitely generated.** `C(g^{p^b}) ⊆ K_b ⊆ K` and `K` is finite over
`C(g^{p^b})` (each `gᵢ` is a root of `X^{p^b} − gᵢ^{p^b}`), so `K_b` is finite over `C(g^{p^b})`;
adjoin a basis. *asm*: E6e-2a-1/2/3 with `A = C(g^{p^b})`, then enumerate a finite generating
set. -/
theorem fg_inf_frobField [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g)) (b : ℕ) :
    ∃ (rg' : ℕ) (g' : Fin rg' → L),
      K ⊓ frobField (C := C) (L := L) (p := p) b = IntermediateField.adjoin C (Set.range g') := by
  classical
  let A : IntermediateField C L :=
    IntermediateField.adjoin C (Set.range fun i => g i ^ (p ^ b))
  let B : IntermediateField C L :=
    K ⊓ frobField (C := C) (L := L) (p := p) b
  have hAB : A ≤ B := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y ⟨i, rfl⟩
    exact gpow_mem_inf (C := C) (L := L) (p := p) g K hK b i
  have hBK : B ≤ K := inf_le_left
  have hA : A.FG := IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  have hKfg : K.FG := by
    rw [hK]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g)
  have hpow : ∀ x ∈ K, x ^ (p ^ b) ∈ A := fun x hx =>
    pow_mem_adjoin_gpow (C := C) (L := L) (p := p) g K hK b x hx
  have hBfg : B.FG :=
    fg_of_squeeze (C := C) (L := L) (p := p) A B K hAB hBK hA hKfg b hpow
  obtain ⟨s, hs⟩ := hBfg
  let e := s.equivFin
  let g' : Fin s.card → L := fun i => (e.symm i : L)
  have hrange : Set.range g' = (s : Set L) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [g', e]⟩
  refine ⟨s.card, g', ?_⟩
  rw [hrange]
  exact hs.symm

/-- Helper (E6e-2b): coefficientwise Frobenius twist commutes with evaluation:
`aeval (x^{p^b}) (Q.map frobenius^b) = (aeval x Q)^{p^b}`. -/
private lemma aeval_map_iterateFrobenius {F E : Type*} [Field F] [Field E] [Algebra F E]
    [CharP F p] [CharP E p] [PerfectField F] {ι : Type*} (x : ι → E) (b : ℕ)
    (Q : MvPolynomial ι F) :
    MvPolynomial.aeval (fun i => x i ^ (p ^ b)) (Q.map (iterateFrobeniusEquiv F p b).toRingHom) =
      (MvPolynomial.aeval x Q) ^ (p ^ b) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
      rw [show (iterateFrobeniusEquiv F p b).toRingHom c = (iterateFrobeniusEquiv F p b) c from rfl,
        iterateFrobeniusEquiv_def, map_pow]
  | add q r hq hr =>
      rw [map_add, map_add, map_add, hq, hr]
      exact (add_pow_char_pow (MvPolynomial.aeval x q) (MvPolynomial.aeval x r) p b).symm
  | mul_X q i hq =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, hq]
      rw [mul_pow]

/-- Helper (E6e-2b): algebraic independence is preserved by `p^b`-th powers when the base field is perfect. -/
private lemma algebraicIndependent_pow_frobenius {F E : Type*} [Field F] [Field E] [Algebra F E]
    [CharP F p] [CharP E p] [PerfectField F] {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent F x) (b : ℕ) :
    AlgebraicIndependent F (fun i => x i ^ (p ^ b)) := by
  rw [algebraicIndependent_iff] at hx ⊢
  intro P hP
  set σ := iterateFrobeniusEquiv F p b with hσ
  have hP' : P = (P.map σ.symm.toRingHom).map σ.toRingHom := by
    rw [MvPolynomial.map_map]
    ext m
    simp [MvPolynomial.coeff_map, hσ]
  have h1 : MvPolynomial.aeval (fun i => x i ^ (p ^ b)) P =
      (MvPolynomial.aeval x (P.map σ.symm.toRingHom)) ^ (p ^ b) := by
    conv_lhs => rw [hP']
    exact aeval_map_iterateFrobenius x b (P.map σ.symm.toRingHom)
  rw [h1] at hP
  have h2 : MvPolynomial.aeval x (P.map σ.symm.toRingHom) = 0 := by
    exact eq_zero_of_pow_eq_zero hP
  have h3 := hx _ h2
  rw [hP', h3, map_zero]

/-- **E6e-2b. A transcendence basis of `K_b` of size `d`:** `t^{p^b}` for a transcendence basis
`t` of `K` (algebraically independent as `C` is perfect; `K_b ⊆ K` is algebraic over
`C(t) ⊇ C(t^{p^b})`; `AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic`). -/
theorem exists_trBasis_inf [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    {d : ℕ} (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t) (b : ℕ) :
    ∃ t : Fin d → ↥(K ⊓ frobField (C := C) (L := L) (p := p) b), IsTranscendenceBasis C t := by
    classical
    obtain ⟨t, ht⟩ := hd
    let Kb : IntermediateField C L := K ⊓ frobField (C := C) (L := L) (p := p) b
    let tb : Fin d → ↥Kb := fun i =>
      ⟨(t i : L) ^ (p ^ b), by
        rw [IntermediateField.mem_inf]
        refine ⟨?_, ?_⟩
        · change (((t i : K) ^ (p ^ b) : K) : L) ∈ K
          exact ((t i : K) ^ (p ^ b)).2
        · change (t i : L) ^ (p ^ b) ∈ (iterateFrobenius L p b).fieldRange
          refine ⟨(t i : L), ?_⟩
          rw [iterateFrobenius_def]⟩
    haveI : PerfectField C := inferInstance
    haveI hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
    haveI hCharKb : CharP Kb p := charP_of_injective_algebraMap (algebraMap C Kb).injective p
    have htb_K : ∀ i, ((tb i : Kb) : L) = ((t i : K) : L) ^ (p ^ b) := fun i => rfl
    have hKb_le_K : Kb ≤ K := inf_le_left
    let inc : ↥Kb →ₐ[C] K := IntermediateField.inclusion hKb_le_K
    have hinc_tb : ∀ i, inc (tb i) = (t i) ^ (p ^ b) := by
      intro i
      apply Subtype.ext
      rfl
    have hind_pow : AlgebraicIndependent C (fun i => (t i) ^ (p ^ b)) :=
      algebraicIndependent_pow_frobenius ht.1 b
    have hind : AlgebraicIndependent C tb := by
      apply AlgebraicIndependent.of_comp inc
      convert hind_pow using 1
      funext i
      exact hinc_tb i
    let xpow : Fin d → K := fun i => (t i) ^ (p ^ b)
    let Sb : Subalgebra C Kb := Algebra.adjoin C (Set.range tb)
    let Fb : Subalgebra C K := Algebra.adjoin C (Set.range xpow)
    -- each t i is algebraic over Fb
    have hisAlg : ∀ i, IsAlgebraic Fb (t i) := by
      intro i
      let a : Fb := ⟨xpow i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
      refine ⟨Polynomial.X ^ (p ^ b) - Polynomial.C a, ?_, ?_⟩
      · exact (Polynomial.monic_X_pow_sub_C a (pow_ne_zero b (Fact.out : p.Prime).ne_zero)).ne_zero
      · rw [Polynomial.aeval_def]
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        simp [xpow, a]
    -- image of Sb under inc is Fb
    have hmap_le : Subalgebra.map inc Sb ≤ Fb := by
      intro y hy
      rw [Subalgebra.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      induction hx using Algebra.adjoin_induction with
      | mem z hz =>
          obtain ⟨i, rfl⟩ := hz
          rw [hinc_tb i]
          exact Algebra.subset_adjoin (Set.mem_range_self i)
      | algebraMap r =>
          rw [AlgHom.commutes]
          exact Subalgebra.algebraMap_mem Fb r
      | add x y hx hy ihx ihy =>
          simpa using Fb.add_mem ihx ihy
      | mul x y hx hy ihx ihy =>
          simpa using Fb.mul_mem ihx ihy
    have hle_map : Fb ≤ Subalgebra.map inc Sb := by
      change Algebra.adjoin C (Set.range xpow) ≤ Subalgebra.map inc Sb
      rw [Algebra.adjoin_le_iff]
      rintro y ⟨i, rfl⟩
      exact ⟨tb i, Algebra.subset_adjoin (Set.mem_range_self i), hinc_tb i⟩
    have hmap : Subalgebra.map inc Sb = Fb := le_antisymm hmap_le hle_map
    have hmem : ∀ y : Sb, (inc.comp Sb.val) y ∈ Fb := by
      intro y
      rw [← hmap]
      exact ⟨y.1, y.2, rfl⟩
    let f : Sb →ₐ[C] Fb := AlgHom.codRestrict (inc.comp Sb.val) Fb hmem
    have hf_inj : Function.Injective f := by
      intro y z h
      apply Subtype.ext
      apply inc.injective
      have := congrArg Subtype.val h
      simpa [f] using this
    have hf_surj : Function.Surjective f := by
      intro w
      have hw : (w : K) ∈ Subalgebra.map inc Sb := by
        rw [hmap]; exact w.2
      rw [Subalgebra.mem_map] at hw
      obtain ⟨x, hx, hfx⟩ := hw
      refine ⟨⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      change inc x = (w : K)
      exact hfx
    let e : Sb ≃ₐ[C] Fb := AlgEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hFb_alg : ∀ x : Kb, IsAlgebraic Fb (inc x) := by
      intro x
      have ha : IsAlgebraic (Algebra.adjoin C (Set.range t)) (inc x) := ht.isAlgebraic.1 (inc x)
      refine IsAlgebraic.adjoin_of_forall_isAlgebraic (R := C) (S := K) (A := K)
        (s := Set.range t) (t := Set.range xpow) ?_ ha
      intro y hy
      obtain ⟨i, rfl⟩ := hy.1
      exact hisAlg i
    refine ⟨tb, ?_⟩
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hind, ?_⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨P, hP0, hPx⟩ := hFb_alg x
    let Q : Polynomial Sb := P.map (e.symm : Fb →+* Sb)
    have hQ0 : Q ≠ 0 := by
      show P.map (e.symm : Fb →+* Sb) ≠ 0
      exact (Polynomial.map_ne_zero_iff e.symm.injective).mpr hP0
    refine ⟨Q, hQ0, ?_⟩
    apply inc.injective
    have hcomp_eq :
        ((inc : Kb →ₐ[C] K).toRingHom.comp (algebraMap Sb Kb)).comp (e.symm : Fb →+* Sb) =
        algebraMap Fb K := by
      ext c
      have h2 : (((inc : Kb →ₐ[C] K).toRingHom.comp (algebraMap Sb Kb)).comp
          (e.symm : Fb →+* Sb)) c = e (e.symm c) := rfl
      rw [h2, e.apply_symm_apply]
      rfl
    have hinc_aeval : (inc : Kb →ₐ[C] K) (Polynomial.aeval x Q) =
        Polynomial.eval₂ ((inc : Kb →ₐ[C] K).toRingHom.comp (algebraMap Sb Kb)) (inc x) Q := by
      rw [Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ Q (algebraMap Sb Kb) (inc : Kb →ₐ[C] K).toRingHom x
    have hcalc : (inc : Kb →ₐ[C] K) (Polynomial.aeval x Q) = 0 := by
      rw [hinc_aeval]
      change Polynomial.eval₂ ((inc : Kb →ₐ[C] K).toRingHom.comp (algebraMap Sb Kb)) (inc x)
        (P.map (e.symm : Fb →+* Sb)) = 0
      rw [Polynomial.eval₂_map, hcomp_eq, ← Polynomial.aeval_def]
      exact hPx
    simpa using hcalc

/-- **E6e-2. `K_b = K ⊓ L^{p^b}` has a p-basis of length `d = trdeg K`.** `C(g^{p^b}) ⊆ K_b ⊆ K`
and `K` is finite over `C(g^{p^b})`, so `K_b` is finitely generated with transcendence degree
`d`; then E5 `pBasis_length_eq_trdeg` (or `exists_pBasis` + E5). *asm*: E6e-2a (FG, so
`Field.exists_pBasis` applies), E6e-2b, E5 `pBasis_length_eq_trdeg` for `g'`. -/
theorem exists_pBasis_inf [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    {d : ℕ} (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t) (b : ℕ) :
    ∃ t : Fin d → ↥(K ⊓ frobField (C := C) (L := L) (p := p) b),
      CarlitzAxSchanuel.Field.IsPBasis _ p t := by
  classical
  obtain ⟨rg', g', hg'⟩ := fg_inf_frobField (C := C) (L := L) (p := p) g K hK b
  let E := ↥(K ⊓ frobField (C := C) (L := L) (p := p) b)
  letI : CharP E p := charP_of_injective_algebraMap (algebraMap C E).injective p
  have hfg : (⊤ : IntermediateField C E).FG := by
    rw [IntermediateField.fg_top_iff, IntermediateField.essFiniteType_iff, hg']
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g')
  obtain ⟨d', t, ht⟩ := CarlitzAxSchanuel.Field.exists_pBasis (C := C) (K := E) p hfg
  obtain ⟨t2, ht2⟩ := exists_trBasis_inf (C := C) (L := L) (p := p) g K hK hd b
  have hdd : d' = d := pBasis_length_eq_trdeg (C := C) (L := L) (p := p) g'
    (K ⊓ frobField (C := C) (L := L) (p := p) b) hg' t ht t2 ht2
  subst hdd
  exact ⟨t, ht⟩

/-- Helper (E6e-3a): a ring isomorphism `L ≃+* L'` of characteristic-`p` fields preserves
`[L : L^p]`. -/
private lemma finrank_frobenius_eq_of_ringEquiv {L L' : Type*} [Field L] [Field L'] (p : ℕ)
    [Fact p.Prime] [CharP L p] [CharP L' p] (e : L ≃+* L') :
    Module.finrank (frobenius L p).fieldRange L =
      Module.finrank (frobenius L' p).fieldRange L' := by
  let R₀ : Subfield L := (frobenius L p).fieldRange
  let R₁ : Subfield L' := (frobenius L' p).fieldRange
  have hmem : ∀ x : R₀, e (x : L) ∈ R₁ := by
    intro x
    have hx : (x : L) ∈ (frobenius L p).fieldRange := x.2
    rw [RingHom.mem_fieldRange] at hx
    obtain ⟨y, hy⟩ := hx
    refine RingHom.mem_fieldRange.mpr ⟨e y, ?_⟩
    rw [frobenius_def] at hy
    rw [← hy, map_pow, frobenius_def]
  let fR : R₀ →+* R₁ := ((e : L →+* L').comp R₀.subtype).codRestrict R₁ hmem
  have hfR_val : ∀ x : R₀, ((fR x : R₁) : L') = e (x : L) := by
    intro x
    exact RingHom.codRestrict_apply ((e : L →+* L').comp R₀.subtype) R₁ hmem x
  have hfR_bij : Function.Bijective fR := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      have hval : ((fR x : R₁) : L') = ((fR y : R₁) : L') := congrArg Subtype.val hxy
      rw [hfR_val x, hfR_val y] at hval
      exact e.injective hval
    · intro y
      have hy : (y : L') ∈ (frobenius L' p).fieldRange := y.2
      rw [RingHom.mem_fieldRange] at hy
      obtain ⟨w, hw⟩ := hy
      refine ⟨⟨e.symm w ^ p, ?_⟩, ?_⟩
      · exact RingHom.mem_fieldRange.mpr ⟨e.symm w, by rw [frobenius_def]⟩
      · apply Subtype.ext
        rw [hfR_val]
        change e (e.symm w ^ p) = (y : L')
        rw [map_pow, e.apply_symm_apply]
        rw [frobenius_def] at hw
        exact hw
  let i : R₀ ≃+* R₁ := RingEquiv.ofBijective fR hfR_bij
  refine Algebra.finrank_eq_of_equiv_equiv i e ?_
  ext x
  show (fR x : L') = e (x : L)
  exact hfR_val x

/-- **E6e-3a. `L^{p^b}` has the same p-degree as `L`** (Frobenius^b is a ring isomorphism
`L ≅ L^{p^b}` carrying `L^p` onto `(L^{p^b})^p`). -/
theorem finrank_frobenius_frobField [IsAlgClosed C] {h' : ℕ}
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h') (b : ℕ) :
    letI : CharP ↥(frobField (C := C) (L := L) (p := p) b) p := charP_of_injective_algebraMap (algebraMap C ↥(frobField (C := C) (L := L) (p := p) b)).injective p
    Module.finrank (frobenius ↥(frobField (C := C) (L := L) (p := p) b) p).fieldRange ↥(frobField (C := C) (L := L) (p := p) b) = p ^ h' := by
    classical
    let Fb := frobField (C := C) (L := L) (p := p) b
    haveI hChar : CharP ↥Fb p :=
      charP_of_injective_algebraMap (algebraMap C ↥Fb).injective p
    let fL : L →+* L := iterateFrobenius L p b
    have hmem : ∀ x : L, fL x ∈ Fb := by
      intro x
      exact RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
    let eHom : L →+* ↥Fb := fL.codRestrict Fb hmem
    have hinj : Function.Injective eHom := by
      intro x y h
      exact iterateFrobenius_inj L p b (congrArg Subtype.val h)
    have hsurj : Function.Surjective eHom := by
      intro y
      have hy : (y : L) ∈ fL.fieldRange := y.2
      rw [RingHom.mem_fieldRange] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
    let e : L ≃+* ↥Fb := RingEquiv.ofBijective eHom ⟨hinj, hsurj⟩
    have h := finrank_frobenius_eq_of_ringEquiv (L := L) (L' := ↥Fb) p e
    exact h.symm.trans hp'

/-- **E6e-3b. The `d(gᵢ^{p^b})` span `Ω_{F_b/C}`.** Transport `gen` along Frobenius^b:
`F_b = F_b^p(g^{p^b})`; `d` kills `F_b^p`, so by Leibniz `d(F_b) ⊆ span d(g^{p^b})`, and `Ω` is
spanned by `d(F_b)` (`KaehlerDifferential.span_range_derivation`). -/
theorem span_kaehlerD_frobField [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (gen : ∀ y : L, y ∈ Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g))
    (b : ℕ) (gb : Fin rg → ↥(frobField (C := C) (L := L) (p := p) b)) (hgb : ∀ i, (gb i : L) = g i ^ (p ^ b)) :
    Submodule.span ↥(frobField (C := C) (L := L) (p := p) b) (Set.range fun i => KaehlerDifferential.D C ↥(frobField (C := C) (L := L) (p := p) b) (gb i)) = ⊤ := by
    classical
    let F := frobField (C := C) (L := L) (p := p) b
    haveI hCharF : CharP ↥F p := charP_of_injective_algebraMap (algebraMap C ↥F).injective p
    let D0 : Derivation C ↥F Ω[↥F⁄C] := KaehlerDifferential.D C ↥F
    have hmemF : ∀ x : L, x ^ (p ^ b) ∈ (F : Set L) := by
      intro x
      change x ^ (p ^ b) ∈ (iterateFrobenius L p b).fieldRange
      exact ⟨x, by rw [iterateFrobenius_def]⟩
    let δ : L → Ω[↥F⁄C] := fun x => D0 ⟨x ^ (p ^ b), hmemF x⟩
    let S : Submodule ↥F Ω[↥F⁄C] := Submodule.span ↥F (Set.range fun i => D0 (gb i))
    have hδ0 : δ 0 = 0 := by
      have h0 : (⟨(0 : L) ^ (p ^ b), hmemF 0⟩ : ↥F) = 0 := by
        apply Subtype.ext
        change (0 : L) ^ (p ^ b) = (0 : L)
        rw [zero_pow (pow_ne_zero b (Fact.out : p.Prime).ne_zero)]
      change D0 ⟨(0 : L) ^ (p ^ b), hmemF 0⟩ = 0
      rw [h0, D0.map_zero]
    have hδ1 : δ 1 = 0 := by
      have h1 : (⟨(1 : L) ^ (p ^ b), hmemF 1⟩ : ↥F) = 1 := by
        apply Subtype.ext
        change (1 : L) ^ (p ^ b) = (1 : L)
        rw [one_pow]
      change D0 ⟨(1 : L) ^ (p ^ b), hmemF 1⟩ = 0
      rw [h1, D0.map_one_eq_zero]
    have hδadd : ∀ x y : L, δ (x + y) = δ x + δ y := by
      intro x y
      change D0 ⟨(x + y) ^ (p ^ b), hmemF (x + y)⟩ = D0 ⟨x ^ (p ^ b), hmemF x⟩ + D0 ⟨y ^ (p ^ b), hmemF y⟩
      rw [← map_add]
      congr 1
      apply Subtype.ext
      exact add_pow_char_pow x y p b
    have hδneg : ∀ x : L, δ (-x) = - δ x := by
      intro x
      change D0 ⟨(-x) ^ (p ^ b), hmemF (-x)⟩ = -D0 ⟨x ^ (p ^ b), hmemF x⟩
      rw [← map_neg]
      congr 1
      apply Subtype.ext
      exact neg_pow_prime_pow x b
    have hδmul : ∀ x y : L, δ (x * y) = (⟨x ^ (p ^ b), hmemF x⟩ : ↥F) • δ y +
        (⟨y ^ (p ^ b), hmemF y⟩ : ↥F) • δ x := by
      intro x y
      change D0 ⟨(x * y) ^ (p ^ b), hmemF (x * y)⟩ =
        (⟨x ^ (p ^ b), hmemF x⟩ : ↥F) • D0 ⟨y ^ (p ^ b), hmemF y⟩ +
          (⟨y ^ (p ^ b), hmemF y⟩ : ↥F) • D0 ⟨x ^ (p ^ b), hmemF x⟩
      have h1 : (⟨(x * y) ^ (p ^ b), hmemF (x * y)⟩ : ↥F) =
          ⟨x ^ (p ^ b), hmemF x⟩ * ⟨y ^ (p ^ b), hmemF y⟩ := by
        apply Subtype.ext
        exact mul_pow x y (p ^ b)
      rw [h1]
      exact D0.leibniz _ _
    have hδinv : ∀ x : L, δ x⁻¹ = - (⟨x ^ (p ^ b), hmemF x⟩ : ↥F)⁻¹ ^ 2 • δ x := by
      intro x
      change D0 ⟨(x⁻¹) ^ (p ^ b), hmemF x⁻¹⟩ =
        - (⟨x ^ (p ^ b), hmemF x⟩ : ↥F)⁻¹ ^ 2 • D0 ⟨x ^ (p ^ b), hmemF x⟩
      have h1 : (⟨(x⁻¹) ^ (p ^ b), hmemF x⁻¹⟩ : ↥F) = ⟨x ^ (p ^ b), hmemF x⟩⁻¹ := by
        apply Subtype.ext
        exact inv_pow x (p ^ b)
      rw [h1]
      exact D0.leibniz_inv _
    let T : Subfield L :=
      { carrier := {x | δ x ∈ S}
        mul_mem' := fun {x y} hx hy => by
          change δ (x * y) ∈ S
          rw [hδmul]
          exact S.add_mem (S.smul_mem _ hy) (S.smul_mem _ hx)
        one_mem' := by change δ 1 ∈ S; rw [hδ1]; exact S.zero_mem
        add_mem' := fun {x y} hx hy => by
          change δ (x + y) ∈ S
          rw [hδadd]
          exact S.add_mem hx hy
        zero_mem' := by change δ 0 ∈ S; rw [hδ0]; exact S.zero_mem
        neg_mem' := fun {x} hx => by
          change δ (-x) ∈ S
          rw [hδneg]
          exact S.neg_mem hx
        inv_mem' := fun {x} hx => by
          change δ x⁻¹ ∈ S
          rw [hδinv, neg_smul]
          exact S.neg_mem (S.smul_mem _ hx) }
    have hpowF : ∀ z : ↥F, D0 (z ^ p) = 0 := by
      intro z
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul ↥F, CharP.cast_eq_zero, zero_smul]
    have hLp_le : ((frobenius L p).fieldRange : Set L) ⊆ T := by
      intro z hz
      change δ z ∈ S
      change z ∈ (frobenius L p).fieldRange at hz
      rw [RingHom.mem_fieldRange] at hz
      obtain ⟨w, hw⟩ := hz
      rw [frobenius_def] at hw
      have hzpow : z ^ (p ^ b) = (w ^ (p ^ b)) ^ p := by
        rw [← hw, ← pow_mul, ← pow_mul, Nat.mul_comm]
      have hzF : δ z = D0 (⟨w ^ (p ^ b), hmemF w⟩ ^ p) := by
        change D0 ⟨z ^ (p ^ b), hmemF z⟩ = D0 (⟨w ^ (p ^ b), hmemF w⟩ ^ p)
        congr 1
        apply Subtype.ext
        exact hzpow
      rw [hzF, hpowF]
      exact S.zero_mem
    have hg_le : Set.range g ⊆ T := by
      rintro y ⟨i, rfl⟩
      change δ (g i) ∈ S
      have h : δ (g i) = D0 (gb i) := by
        change D0 ⟨g i ^ (p ^ b), hmemF (g i)⟩ = D0 (gb i)
        congr 1
        apply Subtype.ext
        exact (hgb i).symm
      rw [h]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hclosure : Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g) ≤ T := by
      rw [Subfield.closure_le]
      rintro x (hx | hx)
      · exact hLp_le hx
      · exact hg_le hx
    have hD_range : ∀ y : ↥F, D0 y ∈ S := by
      intro y
      have hy : (y : L) ∈ (iterateFrobenius L p b).fieldRange := by
        change (y : L) ∈ (frobField (C := C) (L := L) (p := p) b) at *
        exact y.2
      rw [RingHom.mem_fieldRange] at hy
      obtain ⟨x, hx⟩ := hy
      have hxT : δ x ∈ S := hclosure (gen x)
      have hyx : (⟨x ^ (p ^ b), hmemF x⟩ : ↥F) = y := by
        apply Subtype.ext
        rw [iterateFrobenius_def] at hx
        exact hx
      have : δ x = D0 y := by
        change D0 ⟨x ^ (p ^ b), hmemF x⟩ = D0 y
        rw [hyx]
      rwa [this] at hxT
    apply le_antisymm le_top
    rw [← KaehlerDifferential.span_range_derivation C ↥F]
    exact Submodule.span_le.mpr (by rintro ω ⟨y, rfl⟩; exact hD_range y)

/-- **E6e-3c. The map and its formula.** `f(eᵢ) = d tᵢ` satisfies `f((∂ᵢ x)ᵢ) = d x` for
`x ∈ K_b` (E6e-1 applied to the derivation `K_b → Ω_{F_b/C}`, `x ↦ d x`). -/
theorem exists_map_formula [IsAlgClosed C] (K : IntermediateField C L) {d : ℕ} (b : ℕ)
    (t : Fin d → ↥(K ⊓ frobField (C := C) (L := L) (p := p) b)) (ht : CarlitzAxSchanuel.Field.IsPBasis _ p t)
    (der : Fin d → Derivation C ↥(K ⊓ frobField (C := C) (L := L) (p := p) b) ↥(K ⊓ frobField (C := C) (L := L) (p := p) b))
    (hder : ∀ i j, der j (t i) = if i = j then 1 else 0) :
    ∃ f : (Fin d → ↥(frobField (C := C) (L := L) (p := p) b)) →ₗ[↥(frobField (C := C) (L := L) (p := p) b)] Ω[↥(frobField (C := C) (L := L) (p := p) b)⁄C],
      (∀ i, f (Pi.single i 1) = KaehlerDifferential.D C ↥(frobField (C := C) (L := L) (p := p) b)
        ⟨((t i : _) : L), (IntermediateField.mem_inf.mp (t i).2).2⟩) ∧
      ∀ x : ↥(K ⊓ frobField (C := C) (L := L) (p := p) b), f (fun i => ⟨((der i x : _) : L), (IntermediateField.mem_inf.mp (der i x).2).2⟩) =
        KaehlerDifferential.D C ↥(frobField (C := C) (L := L) (p := p) b) ⟨(x : L), (IntermediateField.mem_inf.mp x.2).2⟩ := by
    classical
    let F := frobField (C := C) (L := L) (p := p) b
    let Kb := K ⊓ F
    let inc : ↥Kb →ₐ[C] ↥F := IntermediateField.inclusion (inf_le_right : K ⊓ F ≤ F)
    haveI hCharKb : CharP ↥Kb p := charP_of_injective_algebraMap (algebraMap C ↥Kb).injective p
    haveI hCharF : CharP ↥F p := charP_of_injective_algebraMap (algebraMap C ↥F).injective p
    letI : Algebra ↥Kb ↥F := inc.toAlgebra
    haveI : IsScalarTower C ↥Kb ↥F :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        apply Subtype.ext
        change (algebraMap C L) c = ((IntermediateField.inclusion (inf_le_right : K ⊓ F ≤ F) (algebraMap C ↥Kb c) : ↥F) : L)
        rw [IntermediateField.coe_inclusion]
        rfl)
    let D0 : Derivation C ↥F Ω[↥F⁄C] := KaehlerDifferential.D C ↥F
    let DL : ↥Kb →ₗ[C] Ω[↥F⁄C] :=
      { toFun := fun x => D0 (inc x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun c x => by
          change D0 (inc (c • x)) = c • D0 (inc x)
          rw [map_smul]
          exact D0.map_smul c (inc x) }
    let D : Derivation C ↥Kb Ω[↥F⁄C] :=
      Derivation.mk' DL (fun x y => by
        change D0 (inc (x * y)) = algebraMap ↥Kb ↥F x • D0 (inc y) +
          algebraMap ↥Kb ↥F y • D0 (inc x)
        rw [map_mul]
        exact D0.leibniz (inc x) (inc y))
    let t' : Fin d → ↥F := fun i => inc (t i)
    have hD_t' : ∀ i, D (t i) = D0 (t' i) := by
      intro i
      rfl
    let f : (Fin d → ↥F) →ₗ[↥F] Ω[↥F⁄C] :=
      { toFun := fun v => ∑ i, v i • D0 (t' i)
        map_add' := fun v w => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    refine ⟨f, ?_, ?_⟩
    · intro i
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, one_smul, t']
        congr 1
      · intro j _ hji
        simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x
      have hvec : (fun i => (⟨((der i x : ↥Kb) : L), (IntermediateField.mem_inf.mp (der i x).2).2⟩ : ↥F)) =
          fun i => inc (der i x) := by
        funext i
        apply Subtype.ext
        rfl
      rw [hvec]
      have hformula : f (fun i => inc (der i x)) = D x := by
        have hsum := derivation_eq_sum_pBasis (E := ↥Kb) (M := Ω[↥F⁄C]) ht der hder D x
        rw [hsum]
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD_t']
        rfl
      rw [hformula]
      show D0 (inc x) = D0 ⟨((x : ↥Kb) : L), (IntermediateField.mem_inf.mp x.2).2⟩
      congr 1

/-- **E6e-3d. `d` kills `L^{p^{b+1}}` in `Ω_{F_b/C}`** (`x = (z^{p^b})^p` with `z^{p^b} ∈ F_b`;
`kaehlerD_pow_char`). -/
theorem kaehlerD_frobField_eq_zero [IsAlgClosed C] (b : ℕ) (x : ↥(frobField (C := C) (L := L) (p := p) b))
    (hx : (x : L) ∈ (iterateFrobenius L p (b + 1)).fieldRange) :
    KaehlerDifferential.D C ↥(frobField (C := C) (L := L) (p := p) b) x = 0 := by
  letI : CharP ↥(frobField (C := C) (L := L) (p := p) b) p :=
    charP_of_injective_algebraMap
      (algebraMap C ↥(frobField (C := C) (L := L) (p := p) b)).injective p
  obtain ⟨z, hz⟩ := hx
  let w : ↥(frobField (C := C) (L := L) (p := p) b) :=
    ⟨z ^ (p ^ b), by
      refine ⟨z, ?_⟩
      rw [iterateFrobenius_def]⟩
  have hxw : w ^ p = x := by
    apply Subtype.ext
    change (w : L) ^ p = (x : L)
    simp only [w, Subtype.coe_mk]
    rw [← hz, iterateFrobenius_def, pow_succ, ← pow_mul]
  rw [← hxw]
  rw [Derivation.leibniz_pow]
  have hp : ((p : ℕ) : ↥(frobField (C := C) (L := L) (p := p) b)) = 0 :=
    CharP.cast_eq_zero _ p
  rw [← Nat.cast_smul_eq_nsmul ↥(frobField (C := C) (L := L) (p := p) b), hp, zero_smul]

/-- **E6e-3. The kernel map.** For a p-basis `t` of `K_b` with dual derivations `∂`, the
`F_b`-linear map `f(eᵢ) = d tᵢ ∈ Ω_{F_b/C}` has rank `≥ h'` and kills `(∂ᵢ x)ᵢ` whenever
`x ∈ K_b ∩ L^{p^{b+1}}`. Route: `f((∂ᵢ x)ᵢ) = d_{F_b} x` (E6e-1 for the derivation
`K_b → Ω_{F_b}`); `d_{F_b} x = 0` for `x ∈ F_b^p` (E6c); the range contains the `d(gₗ^{p^b})`,
which span `Ω_{F_b/C}`, of dimension `h'` (E6b for `F_b ≅ L` via Frobenius^b, `gen`). *asm*:
E6e-3c (map), E6e-3d (kernel), E6e-3a with E6b (`finrank_kaehler_eq_pdeg` applied to
`F_b`) and E6e-3b (the range contains `d(gᵢ^{p^b}) = f(∂ gᵢ^{p^b})`, which span). -/
theorem exists_kernel_map [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g)) {h' : ℕ}
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h')
    (gen : ∀ y : L, y ∈ Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g))
    {d : ℕ} (b : ℕ) (t : Fin d → ↥(K ⊓ frobField (C := C) (L := L) (p := p) b))
    (ht : CarlitzAxSchanuel.Field.IsPBasis _ p t)
    (der : Fin d → Derivation C ↥(K ⊓ frobField (C := C) (L := L) (p := p) b)
      ↥(K ⊓ frobField (C := C) (L := L) (p := p) b))
    (hder : ∀ i j, der j (t i) = if i = j then 1 else 0) :
    ∃ f : (Fin d → ↥(frobField (C := C) (L := L) (p := p) b)) →ₗ[↥(frobField (C := C) (L := L) (p := p) b)]
        Ω[↥(frobField (C := C) (L := L) (p := p) b)⁄C],
      h' ≤ Module.finrank ↥(frobField (C := C) (L := L) (p := p) b) (LinearMap.range f) ∧
      ∀ x : ↥(K ⊓ frobField (C := C) (L := L) (p := p) b),
        (x : L) ∈ (iterateFrobenius L p (b + 1)).fieldRange →
        f (fun i => ⟨((der i x : _) : L), (IntermediateField.mem_inf.mp (der i x).2).2⟩) = 0 := by
  classical
  let F := ↥(frobField (C := C) (L := L) (p := p) b)
  let B := ↥(K ⊓ frobField (C := C) (L := L) (p := p) b)
  letI : CharP F p :=
    charP_of_injective_algebraMap (algebraMap C F).injective p
  obtain ⟨f, hf1, hf2⟩ :=
    exists_map_formula (C := C) (L := L) (p := p) K b t ht der hder
  refine ⟨f, ?_, ?_⟩
  · have hpb : Module.finrank (frobenius F p).fieldRange F = p ^ h' := by
      have := finrank_frobenius_frobField (C := C) (L := L) (p := p) hp' b
      simpa [F] using this
    have hΩ : Module.finrank F Ω[F⁄C] = h' :=
      finrank_kaehler_eq_pdeg (C := C) (L := F) (p := p) hpb
    let gb : Fin rg → F := fun i => ⟨g i ^ (p ^ b), by
      refine ⟨g i, ?_⟩
      rw [iterateFrobenius_def]⟩
    have hmem_inf : ∀ i, g i ^ (p ^ b) ∈ K ⊓ frobField (C := C) (L := L) (p := p) b := by
      intro i
      refine ⟨?_, ?_⟩
      · have hgK : g i ∈ K := by
          rw [hK]
          exact IntermediateField.subset_adjoin C (Set.range g) ⟨i, rfl⟩
        have hpow := K.pow_mem hgK ((p ^ b : ℕ) : ℤ)
        rwa [zpow_natCast] at hpow
      · refine ⟨g i, ?_⟩
        rw [iterateFrobenius_def]
    have hmem_range : ∀ i, KaehlerDifferential.D C F (gb i) ∈ LinearMap.range f := by
      intro i
      let xi : B := ⟨g i ^ (p ^ b), hmem_inf i⟩
      refine ⟨fun j => ⟨((der j xi : _) : L),
        (IntermediateField.mem_inf.mp (der j xi).2).2⟩, ?_⟩
      rw [← hf2 xi]
    have hspan_le : Submodule.span F (Set.range fun i => KaehlerDifferential.D C F (gb i)) ≤
        LinearMap.range f :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem_range i)
    have hspan := span_kaehlerD_frobField (C := C) (L := L) (p := p) g gen b gb (fun _ => rfl)
    have hrangetop : LinearMap.range f = ⊤ := by
      rw [eq_top_iff, ← hspan]
      exact hspan_le
    have hrank : Module.finrank F (LinearMap.range f) = h' := by
      rw [hrangetop, finrank_top, hΩ]
    rw [hrank]
  · intro x hx
    rw [hf2 x]
    exact kaehlerD_frobField_eq_zero (C := C) (L := L) (p := p) b
      ⟨(x : L), (IntermediateField.mem_inf.mp x.2).2⟩ hx

/-- **L1.4a. Rank bound at level `b`** (ms Lemma `differential`, first paragraph). With `∂₁…∂_d` the
partial derivations along a p-basis of `K` (L1.1a-2), the coordinate vectors
`(∂ⱼ s_k(1))_j ∈ L^d` of `r > d − h'` elements of `H` are dependent over `L^{p^b}`, for every `b ≥ 1`.
(`d = trdeg K` is essential: with fewer derivations the coordinates can be independent.)
Route: `s_k(b+1) ∈ K_b = K ∩ L^{p^b}` with zero image in `Ω_{L^{p^b}}`, and that map has rank `h'`.
Hard: strong agent. -/
/- **E6 assembly route** in the E6 comment block above. -/
theorem coords_not_linearIndependent_level [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    {d h' : ℕ} (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t)
    (der : Fin d → Derivation C K K)
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h')
    (gen : ∀ y : L, y ∈ Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g))
    {r : ℕ} (hr : d < r + h') (s : Fin r → ℕ → K) (hs : ∀ k, InH (p := p) K (s k)) (b : ℕ) (hb : 1 ≤ b) :
    ¬ LinearIndependent (iterateFrobenius L p b).fieldRange
      (fun k => fun j => ((der j (s k 1) : K) : L)) := by
    classical
    let Fb : IntermediateField C L := frobField (C := C) (L := L) (p := p) b
    let Kb : IntermediateField C L := K ⊓ Fb
    haveI hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
    obtain ⟨tb, htb⟩ := exists_pBasis_inf (C := C) (L := L) (p := p) g K hK hd b
    choose derb hderb1 hderb0 using fun i : Fin d =>
      CarlitzAxSchanuel.Field.exists_derivation_pBasis (C := C) (K := ↥(K ⊓ frobField (C := C) (L := L) (p := p) b)) p htb i
    have hderb : ∀ i j, derb j (tb i) = if i = j then 1 else 0 := by
      intro i j
      by_cases h : i = j
      · subst h; simp [hderb1]
      · simp [h, hderb0 j i h]
    obtain ⟨f, hfrank, hfker⟩ :=
      exists_kernel_map (C := C) (L := L) (p := p) g K hK hp' gen b tb htb derb hderb
    have hxk_mem_Fb : ∀ k, (s k (b + 1) : L) ∈ Fb := by
      intro k
      obtain ⟨z, hz⟩ := (hs k).2 (b + 1) (by omega)
      change (s k (b + 1) : L) ∈ (iterateFrobenius L p b).fieldRange
      refine ⟨z ^ p, ?_⟩
      rw [iterateFrobenius_def, hz, ← pow_mul]
      congr 1
      exact (pow_succ' p b).symm
    let xk : Fin r → ↥Kb := fun k =>
      ⟨s k (b + 1), by
        exact IntermediateField.mem_inf.mpr ⟨(s k (b + 1)).2, hxk_mem_Fb k⟩⟩
    have hxk_range : ∀ k, ((xk k : ↥Kb) : L) ∈
        (iterateFrobenius L p (b + 1)).fieldRange := by
      intro k
      obtain ⟨z, hz⟩ := (hs k).2 (b + 1) (by omega)
      change (s k (b + 1) : L) ∈ (iterateFrobenius L p (b + 1)).fieldRange
      refine ⟨z, ?_⟩
      rw [iterateFrobenius_def]
      exact hz.symm
    let u : Fin r → (Fin d → ↥(frobField (C := C) (L := L) (p := p) b)) := fun k i =>
      ⟨((derb i (xk k) : ↥Kb) : L), (IntermediateField.mem_inf.mp (derb i (xk k)).2).2⟩
    have hker_u : ∀ k, f (u k) = 0 := by
      intro k
      exact hfker (xk k) (hxk_range k)
    have hV : Module.finrank ↥(frobField (C := C) (L := L) (p := p) b)
        (Fin d → ↥(frobField (C := C) (L := L) (p := p) b)) = d := by
      simp [Module.finrank_fintype_fun_eq_card]
    have hu_dep : ¬ LinearIndependent ↥(frobField (C := C) (L := L) (p := p) b) u :=
      not_linearIndependent_of_ker (F := ↥(frobField (C := C) (L := L) (p := p) b))
        (f := f) hV hfrank u hker_u hr
    let tbiK : Fin d → K := fun i =>
      ⟨(tb i : L), (IntermediateField.mem_inf.mp (tb i).2).1⟩
    let coeff : Fin d → Fin d → L := fun i j => ((der j (tbiK i) : K) : L)
    let T : (Fin d → ↥(frobField (C := C) (L := L) (p := p) b)) →ₗ[↥(frobField (C := C) (L := L) (p := p) b)]
        (Fin d → L) :=
      { toFun := fun a j => ∑ i, (a i : L) * coeff i j
        map_add' := fun a c => by
          funext j
          simp only [Pi.add_apply, IntermediateField.coe_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          funext j
          simp only [Pi.smul_apply, Algebra.smul_def, Finset.mul_sum,
            Algebra.algebraMap_self_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : (((c * a i :
              ↥(frobField (C := C) (L := L) (p := p) b))) : L) = (c : L) * (a i : L) := rfl
          have h2 : algebraMap ↥(frobField (C := C) (L := L) (p := p) b) L c = (c : L) := rfl
          rw [h1, RingHom.id_apply, h2]
          ring }
    let v : Fin r → Fin d → L := fun k j => ((der j (s k 1) : K) : L)
    haveI hCharKb : CharP ↥Kb p :=
      charP_of_injective_algebraMap (algebraMap C ↥Kb).injective p
    let incRing : ↥Kb →+* K :=
      (IntermediateField.inclusion (show Kb ≤ K from inf_le_left) : ↥Kb →+* K)
    letI hAlgKbK : Algebra ↥Kb K := incRing.toAlgebra
    haveI hST_CKbK : IsScalarTower C ↥Kb K :=
      IsScalarTower.of_algebraMap_eq (fun c => by
        apply Subtype.ext
        change ((algebraMap C K) c : L) = ((algebraMap ↥Kb K) ((algebraMap C ↥Kb) c) : L)
        rw [show algebraMap ↥Kb K = incRing from RingHom.algebraMap_toAlgebra incRing]
        change ((algebraMap C K) c : L) =
          ((IntermediateField.inclusion (show Kb ≤ K from inf_le_left)
            (algebraMap C ↥Kb c) : K) : L)
        rw [IntermediateField.coe_inclusion]
        rfl)
    have hD_apply : ∀ (j : Fin d) (x : ↥Kb),
        (((der j).compAlgebraMap ↥Kb x : K) : L) =
          ((der j ⟨(x : L), (IntermediateField.mem_inf.mp x.2).1⟩ : K) : L) := by
      intro j x
      rw [Derivation.compAlgebraMap_apply]
      rw [show algebraMap ↥Kb K = incRing from RingHom.algebraMap_toAlgebra incRing]
      congr 1
    have hsmul_apply : ∀ (r : ↥Kb) (y : K),
        (((r • y : K)) : L) = (r : L) * (y : L) := by
      intro r y
      rw [Algebra.smul_def]
      rw [show algebraMap ↥Kb K = incRing from RingHom.algebraMap_toAlgebra incRing]
      change ((incRing r : K) : L) * (y : L) = (r : L) * (y : L)
      congr 1
    have hsum : ∀ (j : Fin d) (k : Fin r),
        ((der j (s k (b + 1)) : K) : L) =
          ∑ i, ((((derb i (xk k) : ↥Kb) : L) * ((der j (tbiK i) : K) : L))) := by
      intro j k
      have h := derivation_eq_sum_pBasis (C := C) (E := ↥Kb) (M := K) (p := p)
        htb derb hderb ((der j).compAlgebraMap ↥Kb) (xk k)
      have hL := congrArg (fun x : K => (x : L)) h
      rw [hD_apply j (xk k), IntermediateField.coe_sum] at hL
      have hL' : ((der j (s k (b + 1)) : K) : L) =
          ∑ i, ((((derb i (xk k) : ↥Kb) : L) * ((der j (tbiK i) : K) : L))) := by
        refine hL.trans ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsmul_apply]
        congr 1
      exact hL'
    have hTuv : ∀ k, T (u k) = v k := by
      intro k
      funext j
      calc T (u k) j =
          ∑ i, ((((derb i (xk k) : ↥Kb) : L) * ((der j (tbiK i) : K) : L))) := by
            simp [T, u, coeff]
        _ = ((der j (s k (b + 1)) : K) : L) := (hsum j k).symm
        _ = ((der j (s k 1) : K) : L) := by
            rw [InH.derivation_sub_one_eq K (s k) (hs k) b (der j)]
    have hdep_v : ¬ LinearIndependent ↥(frobField (C := C) (L := L) (p := p) b) v := by
      intro hli_v
      apply hu_dep
      rw [Fintype.linearIndependent_iff] at hli_v ⊢
      intro c hc
      refine hli_v c ?_
      have hsumT : (∑ k, c k • T (u k)) = 0 := by
        have := congrArg T hc
        simpa only [map_sum, map_smul, map_zero] using this
      simpa [hTuv] using hsumT
    exact hdep_v

/-- **L1.4. Differential lemma, part 1** (ms Lemma `differential`). Suppose `K = C(g)` has
transcendence degree `d`, `[L:L^p] = p^h'`, `⋂_b L^{p^b} = C` and `L = L^p(g)`. Then the first
differentials `d s₁ ∈ Ω_{K/C}` of any `r > d − h'` elements of `H` are `C`-linearly dependent.

Proof via L1.4a (level-b bound) and L1.4b (stabilization), with coordinates in the p-basis derivations (L1.1a-2) and `d = trdeg K` = p-degree of `K`. Original outline: `K_b = K ∩ L^{p^b}`; the map `Ω_{K_b} ⊗ L^{p^b} → Ω_{L^{p^b}}` has rank `h'`, and
`d s_{b+1}` lies in its kernel; stabilization of independent sublists over `L^{p^b}` puts the
coefficients in `⋂ L^{p^b} = C`. -/
theorem firstDifferentials_not_linearIndependent [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    {d h' : ℕ} (hd : ∃ t : Fin d → K, IsTranscendenceBasis C t)
    (hp' : Module.finrank (frobenius L p).fieldRange L = p ^ h')
    (pinf : ∀ y : L, (∀ b : ℕ, ∃ z : L, y = z ^ (p ^ b)) → y ∈ Set.range (algebraMap C L))
    (gen : ∀ y : L, y ∈ Subfield.closure (((frobenius L p).fieldRange : Set L) ∪ Set.range g))
    {r : ℕ} (hr : d < r + h') (s : Fin r → ℕ → K) (hs : ∀ k, InH (p := p) K (s k)) :
    ¬ LinearIndependent C (fun k => KaehlerDifferential.D C K (s k 1)) := by
  classical
  intro hli
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  have hfg : (⊤ : IntermediateField C K).FG := by
    rw [IntermediateField.fg_top_iff, IntermediateField.essFiniteType_iff, hK]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g)
  obtain ⟨d0, t0, ht0⟩ := CarlitzAxSchanuel.Field.exists_pBasis p hfg
  obtain ⟨t', ht'⟩ := hd
  have hd0 : d0 = d := pBasis_length_eq_trdeg g K hK t0 ht0 t' ht'
  subst hd0
  choose der hder1 hder0 using fun j : Fin d0 =>
    CarlitzAxSchanuel.Field.exists_derivation_pBasis (C := C) (K := K) p ht0 j
  have hder : ∀ i j, der j (t0 i) = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [hder1]
    · simp [h, hder0 j i h]
  let v : Fin r → (Fin d0 → L) := fun k j => ((der j (s k 1) : K) : L)
  let F : ℕ → Subfield L := fun b => (iterateFrobenius L p (b + 1)).fieldRange
  have hanti : Antitone F := by
    refine antitone_nat_of_succ_le fun b => ?_
    rintro _ ⟨y, rfl⟩
    refine ⟨y ^ p, ?_⟩
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul]
    congr 1; ring
  have hCF : ∀ b, Set.range (algebraMap C L) ⊆ F b := by
    rintro b _ ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := (iterateFrobeniusEquiv C p (b + 1)).surjective c
    exact ⟨algebraMap C L c', by rw [← hc']; simp [iterateFrobenius_def]⟩
  have hint : ∀ y : L, (∀ b, y ∈ F b) → y ∈ Set.range (algebraMap C L) := by
    intro y hy
    apply pinf
    intro b
    cases b with
    | zero => exact ⟨y, by simp⟩
    | succ b =>
      obtain ⟨z, hz⟩ := hy b
      exact ⟨z, by rw [← hz]; simp [iterateFrobenius_def]⟩
  have hdep : ∀ b, ¬ LinearIndependent (F b) v := fun b =>
    coords_not_linearIndependent_level g K hK ⟨t', ht'⟩ der hp' gen hr s hs (b + 1) (by omega)
  have hCdep := not_linearIndependent_of_chain v F hanti hCF hint hdep
  rw [Fintype.linearIndependent_iff] at hCdep
  push Not at hCdep
  obtain ⟨c, hc, k0, hk0⟩ := hCdep
  have hω : ∑ k, c k • KaehlerDifferential.D C K (s k 1) = 0 := by
    refine kaehler_eq_zero_of_derivations K t0 ht0 der hder _ fun j => ?_
    have := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, v] at this
    rw [map_sum]
    have h1 : ∀ k, (KaehlerDifferential.linearMapEquivDerivation C K).symm (der j)
        (c k • KaehlerDifferential.D C K (s k 1)) = c k • der j (s k 1) := by
      intro k
      rw [LinearMap.map_smul_of_tower]
      simp only [KaehlerDifferential.linearMapEquivDerivation_symm_apply,
        Derivation.liftKaehlerDifferential_comp_D]
    simp only [h1]
    apply Subtype.ext
    have h2 : ((∑ k, c k • der j (s k 1) : K) : L) = ∑ k, c k • ((der j (s k 1) : K) : L) := by
      push_cast; rfl
    rw [h2]
    simpa using this
  exact hk0 (Fintype.linearIndependent_iff.mp hli c hω k0)

/-- **L1.5. Differential lemma, part 2** (ms Lemma `differential`, last paragraph). If an element
of `H` has zero first differential, it is a Frobenius image: `s ≡ τ s'` with `s' ∈ H`, meaning
`s (b+1) ≡ (s' b)^p` modulo `K^{p^{b+1}}`. (`K` f.g. over perfect `C` gives `d x = 0 ↔ x ∈ K^p`,
task L1.1a.) -/
theorem eq_frobenius_of_firstDifferential_eq_zero [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    (s : ℕ → K) (hs : InH (p := p) K s) (h0 : KaehlerDifferential.D C K (s 1) = 0) :
    ∃ s' : ℕ → K, InH (p := p) K s' ∧ ∀ b ≥ 1, IsPowIn (p := p) K (b + 1) ((s (b + 1) : L) - (s' b : L) ^ p) := by
  classical
  have hfgK : (⊤ : IntermediateField C K).FG := by
    rw [IntermediateField.fg_top_iff, IntermediateField.essFiniteType_iff, hK]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range g)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap C K).injective p
  obtain ⟨y, hy⟩ := (CarlitzAxSchanuel.Field.kaehlerD_eq_zero_iff (C := C) (K := K) p hfgK (s 1)).mp h0
  -- the increments `s (k+1) - s k = w k ^ (p^k)` with `w k ∈ K`
  have hw : ∀ k : ℕ, ∃ w : K, k ≥ 1 → ((s (k + 1) : L) - s k) = (w : L) ^ (p ^ k) := by
    intro k
    by_cases hk : k ≥ 1
    · obtain ⟨z, hzK, hz⟩ := hs.1 k hk
      exact ⟨⟨z, hzK⟩, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose w hw using hw
  have hwK : ∀ k ≥ 1, s (k + 1) - s k = w k ^ (p ^ k) := by
    intro k hk
    apply Subtype.ext
    push_cast
    exact hw k hk
  let s' : ℕ → K := fun b => y + ∑ k ∈ Finset.range b, w (k + 1) ^ (p ^ k)
  have hstep : ∀ b, s' (b + 1) = s' b + w (b + 1) ^ (p ^ b) := by
    intro b
    simp only [s', Finset.sum_range_succ]
    ring
  have hkey : ∀ b, s' b ^ p = s (b + 1) := by
    intro b
    induction b with
    | zero => simp [s', hy]
    | succ n ih =>
      rw [hstep, add_pow_char, ih, ← pow_mul, ← pow_succ]
      have := hwK (n + 1) (by omega)
      rw [← this]; ring
  refine ⟨s', ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    refine ⟨(w (b + 1) : L), (w (b + 1)).2, ?_⟩
    rw [hstep]
    push_cast
    ring
  · intro b hb
    obtain ⟨z, hz⟩ := hs.2 (b + 1) (by omega)
    refine ⟨z, ?_⟩
    apply frobenius_inj L p
    simp only [frobenius_def]
    have h1 : ((s' b : K) : L) ^ p = (s (b + 1) : L) := by
      rw [← hkey b]; push_cast; rfl
    rw [h1, hz, ← pow_mul, ← pow_succ]
  · intro b hb
    refine ⟨0, K.toSubfield.zero_mem, ?_⟩
    have h1 : ((s' b : K) : L) ^ p = (s (b + 1) : L) := by
      rw [← hkey b]; push_cast; rfl
    rw [h1, sub_self, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

/-! ### E8 split (claude-formal, 2026-12-18): Rees algebra, no grading theory needed

`A = C[s, g₁s, …, g_r s] ⊆ K[s]` (`s = X`). (E8b) `z_b s` is integral over `A`, since
`(z_b s)^{p^b} = S_b s^{p^b}` and `S_b` is a combination of `gᵢ^{p^t}`, `p^t ≤ p^b`. (E8e) the
elements of `K[s]` integral over `A` lie in a finite `A`-submodule `Σ A wⱼ` (Noether finiteness,
E8c). (E8d) comparing `s¹`-coefficients, `{x ∈ K | x s integral}` lies in the finite-dimensional
`span_C {(wⱼ)₁, (wⱼ)₀, gᵢ(wⱼ)₀}`, as elements of `A` have `s⁰`-coefficient in `C` and
`s¹`-coefficient in `span_C (1, g)`. -/

/-- The Rees algebra `C[s, g₁s, …, g_r s] ⊆ K[s]`. -/
noncomputable def reesAlg {E : Type*} [Field E] [Algebra C E] {r : ℕ} (g : Fin r → E) :
    Subalgebra C (Polynomial E) :=
  Algebra.adjoin C (insert Polynomial.X (Set.range fun i => Polynomial.C (g i) * Polynomial.X))

/-- **E8b. Roots times `s` are integral over the Rees algebra.** -/
theorem isIntegral_root_mul_X [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (gK : Fin rg → K) (hgK : ∀ i, (gK i : L) = g i)
    (A : Fin rg → SkewSeries C p) (b : ℕ) (hb : 1 ≤ b) (z : K)
    (hz : evalTrunc A g b = (z : L) ^ (p ^ b)) :
    IsIntegral (reesAlg (C := C) gK) (Polynomial.C z * Polynomial.X) := by
  classical
  set RA := reesAlg (C := C) gK with hRA
  have hX : (Polynomial.X : Polynomial K) ∈ RA :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hgX : ∀ i, (Polynomial.C (gK i) * Polynomial.X : Polynomial K) ∈ RA := fun i =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hzK : z ^ (p ^ b) = ∑ i, ∑ t ∈ Finset.range b,
      algebraMap C K ((A i).coeff t) * gK i ^ (p ^ t) := by
    apply Subtype.ext
    have h1 := hz
    unfold evalTrunc at h1
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_pow,
      hgK]
    simpa [hgK] using h1.symm
  have hmem : (Polynomial.C z * Polynomial.X : Polynomial K) ^ (p ^ b) ∈ RA := by
    rw [mul_pow, ← Polynomial.C_pow, hzK, map_sum, Finset.sum_mul]
    refine RA.sum_mem fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine RA.sum_mem fun t ht => ?_
    have htb : t < b := Finset.mem_range.mp ht
    have hle : p ^ t ≤ p ^ b := Nat.pow_le_pow_right (Fact.out : p.Prime).pos htb.le
    have e : Polynomial.C (algebraMap C K ((A i).coeff t) * gK i ^ (p ^ t)) *
        Polynomial.X ^ (p ^ b) =
        algebraMap C (Polynomial K) ((A i).coeff t) *
          ((Polynomial.C (gK i) * Polynomial.X) ^ (p ^ t) * Polynomial.X ^ (p ^ b - p ^ t)) := by
      rw [mul_pow, Polynomial.C_mul, Polynomial.C_pow]
      have : (Polynomial.X : Polynomial K) ^ (p ^ b) =
          Polynomial.X ^ (p ^ t) * Polynomial.X ^ (p ^ b - p ^ t) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]
      have hC : Polynomial.C (algebraMap C K ((A i).coeff t)) =
          algebraMap C (Polynomial K) ((A i).coeff t) := rfl
      rw [hC]; ring
    rw [e]
    exact RA.mul_mem (RA.algebraMap_mem _) (RA.mul_mem (RA.pow_mem (hgX i) _) (RA.pow_mem hX _))
  exact IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos b)
    (isIntegral_algebraMap (x := (⟨_, hmem⟩ : RA)))

/-- **E8c-2. Frobenius twist.** In a finite extension of a field of exponential characteristic
`p`, some `p^e`-th powers of all elements are separable (Mathlib
`PurelyInseparable/Exponent.lean`, `separableClosure`). -/
theorem exists_pow_mem_separableClosure {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [ExpChar F p] :
    ∃ e : ℕ, ∀ x : E, x ^ (p ^ e) ∈ separableClosure F E := by
  haveI : ExpChar E p := expChar_of_injective_algebraMap (algebraMap F E).injective p
  haveI : FiniteDimensional (separableClosure F E) E := inferInstance
  haveI : ExpChar (separableClosure F E) p :=
    expChar_of_injective_algebraMap (algebraMap F (separableClosure F E)).injective p
  haveI : IsPurelyInseparable (separableClosure F E) E := inferInstance
  haveI : IsPurelyInseparable.HasExponent (separableClosure F E) E := inferInstance
  refine ⟨IsPurelyInseparable.exponent (separableClosure F E) E, fun x => ?_⟩
  obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_def' (separableClosure F E) p x
  rw [← hy]
  exact y.2

/-- **E8c-a. Noether normalization** (wrapper around Mathlib `exists_finite_inj_algHom_of_fg`). -/
theorem exists_noether_normalization {B : Type*} [CommRing B] [IsDomain B] [Algebra C B]
    [Algebra.FiniteType C B] :
    ∃ (n : ℕ) (φ : MvPolynomial (Fin n) C →ₐ[C] B), Function.Injective φ ∧ φ.Finite := by
  exact exists_finite_inj_algHom_of_fg C B

/-- **E8c-b1. Frobenius transport of finiteness.** Let `R` be a Noetherian domain of
characteristic `p`, finite over its subring of `q`-th powers (`q = p^e`). If `φ : M → N` is
injective, additive and `q`-semilinear (`φ(r•m) = r^q • φ(m)`), and `N` is a finite `R`-module,
then `M` is a finite `R`-module (`φ(M)` is a submodule over `R^q ≅ R`, which is Noetherian, of
`N`, which is finite over `R^q`). -/
theorem finite_of_frobenius_embedding {R M N : Type*} [CommRing R] [IsDomain R] [CharP R p]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : ℕ)
    (hR : Module.Finite (Subalgebra.toSubring
      (Algebra.adjoin ℤ (Set.range fun r : R => r ^ (p ^ e))) : Subring R) R)
    [Module.Finite R N] (φ : M →+ N) (hφ : Function.Injective φ)
    (hsemi : ∀ (r : R) (m : M), φ (r • m) = r ^ (p ^ e) • φ m) : Module.Finite R M := by
    classical
    let q := p ^ e
    let F : R →+* R := iterateFrobenius R p e
    have hF_apply : ∀ r : R, F r = r ^ q := fun r => iterateFrobenius_def p e r
    let S : Subring R := Subalgebra.toSubring
      (Algebra.adjoin ℤ (Set.range fun r : R => r ^ (p ^ e)))
    have hS_eq : S = Subring.closure (Set.range F) := by
      have hr : Set.range F = Set.range fun r : R => r ^ q := by
        ext y
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨r, hF_apply r⟩
        · rintro ⟨r, rfl⟩; exact ⟨r, hF_apply r⟩
      have h1 : (Algebra.adjoin ℤ (Set.range fun r : R => r ^ (p ^ e))) =
          subalgebraOfSubring (Subring.closure (Set.range fun r : R => r ^ (p ^ e))) :=
        Algebra.adjoin_int (Set.range fun r : R => r ^ (p ^ e))
      have hr2 : Subring.closure (Set.range fun r : R => r ^ (p ^ e)) =
          Subring.closure (Set.range F) := by rw [hr]
      apply le_antisymm
      · intro x hx
        dsimp only [S] at hx
        have hx' : x ∈ Algebra.adjoin ℤ (Set.range fun r : R => r ^ (p ^ e)) :=
          (Subalgebra.mem_toSubring).mp hx
        rw [h1] at hx'
        change x ∈ Subring.closure (Set.range fun r : R => r ^ (p ^ e)) at hx'
        rwa [hr2] at hx'
      · rw [Subring.closure_le]
        intro y hy
        obtain ⟨r, rfl⟩ := hy
        dsimp only [S]
        exact (Subalgebra.mem_toSubring (S := Algebra.adjoin ℤ (Set.range fun r : R => r ^ (p ^ e)))).mpr (by
          rw [hF_apply]
          exact Algebra.subset_adjoin ⟨r, rfl⟩)
    have hS_range : S = F.range := by
      rw [hS_eq]
      exact le_antisymm (Subring.closure_le.mpr (fun x hx => by
        rw [RingHom.coe_range]
        exact hx)) Subring.subset_closure
    let fS : R →+* ↥S := F.codRestrict S (fun r => by
      rw [hS_range]
      exact RingHom.mem_range.mpr ⟨r, rfl⟩)
    have hfS_apply : ∀ r, (fS r : R) = r ^ q := fun r => hF_apply r
    have hfS_surj : Function.Surjective fS := by
      intro s
      have hs : (s : R) ∈ F.range := by
        rw [← hS_range]
        exact s.2
      rw [RingHom.mem_range] at hs
      obtain ⟨r, hr⟩ := hs
      exact ⟨r, Subtype.ext hr⟩
    haveI hNoethS : IsNoetherianRing ↥S :=
      isNoetherianRing_of_surjective R ↥S fS hfS_surj
    haveI hFinSN : Module.Finite ↥S N := Module.Finite.trans R N
    let P : Submodule ↥S N :=
      { carrier := Set.range φ
        add_mem' := by
          rintro a b ⟨m, rfl⟩ ⟨n, rfl⟩
          exact ⟨m + n, map_add φ m n⟩
        zero_mem' := ⟨0, map_zero φ⟩
        smul_mem' := by
          intro s v hv
          obtain ⟨m, rfl⟩ := hv
          obtain ⟨r, hr⟩ := hfS_surj s
          refine ⟨r • m, ?_⟩
          rw [hsemi r m]
          have hs : (s : R) = r ^ q := by
            have := congrArg Subtype.val hr
            rw [hfS_apply] at this
            exact this.symm
          rw [← hs]
          rfl }
    haveI hNoethSN : IsNoetherian ↥S N := inferInstance
    haveI hNoethSP : IsNoetherian ↥S P := inferInstance
    haveI hFinSP : Module.Finite ↥S P := inferInstance
    obtain ⟨n, v, hvspan⟩ := Module.Finite.exists_fin (R := ↥S) (M := ↥P)
    choose mfun hmfun using fun i : Fin n => (v i).2
    have hgen : ∀ m : M, m ∈ Submodule.span R (Set.range mfun) := by
      intro m
      have hmem : (⟨φ m, ⟨m, rfl⟩⟩ : ↥P) ∈ Submodule.span ↥S (Set.range v) := by
        rw [hvspan]
        exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hcR : ∀ i, ∃ r : R, r ^ q = (c i : R) := by
        intro i
        obtain ⟨r, hr⟩ := hfS_surj (c i)
        refine ⟨r, ?_⟩
        have := congrArg Subtype.val hr
        rw [hfS_apply] at this
        exact this
      choose rfun hrfun using hcR
      have hcN : ∑ i, c i • (v i : N) = φ m := by
        have := congrArg (fun z : ↥P => (z : N)) hc
        simpa using this
      have hφsum : φ (∑ i, rfun i • mfun i) = φ m := by
        rw [map_sum φ]
        calc ∑ i, φ (rfun i • mfun i) = ∑ i, (rfun i ^ q) • φ (mfun i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hsemi]
            _ = ∑ i, c i • (v i : N) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hrfun i, hmfun i]
                rfl
            _ = φ m := hcN
      have hval : ∑ i, rfun i • mfun i = m := hφ hφsum
      rw [← hval]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have htop : (⊤ : Submodule R M).FG := by
      rw [Submodule.fg_def]
      exact ⟨Set.range mfun, Set.finite_range _, le_antisymm le_top (fun m _ => hgen m)⟩
    exact Module.Finite.of_fg_top htop

/-- **E8c-b2. Separable part.** With `K₀ = Frac C[y]` and `F_s` the separable closure of `K₀` in
`F`, the integral closure of `C[y]` in `F_s` is finite (E8c-1 `integralClosure_finite_separable`;
`C[y]` is integrally closed and Noetherian). -/
theorem finite_integralClosure_separableClosure [PerfectField C] {n : ℕ} (F : Type*) [Field F]
    [Algebra (MvPolynomial (Fin n) C) F] [Algebra (FractionRing (MvPolynomial (Fin n) C)) F]
    [IsScalarTower (MvPolynomial (Fin n) C) (FractionRing (MvPolynomial (Fin n) C)) F]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin n) C)) F] :
    Module.Finite (MvPolynomial (Fin n) C)
      (integralClosure (MvPolynomial (Fin n) C)
        (separableClosure (FractionRing (MvPolynomial (Fin n) C)) F)) := by
  classical
  let A0 := MvPolynomial (Fin n) C
  let K0 := FractionRing A0
  let L0 := ↥(separableClosure K0 F)
  let T0 := integralClosure A0 L0
  have : FiniteDimensional K0 L0 := inferInstance
  have : Algebra.IsSeparable K0 L0 := separableClosure.isSeparable K0 F
  exact CarlitzAxSchanuel.Bridge.integralClosure_finite_separable
    (A0 := A0) (K0 := K0) (L0 := L0) (T0 := T0)

/-- **E8c-b. Noether finiteness over a polynomial ring** (char `p`, `C` perfect). For a finite
extension `F` of `Frac C[y₁..yₙ]`, the integral closure of `C[y]` in `F` is finite. Route
(E8c-2/3, E8c-1): in an algebraic closure, `F·Frac(C[y])^{1/q}` is separable over
`Frac(C[y^{1/q}])` for `q = p^e` large (E8c-2); `C[y^{1/q}]` is a polynomial ring, integrally
closed, so its integral closure there is finite (E8c-1); it is finite over `C[y]` (E8c-3); the
integral closure of `C[y]` in `F` is a submodule, and `C[y]` is Noetherian. *Preferred asm (no
algebraic closure):* E8c-2 gives `x^q ∈ F_s` for all `x`; `x ↦ x^q` embeds the closure in `F`
into the closure in `F_s` (E8c-b2), `q`-semilinearly; `C[y]` is finite over `C[y^q]` (E8c-3);
conclude with E8c-b1. -/
theorem finite_integralClosure_mvPolynomial [PerfectField C] {n : ℕ} (F : Type*) [Field F]
    [Algebra (MvPolynomial (Fin n) C) F] [Algebra (FractionRing (MvPolynomial (Fin n) C)) F]
    [IsScalarTower (MvPolynomial (Fin n) C) (FractionRing (MvPolynomial (Fin n) C)) F]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin n) C)) F] :
    Module.Finite (MvPolynomial (Fin n) C) (integralClosure (MvPolynomial (Fin n) C) F) := by
  classical
  let A := MvPolynomial (Fin n) C
  let K0 := FractionRing A
  have h_inj_AK0 : Function.Injective (algebraMap A K0) :=
    IsFractionRing.injective A K0
  have h_inj_K0F : Function.Injective (algebraMap K0 F) :=
    RingHom.injective (algebraMap K0 F)
  have h_inj_AF : Function.Injective (algebraMap A F) := by
    have hcomp : algebraMap A F = (algebraMap K0 F).comp (algebraMap A K0) :=
      IsScalarTower.algebraMap_eq A K0 F
    rw [hcomp]
    exact h_inj_K0F.comp h_inj_AK0
  obtain ⟨p, hcp⟩ := CharP.exists C
  haveI : CharP C p := hcp
  haveI hCharA : CharP A p := by infer_instance
  haveI hCharK0 : CharP K0 p := charP_of_injective_algebraMap h_inj_AK0 p
  haveI hCharF : CharP F p := charP_of_injective_algebraMap h_inj_AF p
  rcases CharP.char_is_prime_or_zero C p with hprime | hp0
  · haveI : Fact p.Prime := ⟨hprime⟩
    let Fs := ↥(separableClosure K0 F)
    let B := integralClosure A F
    let Bs := integralClosure A Fs
    have h_inj_K0Fs : Function.Injective (algebraMap K0 (separableClosure K0 F)) :=
      RingHom.injective (algebraMap K0 (separableClosure K0 F))
    haveI hCharFs : CharP Fs p :=
      charP_of_injective_algebraMap h_inj_K0Fs p
    obtain ⟨e, hsep⟩ := exists_pow_mem_separableClosure (F := K0) (E := F) (p := p)
    haveI hFinBs : Module.Finite A Bs :=
      finite_integralClosure_separableClosure (C := C) (n := n) (F := F)
    let q := p ^ e
    have hint_to_Fs : ∀ {y : F} (hy : y ∈ separableClosure K0 F),
        IsIntegral A y → IsIntegral A (⟨y, hy⟩ : Fs) := by
      intro y hy h
      let f : Fs →ₐ[A] F := (separableClosure K0 F).val.restrictScalars A
      exact (isIntegral_algHom_iff (x := (⟨y, hy⟩ : Fs)) f
        (separableClosure K0 F).val.injective).mp h
    let φ : B →+ Bs :=
      { toFun := fun x =>
          ⟨⟨x.1 ^ q, hsep x.1⟩, by
            have hxint : IsIntegral A x.1 := (mem_integralClosure_iff A F).mp x.2
            exact hint_to_Fs (hsep x.1) (hxint.pow q)⟩
        map_zero' := by
          apply Subtype.ext
          apply Subtype.ext
          change (0 : F) ^ q = (0 : F)
          rw [zero_pow (pow_ne_zero e hprime.ne_zero)]
        map_add' := fun x y => by
          apply Subtype.ext
          apply Subtype.ext
          change (x.1 + y.1) ^ q = x.1 ^ q + y.1 ^ q
          exact add_pow_char_pow x.1 y.1 p e }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      have hpow : x.1 ^ q = y.1 ^ q := by
        have := congrArg (fun z : Bs => ((z : Fs) : F)) hxy
        simpa [φ, q] using this
      exact iterateFrobenius_inj F p e (by
        rw [iterateFrobenius_def, iterateFrobenius_def]
        exact hpow)
    have hφ_semi : ∀ (r : A) (m : B), φ (r • m) = r ^ q • φ m := by
      intro r m
      apply Subtype.ext
      apply Subtype.ext
      have hL : (((φ (r • m) : Bs) : Fs) : F) = (((r • m : B) : F)) ^ q := rfl
      have hM : (((φ m : Bs) : Fs) : F) = (m : F) ^ q := rfl
      have hsmul : ((r • m : B) : F) = algebraMap A F r * (m : F) := by
        rw [Algebra.smul_def]
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      have hsmulR : (((r ^ q • φ m : Bs) : Fs) : F) =
          algebraMap A F (r ^ q) * (((φ m : Bs) : Fs) : F) := by
        rw [Algebra.smul_def]
        simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
        rw [IntermediateField.coe_mul]
        have hfac : (((algebraMap A Fs) (r ^ q) : Fs) : F) = algebraMap A F (r ^ q) := by
          rw [IsScalarTower.algebraMap_apply A K0 Fs, IntermediateField.coe_algebraMap_apply,
            ← IsScalarTower.algebraMap_apply A K0 F]
        rw [hfac]
      rw [hL, hsmul, hsmulR, hM, mul_pow, ← map_pow]
    have hC_root : ∀ c : C, ∃ c' : C, c' ^ q = c := by
      intro c
      obtain ⟨c', hc'⟩ :=
        (bijective_iterateFrobenius (R := C) (p := p) (n := e)).2 c
      exact ⟨c', by simpa [q, iterateFrobenius_def] using hc'⟩
    let S0 : Subalgebra ℤ A := Algebra.adjoin ℤ (Set.range fun r : A => r ^ q)
    let S : Subring A := Subalgebra.toSubring S0
    let T0 : Subalgebra C A :=
      Algebra.adjoin C (Set.range fun i : Fin n => (MvPolynomial.X i : A) ^ q)
    let T : Subring A := Subalgebra.toSubring T0
    have hS_closure : S = Subring.closure
        (Set.range (algebraMap ℤ A) ∪ Set.range fun r : A => r ^ q) := by
      change Subalgebra.toSubring (Algebra.adjoin ℤ (Set.range fun r : A => r ^ q)) = _
      exact Algebra.adjoin_eq_ring_closure _
    have hT_closure : T = Subring.closure
        (Set.range (algebraMap C A) ∪
          Set.range fun i : Fin n => (MvPolynomial.X i : A) ^ q) := by
      change Subalgebra.toSubring
        (Algebra.adjoin C (Set.range fun i : Fin n => (MvPolynomial.X i : A) ^ q)) = _
      exact Algebra.adjoin_eq_ring_closure _
    have hC_mem_T0 : ∀ c : C, (MvPolynomial.C c : A) ∈ T0 := by
      intro c
      have hC : (MvPolynomial.C c : A) = algebraMap C A c := by
        rw [MvPolynomial.algebraMap_apply]
        simp
      rw [hC]
      exact T0.algebraMap_mem c
    have hX_mem_T0 : ∀ i : Fin n, (MvPolynomial.X i : A) ^ q ∈ T0 :=
      fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    have hpow_mem_T0 : ∀ r : A, r ^ q ∈ T0 := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
          obtain ⟨c', hc'⟩ := hC_root c
          have hCeq : (MvPolynomial.C c : A) = (MvPolynomial.C c') ^ q := by
            rw [← map_pow, hc']
          rw [hCeq]
          exact T0.pow_mem (T0.pow_mem (hC_mem_T0 c') q) q
      | add f g hf hg =>
          have hpq : (f + g) ^ q = f ^ q + g ^ q := by
            simpa [q] using add_pow_char_pow f g p e
          rw [hpq]
          exact T0.add_mem hf hg
      | mul_X f i hf =>
          rw [mul_pow]
          exact T0.mul_mem hf (hX_mem_T0 i)
    have hpow_mem_T : ∀ r : A, r ^ q ∈ T :=
      fun r => (Subalgebra.mem_toSubring (S := T0)).mpr (hpow_mem_T0 r)
    have hC_mem_S : ∀ c : C, (MvPolynomial.C c : A) ∈ S := by
      intro c
      obtain ⟨c', hc'⟩ := hC_root c
      have hCe : (MvPolynomial.C c : A) = (MvPolynomial.C c') ^ q := by
        rw [← map_pow, hc']
      rw [hCe, hS_closure]
      exact Subring.subset_closure (Set.mem_union_right _ ⟨MvPolynomial.C c', rfl⟩)
    have hST_le : S ≤ T := by
      rw [hS_closure]
      refine Subring.closure_le.mpr ?_
      rintro x (⟨k, rfl⟩ | ⟨r, rfl⟩)
      · simpa using T.intCast_mem k
      · exact hpow_mem_T r
    have hTS_le : T ≤ S := by
      rw [hT_closure]
      refine Subring.closure_le.mpr ?_
      rintro x (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · have hC : algebraMap C A c = (MvPolynomial.C c : A) := by
          rw [MvPolynomial.algebraMap_apply]
          simp
        rw [hC]
        exact hC_mem_S c
      · rw [hS_closure]
        exact Subring.subset_closure
          (Set.mem_union_right _ ⟨(MvPolynomial.X i : A), rfl⟩)
    have hST : S = T := le_antisymm hST_le hTS_le
    have hFinT0 : Module.Finite T0 A :=
      CarlitzAxSchanuel.Bridge.mvPolynomial_finite_over_qth_powers (C := C) (n := n) q
        (pow_pos hprime.pos e)
    have hR : Module.Finite (Subalgebra.toSubring
        (Algebra.adjoin ℤ (Set.range fun r : A => r ^ (p ^ e))) : Subring A) A := by
      change Module.Finite S A
      rw [hST]
      exact hFinT0
    exact finite_of_frobenius_embedding (p := p) (e := e) (R := A) (M := B) (N := Bs)
      hR φ hφ_inj hφ_semi
  · haveI : CharP C 0 := by simpa [hp0] using hcp
    haveI : CharP K0 0 := by simpa [hp0] using hCharK0
    haveI hZeroC : CharZero C := CharP.charP_to_charZero C
    haveI : CharZero K0 := CharP.charP_to_charZero K0
    haveI : Algebra.IsIntegral K0 F := Algebra.IsIntegral.of_finite K0 F
    haveI : Algebra.IsSeparable K0 F := Algebra.IsSeparable.of_integral K0 F
    exact CarlitzAxSchanuel.Bridge.integralClosure_finite_separable
      (A0 := A) (K0 := K0) (L0 := F) (T0 := integralClosure A F)


/-- **E8c. Noether finiteness over a perfect field.** The integral closure of a finitely
generated domain `B` over a perfect field in its fraction field is a finite `B`-module. Route
E8c-4: Noether normalization `C[y] ⊆ B` (Mathlib), E8c-3 `mvPolynomial_finite_over_qth_powers`
and E8c-2 pass to a separable extension over `C[y^{1/q}]`, then E8c-1
`integralClosure_finite_separable`; a submodule of a finite module over a Noetherian ring is
finite. -/
/- *asm*: E8c-a, E8c-b for `F = Frac B` (`B` integral over `C[y]`, so its closure lies in that of
`C[y]`), Noetherian submodule. -/
theorem finite_integralClosure_of_finiteType {B : Type*} [CommRing B] [IsDomain B] [Algebra C B]
    [Algebra.FiniteType C B] [PerfectField C] :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  classical
  obtain ⟨n, φ, hφinj, hφfin⟩ := exists_noether_normalization (C := C) (B := B)
  let A := MvPolynomial (Fin n) C
  letI : Algebra A B := φ.toRingHom.toAlgebra
  have hAB : algebraMap A B = φ.toRingHom := rfl
  haveI : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  change Module.Finite A B at hφfin
  haveI : Module.Finite A B := hφfin
  haveI : IsNoetherianRing A := MvPolynomial.isNoetherianRing
  let K := FractionRing A
  let S := Localization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))
  haveI : IsScalarTower A B S := inferInstance
  have hABinj : Function.Injective (algebraMap A B) := by
    rw [hAB]
    exact hφinj
  have hden : Algebra.algebraMapSubmonoid B (nonZeroDivisors A) ≤ nonZeroDivisors B := by
    change Submonoid.map (algebraMap A B) (nonZeroDivisors A) ≤ nonZeroDivisors B
    exact map_le_nonZeroDivisors_of_injective (algebraMap A B) hABinj le_rfl
  haveI : IsDomain S := IsLocalization.isDomain_localization hden
  have hBS : Function.Injective (algebraMap B S) := IsLocalization.injective S hden
  let f : K →+* S := IsLocalization.lift (M := nonZeroDivisors A)
    (g := algebraMap A S) (fun y => IsLocalization.map_units S
      ⟨algebraMap A B y, Algebra.mem_algebraMapSubmonoid_of_mem y⟩)
  letI : Algebra K S := f.toAlgebra
  have hf : f.comp (algebraMap A K) = algebraMap A S := by
    simpa [f] using IsLocalization.lift_comp (M := nonZeroDivisors A)
      (g := algebraMap A S)
      (fun y => IsLocalization.map_units S
        ⟨algebraMap A B y, Algebra.mem_algebraMapSubmonoid_of_mem y⟩)
  haveI : IsScalarTower A K S := IsScalarTower.of_algebraMap_eq' hf.symm
  haveI : FiniteDimensional K S := Module.Finite.of_isLocalization A B (nonZeroDivisors A)
  haveI : IsLocalization (nonZeroDivisors B) S := IsLocalization.of_le
    (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (nonZeroDivisors B) hden (fun b hb =>
      FiniteDimensional.isUnit K (fun h => by
        apply (mem_nonZeroDivisors_iff_ne_zero.mp hb)
        apply hBS
        simpa using h))
  have hclosure : Module.Finite A (integralClosure A S) := by
    letI : Field S := fieldOfFiniteDimensional K S
    exact finite_integralClosure_mvPolynomial (C := C) S
  let T := integralClosure B S
  haveI : IsScalarTower A B T := inferInstance
  haveI : IsScalarTower B T S := inferInstance
  haveI : IsScalarTower A T S := IsScalarTower.to₁₃₄ A B T S
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let incl : T →ₗ[A] integralClosure A S :=
    { toFun := fun x => ⟨x.1, isIntegral_trans (R := A) x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (algebraMap T S) x y)
      map_smul' := fun a x => Subtype.ext (by simp [Algebra.smul_def]) }
  have hincl : Function.Injective incl := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : integralClosure A S => (z : S)) hxy
  haveI : IsNoetherian A (integralClosure A S) := inferInstance
  have hfg : (Submodule.map incl ⊤).FG := IsNoetherian.noetherian _
  haveI : Module.Finite A T := Module.Finite.of_fg_top <| by
    rw [← Submodule.fg_map_iff incl hincl]
    exact hfg
  haveI : IsScalarTower A B T := inferInstance
  haveI : Module.Finite B T := Module.Finite.of_restrictScalars_finite A B T
  let e : integralClosure B S ≃ₐ[B] integralClosure B (FractionRing B) :=
    (IsLocalization.algEquiv (nonZeroDivisors B) S (FractionRing B)).mapIntegralClosure
  exact Module.Finite.equiv (e.toLinearEquiv) 

/-- **E8e-a. `K[s]` embeds into `Frac(A)` over the Rees algebra `A`** (`s ∈ A`,
`gᵢ = (gᵢ s)/s`, and `K = C(g)`). -/
theorem exists_embedding_fractionRing_rees {E : Type*} [Field E] [Algebra C E] {r : ℕ}
    (g : Fin r → E) (hg : IntermediateField.adjoin C (Set.range g) = ⊤) :
    ∃ φ : Polynomial E →ₐ[reesAlg (C := C) g] FractionRing (reesAlg (C := C) g),
      Function.Injective φ := by
  classical
  let R : Subalgebra C (Polynomial E) := reesAlg (C := C) g
  let a : R →ₐ[C] (FractionRing (Polynomial E)) := IsScalarTower.toAlgHom C R (FractionRing (Polynomial E))
  have hainj : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    have hv : (algebraMap (Polynomial E) (FractionRing (Polynomial E))) (x : Polynomial E) =
        (algebraMap (Polynomial E) (FractionRing (Polynomial E))) (y : Polynomial E) := by
      simpa [a, IsScalarTower.algebraMap_apply] using h
    exact IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E)) hv
  let f : FractionRing R →ₐ[C] (FractionRing (Polynomial E)) := IsFractionRing.liftAlgHom hainj
  let F := f.fieldRange
  have hbase_mem (x : R) : a x ∈ F := by
    rw [AlgHom.mem_fieldRange]
    refine ⟨algebraMap R (FractionRing R) x, ?_⟩
    simp [f, a]
  have hXmem0 : (Polynomial.X : Polynomial E) ∈ reesAlg (C := C) g := by
    unfold reesAlg
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hgiXmem0 (i : Fin r) : (Polynomial.C (g i) * Polynomial.X : Polynomial E) ∈
      reesAlg (C := C) g := by
    unfold reesAlg
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  let xR : R := ⟨Polynomial.X, hXmem0⟩
  let giXR (i : Fin r) : R := ⟨Polynomial.C (g i) * Polynomial.X, hgiXmem0 i⟩
  have hXmem : a xR ∈ F := hbase_mem xR
  have hgiXmem (i : Fin r) : a (giXR i) ∈ F := hbase_mem (giXR i)
  have hXpoly_ne : (algebraMap (Polynomial E) (FractionRing (Polynomial E)))
      (Polynomial.X : Polynomial E) ≠ 0 := by
    intro hx
    exact Polynomial.X_ne_zero
      ((IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E))) (by simpa using hx))
  have hratio (i : Fin r) : a (giXR i) / a xR =
      algebraMap E (FractionRing (Polynomial E)) (g i) := by
    have hright : a xR = (algebraMap (Polynomial E) (FractionRing (Polynomial E)))
        (Polynomial.X : Polynomial E) := by
      simp [a, xR]
    have hXne : a xR ≠ 0 := by rw [hright]; exact hXpoly_ne
    apply (div_eq_iff hXne).2
    have hleft : a (giXR i) = (algebraMap (Polynomial E) (FractionRing (Polynomial E)))
        (Polynomial.C (g i) * Polynomial.X) := by
      simp [a, giXR]
    rw [hleft, hright, map_mul]
    have hc : (algebraMap (Polynomial E) (FractionRing (Polynomial E))) (Polynomial.C (g i)) =
        algebraMap E (FractionRing (Polynomial E)) (g i) := by
      rw [← Polynomial.algebraMap_eq]
      exact (IsScalarTower.algebraMap_apply E (Polynomial E) (FractionRing (Polynomial E)) (g i)).symm
    rw [hc]
  have hgi_mem (i : Fin r) : algebraMap E (FractionRing (Polynomial E)) (g i) ∈ F := by
    have hm := F.div_mem (hgiXmem i) hXmem
    rw [hratio] at hm
    exact hm
  have hcoeff_mem (z : E) : algebraMap E (FractionRing (Polynomial E)) z ∈ F := by
    have hz : z ∈ IntermediateField.adjoin C (Set.range g) := by
      rw [hg]
      exact Set.mem_univ z
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hgi_mem i
    | algebraMap c => exact F.algebraMap_mem c
    | add x y hx hy ihx ihy =>
      simpa only [map_add] using F.add_mem ihx ihy
    | inv x hx ih =>
      simpa only [map_inv₀] using F.inv_mem ih
    | mul x y hx hy ihx ihy =>
      simpa only [map_mul] using F.mul_mem ihx ihy
  have hXpow (n : ℕ) : (algebraMap (Polynomial E) (FractionRing (Polynomial E)))
      (Polynomial.X : Polynomial E) ^ n ∈ F := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact F.mul_mem ih hXmem
  have hpoly_mem (Q : Polynomial E) :
      (algebraMap (Polynomial E) (FractionRing (Polynomial E))) Q ∈ F := by
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simpa only [map_add] using F.add_mem hP hQ
    | monomial n z =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hc : (algebraMap (Polynomial E) (FractionRing (Polynomial E))) (Polynomial.C z) =
          algebraMap E (FractionRing (Polynomial E)) z := by
        rw [← Polynomial.algebraMap_eq]
        exact (IsScalarTower.algebraMap_apply E (Polynomial E) (FractionRing (Polynomial E)) z).symm
      rw [hc]
      exact F.mul_mem (hcoeff_mem z) (hXpow n)
  have hF : F = ⊤ := by
    apply IntermediateField.ext
    intro z
    constructor
    · intro _
      exact IntermediateField.mem_top
    · intro _
      obtain ⟨u, v, hv, huv⟩ := IsFractionRing.div_surjective (Polynomial E) z
      rw [← huv]
      exact F.div_mem (hpoly_mem u) (hpoly_mem v)
  have hfsurj : Function.Surjective f := AlgHom.fieldRange_eq_top.mp hF
  let e : FractionRing R ≃ₐ[C] (FractionRing (Polynomial E)) :=
    AlgEquiv.ofBijective f ⟨f.injective, hfsurj⟩
  let ψ : Polynomial E →+* FractionRing R :=
    (e.symm.toRingHom).comp (algebraMap (Polynomial E) (FractionRing (Polynomial E)))
  have hbase (x : R) : f (algebraMap R (FractionRing R) x) =
      (algebraMap (Polynomial E) (FractionRing (Polynomial E))) (x : Polynomial E) := by
    simp [f, a]
    exact IsScalarTower.algebraMap_apply R (Polynomial E) (FractionRing (Polynomial E)) x
  have hcomm (x : R) : ψ ((algebraMap R (Polynomial E)) x) =
      (algebraMap R (FractionRing R)) x := by
    apply e.injective
    calc
      e (ψ ((algebraMap R (Polynomial E)) x)) =
          (algebraMap (Polynomial E) (FractionRing (Polynomial E))) ((algebraMap R (Polynomial E)) x) := by
            simp [ψ]
      _ = f (algebraMap R (FractionRing R) x) := by
            rw [hbase]
            simp [Subalgebra.algebraMap_apply]
      _ = e (algebraMap R (FractionRing R) x) := rfl
  let φ : Polynomial E →ₐ[R] FractionRing R := AlgHom.mk ψ hcomm
  have hψ : Function.Injective ψ :=
    e.symm.injective.comp (IsFractionRing.injective (Polynomial E) (FractionRing (Polynomial E)))
  exact ⟨φ, hψ⟩

/-- **E8e. Finite closure of the Rees algebra in `K[s]`.** For `K = C(g)`, `Frac(A) = K(s)`, so
E8c applies; elements of `K[s]` integral over `A` lie in the integral closure. *asm*: E8e-a, E8c
for `A` (f.g. domain), and `K[s] ∩ closure` is a submodule of a finite module over the
Noetherian `A`, hence finitely generated. -/
theorem exists_finite_closure_rees [PerfectField C] {E : Type*} [Field E] [Algebra C E] {r : ℕ}
    (g : Fin r → E) (hg : IntermediateField.adjoin C (Set.range g) = ⊤) :
    ∃ W : Finset (Polynomial E), ∀ y : Polynomial E, IsIntegral (reesAlg (C := C) g) y →
      y ∈ Submodule.span (reesAlg (C := C) g) (W : Set (Polynomial E)) := by
  classical
  let R : Subalgebra C (Polynomial E) := reesAlg (C := C) g
  let S : Set (Polynomial E) := insert Polynomial.X
    (Set.range fun i : Fin r => Polynomial.C (g i) * Polynomial.X)
  have hSfin : S.Finite := by
    dsimp [S]
    exact Set.finite_insert.mpr (Set.finite_range _)
  haveI hFiniteType : Algebra.FiniteType C R := by
    change Algebra.FiniteType C (Algebra.adjoin C S)
    exact Algebra.FiniteType.adjoin_of_finite hSfin
  haveI hNoetherianR : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing C R
  have hClosureFinite : Module.Finite R (integralClosure R (FractionRing R)) :=
    finite_integralClosure_of_finiteType (C := C) (B := R)
  obtain ⟨φ, hφ⟩ := exists_embedding_fractionRing_rees (C := C) g hg
  letI hFracSMul : SMul (reesAlg (C := C) g) (FractionRing (reesAlg (C := C) g)) :=
    Algebra.toSMul
  let j : integralClosure (reesAlg (C := C) g) (Polynomial E) →ₗ[reesAlg (C := C) g]
      integralClosure (reesAlg (C := C) g) (FractionRing (reesAlg (C := C) g)) :=
    { toFun := fun z => ⟨φ (z : Polynomial E), IsIntegral.map (R := reesAlg (C := C) g)
          (A := reesAlg (C := C) g) φ z.2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add φ (x : Polynomial E) (y : Polynomial E)
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact map_smul φ c (x : Polynomial E) }
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    exact hφ (congrArg Subtype.val h)
  letI hClosureFinite' : Module.Finite (reesAlg (C := C) g)
      (integralClosure (reesAlg (C := C) g) (FractionRing (reesAlg (C := C) g))) := by
    simpa [R] using hClosureFinite
  have hFinite : Module.Finite (reesAlg (C := C) g)
      (integralClosure (reesAlg (C := C) g) (Polynomial E)) :=
    Module.Finite.of_injective j hj
  letI hFinite' : Module.Finite (reesAlg (C := C) g)
      (integralClosure (reesAlg (C := C) g) (Polynomial E)) := hFinite
  obtain ⟨n, v, hvspan⟩ := Module.Finite.exists_fin
    (R := reesAlg (C := C) g) (M := integralClosure (reesAlg (C := C) g) (Polynomial E))
  let W : Finset (Polynomial E) := Finset.univ.image fun i => (v i : Polynomial E)
  refine ⟨W, fun y hy => ?_⟩
  let z : integralClosure (reesAlg (C := C) g) (Polynomial E) := ⟨y, hy⟩
  have hzspan : z ∈ Submodule.span (reesAlg (C := C) g) (Set.range v) := by
    rw [hvspan]
    exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hzspan
  obtain ⟨c, hc⟩ := hzspan
  have hsum : ∑ i, c i • (v i : Polynomial E) = y := by
    have h := congrArg (fun z : integralClosure (reesAlg (C := C) g) (Polynomial E) => (z : Polynomial E)) hc
    simpa [z] using h
  rw [← hsum]
  refine Submodule.sum_mem _ fun i hi => ?_
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Helper (E8d): elements of the Rees algebra have constant coefficient in `C` and linear
coefficient in `span_C (1, g₁, …, g_r)`. -/
theorem reesAlg_coeff {E : Type*} [Field E] [Algebra C E] {r : ℕ} (g : Fin r → E)
    (a : Polynomial E) (ha : a ∈ reesAlg (C := C) g) :
    (∃ c : C, a.coeff 0 = algebraMap C E c) ∧
      a.coeff 1 ∈ Submodule.span C (insert (1 : E) (Set.range g)) := by
  unfold reesAlg at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact ⟨⟨0, by simp⟩, by simpa using Submodule.subset_span (Set.mem_insert _ _)⟩
    · obtain ⟨i, rfl⟩ := h
      have h1 : (Polynomial.C (g i) * Polynomial.X : Polynomial E).coeff 1 = g i := by simp
      exact ⟨⟨0, by simp⟩, by
        rw [h1]; exact Submodule.subset_span (Set.mem_insert_of_mem (1 : E) (Set.mem_range_self i))⟩
  | algebraMap c =>
    refine ⟨⟨c, by simp [Polynomial.algebraMap_apply]⟩, ?_⟩
    simp [Polynomial.algebraMap_apply]
  | add x y hx hy ihx ihy =>
    obtain ⟨⟨c, hc⟩, h1⟩ := ihx
    obtain ⟨⟨d, hd⟩, h2⟩ := ihy
    refine ⟨⟨c + d, by simp [hc, hd]⟩, ?_⟩
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ h1 h2
  | mul x y hx hy ihx ihy =>
    obtain ⟨⟨c, hc⟩, h1⟩ := ihx
    obtain ⟨⟨d, hd⟩, h2⟩ := ihy
    refine ⟨⟨c * d, by simp [Polynomial.coeff_mul, hc, hd]⟩, ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [hc, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ h2
    · rw [hd, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ h1

/-- **E8d. Degree-one parts are finite-dimensional.** -/
theorem exists_fd_of_finite_closure {E : Type*} [Field E] [Algebra C E] {r : ℕ} (g : Fin r → E)
    (W : Finset (Polynomial E))
    (hW : ∀ y : Polynomial E, IsIntegral (reesAlg (C := C) g) y →
      y ∈ Submodule.span (reesAlg (C := C) g) (W : Set (Polynomial E))) :
    ∃ V : Submodule C E, FiniteDimensional C V ∧
      ∀ x : E, IsIntegral (reesAlg (C := C) g) (Polynomial.C x * Polynomial.X) → x ∈ V := by
  classical
  let S : Finset E := W.image (fun w => w.coeff 1) ∪ W.image (fun w => w.coeff 0) ∪
    (W ×ˢ (Finset.univ : Finset (Fin r))).image (fun q => g q.2 * q.1.coeff 0)
  refine ⟨Submodule.span C (S : Set E), inferInstance, fun x hx => ?_⟩
  have hspan := hW _ hx
  rw [Submodule.mem_span_finset] at hspan
  obtain ⟨f, -, hsum⟩ := hspan
  have hx1 : x = ∑ w ∈ W, ((f w : reesAlg (C := C) g) * w).coeff 1 := by
    have h1 := congrArg (fun q : Polynomial E => q.coeff 1) hsum
    simp only [Polynomial.finsetSum_coeff] at h1
    simp only [Subalgebra.smul_def, Algebra.smul_def] at h1
    simpa using h1.symm
  rw [hx1]
  refine Submodule.sum_mem _ fun w hw => ?_
  have hmem := reesAlg_coeff (C := C) g (f w : Polynomial E) (f w).2
  obtain ⟨⟨c, hc⟩, h1⟩ := hmem
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, zero_add]
  have hw1 : w.coeff 1 ∈ Submodule.span C (S : Set E) :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w, hw, rfl⟩))))
  have hw0 : w.coeff 0 ∈ Submodule.span C (S : Set E) :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w, hw, rfl⟩))))
  refine Submodule.add_mem _ ?_ ?_
  · rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hw1
  · -- `(f w)₁ · w₀`, with `(f w)₁ ∈ span_C (1, g)`
    have key : ∀ m ∈ Submodule.span C (insert (1 : E) (Set.range g)),
        m * w.coeff 0 ∈ Submodule.span C (S : Set E) := by
      intro m hm
      induction hm using Submodule.span_induction with
      | mem m hm =>
        rcases Set.mem_insert_iff.mp hm with rfl | ⟨i, rfl⟩
        · simpa using hw0
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(w, i), Finset.mem_product.mpr ⟨hw, Finset.mem_univ i⟩, rfl⟩)))
      | zero => simp
      | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
      | smul a m _ hm => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hm
    exact key _ h1

/-- **L1.6. Finite-dimensionality of the roots** (first half of ms Lemma `finite`). If all
partial sums `S_b = evalTrunc A g b` are `p^b`-th powers of elements of `K = C(g)`, then those roots
`z_b` can all be taken in one finite-dimensional `C`-subspace of `L`.

Route: `z_b^{p^b} = S_b` has degree `≤ p^{b−1}` in `g`, so `z_b·s` is integral over the Rees
algebra `C[g][s]` and lies in degree 1 of its integral closure, which is a finite `C`-space
(finiteness of integral closure for f.g. domains). Further split on request. -/
/- **E8 assembly route.** `gK` = `g` in `K` (from `hK`), `K = C(gK)` as a field; E8b, E8e, E8d in
`E = K`; push `V` forward to `L` (`Submodule.map` along `K.val`). -/
theorem exists_finiteDimensional_roots [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    (A : Fin rg → SkewSeries C p) (hA : ∀ b ≥ 1, IsPowIn (p := p) K b (evalTrunc A g b)) :
    ∃ V : Submodule C L, FiniteDimensional C V ∧
      ∀ b ≥ 1, ∃ z ∈ V, z ∈ K ∧ evalTrunc A g b = z ^ (p ^ b) := by
  classical
  subst hK
  set K' := IntermediateField.adjoin C (Set.range g) with hK'
  let gK : Fin rg → K' := fun i => ⟨g i, IntermediateField.subset_adjoin C _ ⟨i, rfl⟩⟩
  have hgen : IntermediateField.adjoin C (Set.range gK) = ⊤ := by
    apply IntermediateField.map_injective K'.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    have : (K'.val ∘ gK) = g := rfl
    rw [this]
    ext x
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  haveI : PerfectField C := inferInstance
  obtain ⟨W, hW⟩ := exists_finite_closure_rees (C := C) gK hgen
  obtain ⟨V₀, hV₀, hV₀'⟩ := exists_fd_of_finite_closure (C := C) gK W hW
  refine ⟨V₀.map K'.val.toLinearMap, ?_, ?_⟩
  · haveI := hV₀
    exact Module.Finite.map V₀ K'.val.toLinearMap
  · intro b hb
    obtain ⟨z, hzK, hz⟩ := hA b hb
    have hint := isIntegral_root_mul_X g K' gK (fun i => rfl) A b hb ⟨z, hzK⟩ hz
    exact ⟨z, Submodule.mem_map.mpr ⟨⟨z, hzK⟩, hV₀' _ hint, rfl⟩, hzK, hz⟩

/-! ### E9 split (claude-formal, 2026-12-18)

Put `z₀ = 0`. With a `C`-basis `w` of `V`, `z_b = Σ c_{bm} w_m`. (E9a) `z_{b+1}^p = z_b + Σᵢ r_{bi} gᵢ`
with `r_{bi}^{p^b} = a_{ib}`. So `u_b = (r_b, −c_b, c_{b+1}^p)` is a linear relation among
`(g, w, w^p)`; with a basis `ρ_k = (α_k, β_k, γ_k)` of the relation space, `u_b = Σ μ_{bk} ρ_k`.
(E9c) telescoping gives `Y` over `C⟦τ⟧` with `A = Σ Y_k α_k` and `Σ Y_k (β_k + γ_k τ) = 0`.
(E9d) polynomial left kernel `X` of `B = (β + γτ)`, spanning `Y` over `D`. (E9e) `P_j = X_j α`
annihilates `g`, as the rows `[α_k | β_k + γ_k τ]` annihilate `(g, w)`. -/

/-- **E9a. Root recursion.** -/
theorem root_recursion [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L) (A : Fin rg → SkewSeries C p)
    (b : ℕ) (z z' : L) (hz : evalTrunc A g b = z ^ (p ^ b))
    (hz' : evalTrunc A g (b + 1) = z' ^ (p ^ (b + 1))) (r : Fin rg → C)
    (hr : ∀ i, r i ^ (p ^ b) = (A i).coeff b) :
    z' ^ p = z + ∑ i, algebraMap C L (r i) * g i := by
  have hsucc : evalTrunc A g (b + 1) = evalTrunc A g b +
      ∑ i, algebraMap C L ((A i).coeff b) * g i ^ (p ^ b) := by
    unfold evalTrunc
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  have hterm : ∀ i, algebraMap C L ((A i).coeff b) * g i ^ (p ^ b) =
      (algebraMap C L (r i) * g i) ^ (p ^ b) := by
    intro i
    rw [mul_pow, ← map_pow, hr i]
  have hfrob : ∀ (m : ℕ) (u : Fin rg → L), (∑ i, u i) ^ (p ^ m) = ∑ i, u i ^ (p ^ m) := by
    intro m u
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius L p m) u Finset.univ
  have hpow : (z' ^ p) ^ (p ^ b) = (z + ∑ i, algebraMap C L (r i) * g i) ^ (p ^ b) := by
    have e1 : (z' ^ p) ^ (p ^ b) = z' ^ (p ^ (b + 1)) := by
      rw [← pow_mul, ← pow_succ']
    rw [e1, ← hz', hsucc, hz]
    simp only [hterm]
    have := map_add (iterateFrobenius L p b) z (∑ i, algebraMap C L (r i) * g i)
    simp only [iterateFrobenius_def] at this
    rw [this, hfrob]
  exact (iterateFrobenius L p b).injective (by simpa only [iterateFrobenius_def] using hpow)

/-- Helper (E9c): `(Y · const a)ₙ = Yₙ a^{p^n}`. -/
theorem coeff_mul_const_aux (Y : SkewSeries C p) (a : C) (n : ℕ) :
    (Y * const a).coeff n = Y.coeff n * a ^ (p ^ n) := by
  rw [SkewSeries.coeff_mul]
  rw [Finset.sum_eq_single (n, 0)]
  · simp [const]
  · intro x hx hne
    have hx' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have : x.2 ≠ 0 := fun h0 => hne (Prod.ext (by omega) h0)
    simp [const, this, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h

/-- Helper (E9c): coefficients of `Y · (const γ · τ)`. -/
theorem coeff_mul_const_tau_aux (Y : SkewSeries C p) (γ : C) (n : ℕ) :
    (Y * (const γ * tau)).coeff (n + 1) = Y.coeff n * γ ^ (p ^ n) ∧
      (Y * (const γ * tau)).coeff 0 = 0 := by
  have h : Y * (const γ * tau) = (Y * const γ) * tau ^ 1 := by rw [pow_one, mul_assoc]
  rw [h]
  exact ⟨by rw [(coeff_mul_tau_pow (Y * const γ) 1 n).1, coeff_mul_const_aux],
    (coeff_mul_tau_pow (Y * const γ) 1 0).2 0 (by omega)⟩

/-- **E9c. Telescoping in `C⟦τ⟧`.** If `Σ_k μ_{bk} α_k = r_b` (with `r_b^{p^b} = A_b`),
`Σ_k μ_{bk} β_k = −c_b`, `Σ_k μ_{bk} γ_k = c_{b+1}^p` and `c₀ = 0`, then `Y_k = Σ_b τ^b μ_{bk}`
(coefficients `μ_{bk}^{p^b}`) satisfies `A = Σ Y_k α_k` and `Σ Y_k (β_k + γ_k τ) = 0`. -/
theorem telescoping_rows {rg n e : ℕ} (α : Fin e → Fin rg → C) (β γ : Fin e → Fin n → C)
    (A : Fin rg → SkewSeries C p) (c : ℕ → Fin n → C) (hc0 : c 0 = 0) (μ : ℕ → Fin e → C)
    (hg : ∀ b i, (∑ k, μ b k * α k i) ^ (p ^ b) = (A i).coeff b)
    (hw : ∀ b m, ∑ k, μ b k * β k m = - c b m)
    (hwp : ∀ b m, ∑ k, μ b k * γ k m = c (b + 1) m ^ p) :
    ∃ Y : Fin e → SkewSeries C p, (∀ i, A i = ∑ k, Y k * const (α k i)) ∧
      ∀ m, ∑ k, Y k * (const (β k m) + const (γ k m) * tau) = 0 := by
  classical
  let Y : Fin e → SkewSeries C p := fun k => ⟨fun b => μ b k ^ (p ^ b)⟩
  have hsumcoeff : ∀ (s : Finset (Fin e)) (u : Fin e → SkewSeries C p) (t : ℕ),
      (∑ k ∈ s, u k).coeff t = ∑ k ∈ s, (u k).coeff t := by
    intro s u t
    let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    exact map_sum cH u s
  have hfrob : ∀ (b : ℕ) (u : Fin e → C), (∑ k, u k) ^ (p ^ b) = ∑ k, u k ^ (p ^ b) := by
    intro b u
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius C p b) u Finset.univ
  refine ⟨Y, fun i => ?_, fun m => ?_⟩
  · apply SkewSeries.coeff_injective
    funext b
    rw [hsumcoeff]
    simp only [coeff_mul_const_aux, Y]
    rw [← hg b i, hfrob]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
  · apply SkewSeries.coeff_injective
    funext n
    rw [hsumcoeff]
    have hsplit : ∀ k, (Y k * (const (β k m) + const (γ k m) * tau)).coeff n =
        (Y k * const (β k m)).coeff n + (Y k * (const (γ k m) * tau)).coeff n := by
      intro k; rw [mul_add, SkewSeries.coeff_add]
    simp only [hsplit]
    rw [Finset.sum_add_distrib]
    show _ = (0 : SkewSeries C p).coeff n
    rw [SkewSeries.coeff_zero]
    have hβ : ∀ k, (Y k * const (β k m)).coeff n = μ n k ^ (p ^ n) * β k m ^ (p ^ n) := by
      intro k; rw [coeff_mul_const_aux]
    simp only [hβ]
    have e1 : ∑ k, μ n k ^ (p ^ n) * β k m ^ (p ^ n) = (∑ k, μ n k * β k m) ^ (p ^ n) := by
      rw [hfrob]; exact Finset.sum_congr rfl fun k _ => (mul_pow _ _ _).symm
    rw [e1, hw n m]
    have hneg : (-c n m) ^ (p ^ n) = -(c n m ^ (p ^ n)) := by
      simpa only [iterateFrobenius_def] using map_neg (iterateFrobenius C p n) (c n m)
    rw [hneg]
    cases n with
    | zero =>
      have h0 : ∀ k, (Y k * (const (γ k m) * tau)).coeff 0 = 0 := fun k =>
        (coeff_mul_const_tau_aux (Y k) (γ k m) 0).2
      simp [h0, hc0]
    | succ n =>
      have h1 : ∀ k, (Y k * (const (γ k m) * tau)).coeff (n + 1) = μ n k ^ (p ^ n) * γ k m ^ (p ^ n) :=
        fun k => (coeff_mul_const_tau_aux (Y k) (γ k m) n).1
      simp only [h1]
      have e2 : ∑ k, μ n k ^ (p ^ n) * γ k m ^ (p ^ n) = (∑ k, μ n k * γ k m) ^ (p ^ n) := by
        rw [hfrob]; exact Finset.sum_congr rfl fun k _ => (mul_pow _ _ _).symm
      rw [e2, hwp n m, ← pow_mul, ← pow_succ']
      ring

/-- Coefficient formula for a product of skew series as a sum over `i + j = n`. -/
theorem coeff_mul_range_sum (a b : SkewSeries C p) (n : ℕ) :
    (a * b).coeff n = ∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i) ^ (p ^ i) := by
  rw [SkewSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => a.coeff i * b.coeff j ^ (p ^ i)) n

/-- **E9d-a. Left division in `C[τ]`.** For polynomial `a` and `b` with leading coefficient at
`db`, `a = q b + r` with `q` polynomial and `deg r < db`: to kill `a_n τ^n` (`n ≥ db`) use
`c τ^{n−db}` with `c·b_{db}^{p^{n−db}} = a_n` (no roots needed). -/
theorem exists_left_div (a b : SkewSeries C p) (ha : a.IsPoly) (db : ℕ) (hb : b.coeff db ≠ 0)
    (hbd : ∀ t, db < t → b.coeff t = 0) :
    ∃ q r : SkewSeries C p, q.IsPoly ∧ a = q * b + r ∧ ∀ t, db ≤ t → r.coeff t = 0 := by
  obtain ⟨Na, hNa⟩ := ha
  suffices H : ∀ N (a : SkewSeries C p), (∀ t ≥ N, a.coeff t = 0) →
      ∃ q r : SkewSeries C p, q.IsPoly ∧ a = q * b + r ∧ ∀ t, db ≤ t → r.coeff t = 0 from
    H Na a hNa
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a hvan
    by_cases hNdb : N ≤ db
    · refine ⟨0, a, ⟨0, fun n _ => rfl⟩, by rw [zero_mul, zero_add], fun t ht => hvan t (by omega)⟩
    · let n := N - 1
      have hn_lt : n < N := by omega
      have hn_ge_db : db ≤ n := by omega
      by_cases han : a.coeff n = 0
      · have hvan' : ∀ t ≥ n, a.coeff t = 0 := by
          intro t ht
          by_cases htn : t = n
          · subst htn
            exact han
          · exact hvan t (by omega)
        exact ih n hn_lt a hvan'
      · let k := n - db
        have hk_le_n : k ≤ n := by omega
        let x : C := (b.coeff db) ^ (p ^ k)
        have hx_ne : x ≠ 0 := pow_ne_zero _ hb
        let c : C := a.coeff n * x⁻¹
        let q0 : SkewSeries C p := ⟨fun t => if t = k then c else 0⟩
        have hq0_apply : ∀ t, q0.coeff t = if t = k then c else 0 := fun t => rfl
        have hq0_poly : q0.IsPoly := ⟨k + 1, fun t ht => by
          rw [hq0_apply, if_neg (by omega)]⟩
        have hq0b' : ∀ t, (q0 * b).coeff t =
            if k ≤ t then c * (b.coeff (t - k)) ^ (p ^ k) else 0 := by
          intro t
          rw [coeff_mul_range_sum]
          by_cases hkt : k ≤ t
          · rw [if_pos hkt]
            have hk_mem : k ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
            rw [Finset.sum_eq_single_of_mem k hk_mem]
            · rw [hq0_apply, if_pos rfl]
            · intro i _ hik
              rw [hq0_apply, if_neg hik, zero_mul]
          · rw [if_neg hkt]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [hq0_apply, if_neg (by omega), zero_mul]
        have hcoeff_n : (q0 * b).coeff n = a.coeff n := by
          rw [hq0b' n, if_pos (by omega)]
          have hsub : n - k = db := by omega
          rw [hsub]
          change c * (b.coeff db) ^ (p ^ k) = a.coeff n
          change (a.coeff n * ((b.coeff db) ^ (p ^ k))⁻¹) * (b.coeff db) ^ (p ^ k) = a.coeff n
          rw [mul_assoc, inv_mul_cancel₀ hx_ne, mul_one]
        have hq0b_above : ∀ t, n < t → (q0 * b).coeff t = 0 := by
          intro t ht
          rw [hq0b' t, if_pos (by omega)]
          have hzero : b.coeff (t - k) = 0 := hbd (t - k) (by omega)
          have hpne : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
          rw [hzero, zero_pow hpne, mul_zero]
        have hvan' : ∀ t ≥ n, (a - q0 * b).coeff t = 0 := by
          intro t ht
          rw [coeff_sub]
          by_cases htn : t = n
          · subst htn
            rw [hcoeff_n, sub_self]
          · have ht_gt : n < t := by omega
            rw [hvan t (by omega), hq0b_above t ht_gt, sub_zero]
        obtain ⟨q', r, hq'poly, heq', hr⟩ := ih n hn_lt (a - q0 * b) hvan'
        have hq_poly : (q0 + q').IsPoly := by
          obtain ⟨Mq, hMq⟩ := hq'poly
          refine ⟨max (k + 1) Mq, fun t ht => ?_⟩
          rw [coeff_add, hq0_apply, if_neg (by omega),
            hMq t (le_trans (le_max_right _ _) ht), add_zero]
        refine ⟨q0 + q', r, hq_poly, ?_, hr⟩
        calc a = q0 * b + (a - q0 * b) := by abel
          _ = q0 * b + (q' * b + r) := by rw [heq']
          _ = (q0 + q') * b + r := by
            rw [add_mul]
            abel

/-- A nonzero polynomial skew series has a leading nonzero coefficient. -/
theorem exists_leading_coeff {b : SkewSeries C p} (hb : b.IsPoly) (hne : b ≠ 0) :
    ∃ db, b.coeff db ≠ 0 ∧ ∀ t, db < t → b.coeff t = 0 := by
  classical
  obtain ⟨N, hN⟩ := hb
  have hx : ∃ n, b.coeff n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (by ext n; exact h n)
  obtain ⟨n0, hn0⟩ := hx
  have hn0N : n0 < N := by
    by_contra h
    exact hn0 (hN n0 (by omega))
  let db := Nat.findGreatest (fun t => b.coeff t ≠ 0) N
  have hdb : b.coeff db ≠ 0 :=
    Nat.findGreatest_spec (P := fun t => b.coeff t ≠ 0) (m := n0) (n := N) (by omega) hn0
  refine ⟨db, hdb, fun t ht => ?_⟩
  by_cases htN : t ≤ N
  · by_contra hne_t
    exact Nat.findGreatest_is_greatest (P := fun t => b.coeff t ≠ 0) (k := t) (n := N)
      (by simpa [db] using ht) htN hne_t
  · exact hN t (by omega)

/-- Polynomial skew series are closed under zero. -/
theorem isPoly_zero : (0 : SkewSeries C p).IsPoly := ⟨0, fun _ _ => rfl⟩

/-- Polynomial skew series are closed under one. -/
theorem isPoly_one : (1 : SkewSeries C p).IsPoly := ⟨1, fun n hn => by
  rw [coeff_one, if_neg (by omega)]⟩

/-- Polynomial skew series are closed under negation. -/
theorem isPoly_neg {a : SkewSeries C p} (ha : a.IsPoly) : (-a).IsPoly := by
  obtain ⟨M, hM⟩ := ha
  exact ⟨M, fun n hn => by rw [coeff_neg, hM n hn, neg_zero]⟩

/-- Polynomial skew series are closed under addition. -/
theorem isPoly_add {a b : SkewSeries C p} (ha : a.IsPoly) (hb : b.IsPoly) : (a + b).IsPoly := by
  obtain ⟨M, hM⟩ := ha
  obtain ⟨N, hN⟩ := hb
  refine ⟨max M N, fun n hn => ?_⟩
  rw [coeff_add, hM n (le_trans (le_max_left _ _) hn),
    hN n (le_trans (le_max_right _ _) hn), add_zero]

/-- Polynomial skew series are closed under subtraction. -/
theorem isPoly_sub {a b : SkewSeries C p} (ha : a.IsPoly) (hb : b.IsPoly) : (a - b).IsPoly := by
  rw [sub_eq_add_neg]
  exact isPoly_add ha (isPoly_neg hb)

/-- Polynomial skew series are closed under multiplication. -/
theorem isPoly_mul {a b : SkewSeries C p} (ha : a.IsPoly) (hb : b.IsPoly) : (a * b).IsPoly := by
  obtain ⟨M, hM⟩ := ha
  obtain ⟨N, hN⟩ := hb
  refine ⟨M + N, fun t ht => ?_⟩
  rw [coeff_mul_range_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hiM : M ≤ i
  · rw [hM i hiM, zero_mul]
  · have hj : N ≤ t - i := by omega
    have hpne : p ^ i ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [hN (t - i) hj, zero_pow hpne, mul_zero]

/-- **E9d-b1. Two-row Euclid.** For polynomials `a, b` there is a unimodular polynomial `2 × 2`
matrix `W` with `W·(a, b)ᵀ = (g, 0)ᵀ` (induction on `deg b` with E9d-a). -/
theorem exists_two_row_euclid (a b : SkewSeries C p) (ha : a.IsPoly) (hb : b.IsPoly) :
    ∃ (W W' : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) (g : SkewSeries C p),
      (∀ i j, (W i j).IsPoly) ∧ (∀ i j, (W' i j).IsPoly) ∧ W * W' = 1 ∧ W' * W = 1 ∧
      W 0 0 * a + W 0 1 * b = g ∧ W 1 0 * a + W 1 1 * b = 0 := by
  classical
  have hpolyOne : ∀ i j, ((1 : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) i j).IsPoly := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs
    · exact isPoly_one
    · exact isPoly_zero
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨1, 1, a, hpolyOne, hpolyOne, by simp, by simp, ?_, ?_⟩
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
  · obtain ⟨db, hdb, hdb_above⟩ := exists_leading_coeff hb hb0
    suffices H : ∀ d (a b : SkewSeries C p), a.IsPoly → b.IsPoly →
        b.coeff d ≠ 0 → (∀ t, d < t → b.coeff t = 0) →
        ∃ (W W' : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) (g : SkewSeries C p),
          (∀ i j, (W i j).IsPoly) ∧ (∀ i j, (W' i j).IsPoly) ∧ W * W' = 1 ∧ W' * W = 1 ∧
          W 0 0 * a + W 0 1 * b = g ∧ W 1 0 * a + W 1 1 * b = 0 from
      H db a b ha hb hdb hdb_above
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a b ha hb hdb hdb_above
      obtain ⟨q, r, hqpoly, hqr, hrvan⟩ := exists_left_div a b ha d hdb hdb_above
      have hr_eq : r = a - q * b := by
        rw [hqr]
        abel
      let T : Matrix (Fin 2) (Fin 2) (SkewSeries C p) := !![0, 1; 1, -q]
      let T' : Matrix (Fin 2) (Fin 2) (SkewSeries C p) := !![q, 1; 1, 0]
      have hTpoly : ∀ i j, (T i j).IsPoly := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [T]
        · exact isPoly_zero
        · exact isPoly_one
        · exact isPoly_one
        · exact isPoly_neg hqpoly
      have hT'poly : ∀ i j, (T' i j).IsPoly := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp only [T']
        · exact hqpoly
        · exact isPoly_one
        · exact isPoly_one
        · exact isPoly_zero
      have hTT' : T * T' = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [T, T', Matrix.mul_apply, Fin.sum_univ_two]
      have hT'T : T' * T = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [T, T', Matrix.mul_apply, Fin.sum_univ_two]
      by_cases hr0 : r = 0
      · refine ⟨T, T', b, hTpoly, hT'poly, hTT', hT'T, ?_, ?_⟩
        · change T 0 0 * a + T 0 1 * b = b
          simp [T]
        · change T 1 0 * a + T 1 1 * b = 0
          rw [show T 1 0 = 1 from rfl, show T 1 1 = -q from rfl, one_mul, neg_mul]
          have hzero : a - q * b = 0 := by rw [← hr_eq, hr0]
          simpa [sub_eq_add_neg] using hzero
      · have hrpoly : r.IsPoly := ⟨d, fun t ht => hrvan t ht⟩
        obtain ⟨d', hd'ne, hd'_above⟩ := exists_leading_coeff hrpoly hr0
        have hd'_lt : d' < d := by
          by_contra h
          exact hd'ne (hrvan d' (by omega))
        obtain ⟨W1, W1', g, hW1p, hW1'p, hW1W1', hW1'W1, hrow0, hrow1⟩ :=
          ih d' hd'_lt b r hb hrpoly hd'ne hd'_above
        have hWp : ∀ i j, ((W1 * T) i j).IsPoly := by
          intro i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          exact isPoly_add (isPoly_mul (hW1p i 0) (hTpoly 0 j))
            (isPoly_mul (hW1p i 1) (hTpoly 1 j))
        have hW'p : ∀ i j, ((T' * W1') i j).IsPoly := by
          intro i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          exact isPoly_add (isPoly_mul (hT'poly i 0) (hW1'p 0 j))
            (isPoly_mul (hT'poly i 1) (hW1'p 1 j))
        refine ⟨W1 * T, T' * W1', g, hWp, hW'p, ?_, ?_, ?_, ?_⟩
        · calc (W1 * T) * (T' * W1') = W1 * (T * T') * W1' := by simp only [Matrix.mul_assoc]
            _ = W1 * W1' := by rw [hTT', Matrix.mul_one]
            _ = 1 := hW1W1'
        · calc (T' * W1') * (W1 * T) = T' * (W1' * W1) * T := by simp only [Matrix.mul_assoc]
            _ = T' * 1 * T := by rw [hW1'W1]
            _ = T' * T := by rw [Matrix.mul_one]
            _ = 1 := hT'T
        · have e00 : (W1 * T) 0 0 = W1 0 1 := by
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            simp [T]
          have e01 : (W1 * T) 0 1 = W1 0 0 - W1 0 1 * q := by
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            simp [T, sub_eq_add_neg]
          change (W1 * T) 0 0 * a + (W1 * T) 0 1 * b = g
          rw [e00, e01, ← hrow0, hr_eq]
          noncomm_ring
        · have e10 : (W1 * T) 1 0 = W1 1 1 := by
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            simp [T]
          have e11 : (W1 * T) 1 1 = W1 1 0 - W1 1 1 * q := by
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            simp [T, sub_eq_add_neg]
          change (W1 * T) 1 0 * a + (W1 * T) 1 1 * b = 0
          rw [e10, e11, ← hrow1, hr_eq]
          noncomm_ring

/-- A finite sum of polynomial skew series is polynomial. -/
theorem isPoly_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SkewSeries C p)
    (h : ∀ i ∈ s, (f i).IsPoly) : (∑ i ∈ s, f i).IsPoly := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isPoly_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A product of polynomial matrices is polynomial. -/
theorem isPoly_matrix_mul {a b c : ℕ} {M : Matrix (Fin a) (Fin b) (SkewSeries C p)}
    {N : Matrix (Fin b) (Fin c) (SkewSeries C p)}
    (hM : ∀ i j, (M i j).IsPoly) (hN : ∀ i j, (N i j).IsPoly) :
    ∀ i j, ((M * N) i j).IsPoly := by
  intro i j
  rw [Matrix.mul_apply]
  exact isPoly_finset_sum Finset.univ _ (fun k _ => isPoly_mul (hM i k) (hN k j))

/-- The matrix acting as `W` on rows and columns `0` and `i`, and as the identity elsewhere. -/
def twoBlock {m : ℕ} [NeZero m] (i : Fin m) (W : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) :
    Matrix (Fin m) (Fin m) (SkewSeries C p) :=
  Matrix.of fun k l =>
    if k = 0 then
      if l = 0 then W 0 0 else if l = i then W 0 1 else 0
    else if k = i then
      if l = 0 then W 1 0 else if l = i then W 1 1 else 0
    else if l = k then 1 else 0

/-- The two-block matrix is polynomial if `W` is. -/
theorem twoBlock_isPoly {m : ℕ} [NeZero m] (i : Fin m) {W : Matrix (Fin 2) (Fin 2) (SkewSeries C p)}
    (hW : ∀ a b, (W a b).IsPoly) : ∀ k l, (twoBlock i W k l).IsPoly := by
  intro k l
  simp only [twoBlock, Matrix.of_apply]
  split_ifs <;>
    simp_all [isPoly_zero, isPoly_one, hW 0 0, hW 0 1, hW 1 0, hW 1 1]

/-- Row `0` of `twoBlock i W * N`. -/
theorem twoBlock_mul_apply_zero {m d : ℕ} [NeZero m] (i : Fin m) (hi : i ≠ 0)
    (W : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) (N : Matrix (Fin m) (Fin d) (SkewSeries C p))
    (j : Fin d) :
    (twoBlock i W * N) 0 j = W 0 0 * N 0 j + W 0 1 * N i j := by
  rw [Matrix.mul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
  have hfirst : twoBlock i W 0 0 * N 0 j = W 0 0 * N 0 j := by simp [twoBlock]
  have hrest : (∑ l ∈ Finset.univ.erase (0 : Fin m), twoBlock i W 0 l * N l j) =
      W 0 1 * N i j := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
    · simp [twoBlock, hi]
    · intro l hl hli
      have hl0 : l ≠ 0 := Finset.ne_of_mem_erase hl
      have hzero : twoBlock i W 0 l = 0 := by simp [twoBlock, hl0, hli]
      rw [hzero, zero_mul]
  rw [hfirst, hrest]

/-- Row `i` of `twoBlock i W * N`. -/
theorem twoBlock_mul_apply_i {m d : ℕ} [NeZero m] (i : Fin m) (hi : i ≠ 0)
    (W : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) (N : Matrix (Fin m) (Fin d) (SkewSeries C p))
    (j : Fin d) :
    (twoBlock i W * N) i j = W 1 0 * N 0 j + W 1 1 * N i j := by
  rw [Matrix.mul_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))]
  have hfirst : twoBlock i W i 0 * N 0 j = W 1 0 * N 0 j := by simp [twoBlock, hi]
  have hrest : (∑ l ∈ Finset.univ.erase (0 : Fin m), twoBlock i W i l * N l j) =
      W 1 1 * N i j := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
    · simp [twoBlock, hi]
    · intro l hl hli
      have hl0 : l ≠ 0 := Finset.ne_of_mem_erase hl
      have hzero : twoBlock i W i l = 0 := by simp [twoBlock, hi, hl0, hli]
      rw [hzero, zero_mul]
  rw [hfirst, hrest]

/-- Other rows of `twoBlock i W * N` are unchanged. -/
theorem twoBlock_mul_apply_of_ne {m d : ℕ} [NeZero m] (i : Fin m) (hi : i ≠ 0)
    (W : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) (N : Matrix (Fin m) (Fin d) (SkewSeries C p))
    {k : Fin m} (hk0 : k ≠ 0) (hki : k ≠ i) (j : Fin d) :
    (twoBlock i W * N) k j = N k j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp [twoBlock, hk0, hki]
  · intro l _ hlk
    have hzero : twoBlock i W k l = 0 := by simp [twoBlock, hk0, hki, hlk]
    rw [hzero, zero_mul]

/-- `twoBlock` is multiplicative. -/
theorem twoBlock_mul_same {m : ℕ} [NeZero m] (i : Fin m) (hi : i ≠ 0)
    (W W' : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) :
    twoBlock i W * twoBlock i W' = twoBlock i (W * W') := by
  ext k l
  by_cases hk0 : k = 0
  · rw [hk0]
    rw [twoBlock_mul_apply_zero i hi W (twoBlock i W') l]
    by_cases hl0 : l = 0
    · rw [hl0]
      simp [twoBlock, hi, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hli : l = i
      · rw [hli]
        simp [twoBlock, hi, Matrix.mul_apply, Fin.sum_univ_two]
      · have h1 : twoBlock i W' 0 l = 0 := by simp [twoBlock, hl0, hli]
        have h2 : twoBlock i W' i l = 0 := by simp [twoBlock, hi, hl0, hli]
        rw [h1, h2, mul_zero, mul_zero, add_zero]
        simp [twoBlock, hl0, hli]
  · by_cases hki : k = i
    · rw [hki]
      rw [twoBlock_mul_apply_i i hi W (twoBlock i W') l]
      by_cases hl0 : l = 0
      · rw [hl0]
        simp [twoBlock, hi, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hli : l = i
        · rw [hli]
          simp [twoBlock, hi, Matrix.mul_apply, Fin.sum_univ_two]
        · have h1 : twoBlock i W' 0 l = 0 := by simp [twoBlock, hl0, hli]
          have h2 : twoBlock i W' i l = 0 := by simp [twoBlock, hi, hl0, hli]
          rw [h1, h2, mul_zero, mul_zero, add_zero]
          simp [twoBlock, hi, hl0, hli]
    · rw [twoBlock_mul_apply_of_ne i hi W (twoBlock i W') hk0 hki l]
      simp [twoBlock, hk0, hki]

/-- `twoBlock` of the identity is the identity. -/
theorem twoBlock_one {m : ℕ} [NeZero m] (i : Fin m) (hi : i ≠ 0) :
    twoBlock i (1 : Matrix (Fin 2) (Fin 2) (SkewSeries C p)) = 1 := by
  ext k l
  by_cases hk0 : k = 0
  · rw [hk0]
    by_cases hl0 : l = 0
    · rw [hl0]
      simp [twoBlock]
    · by_cases hli : l = i
      · rw [hli]
        simp [twoBlock, hi, Ne.symm hi, Matrix.one_apply, eq_comm]
      · simp [twoBlock, hl0, hli, Matrix.one_apply, Ne.symm hl0]
  · by_cases hki : k = i
    · rw [hki]
      by_cases hl0 : l = 0
      · rw [hl0]
        simp [twoBlock, hi, Ne.symm hi, Matrix.one_apply, eq_comm]
      · by_cases hli : l = i
        · rw [hli]
          simp [twoBlock, hi, Ne.symm hi, Matrix.one_apply, eq_comm]
        · simp [twoBlock, hi, Ne.symm hi, hl0, hli, Ne.symm hli, Matrix.one_apply, eq_comm]
    · simp [twoBlock, hk0, Ne.symm hk0, hki, Ne.symm hki, Matrix.one_apply, eq_comm]

/-- **E9d-b2. Clearing a column.** For a polynomial matrix there is a unimodular polynomial `U`
with `(U B) i 0 = 0` for `i ≠ 0` (E9d-b1 on pairs `(0, i)`, embedded as block matrices). -/
theorem exists_clear_column {e n : ℕ} (B : Matrix (Fin (e + 1)) (Fin (n + 1)) (SkewSeries C p))
    (hB : ∀ k m, (B k m).IsPoly) :
    ∃ U U' : Matrix (Fin (e + 1)) (Fin (e + 1)) (SkewSeries C p),
      (∀ i j, (U i j).IsPoly) ∧ (∀ i j, (U' i j).IsPoly) ∧ U * U' = 1 ∧ U' * U = 1 ∧
      ∀ i : Fin (e + 1), i ≠ 0 → (U * B) i 0 = 0 := by
  classical
  have hpolyOne : ∀ k l, ((1 : Matrix (Fin (e + 1)) (Fin (e + 1)) (SkewSeries C p)) k l).IsPoly := by
    intro k l
    rw [Matrix.one_apply]
    split_ifs
    · exact isPoly_one
    · exact isPoly_zero
  have hclear : ∀ S : Finset (Fin (e + 1)), (0 : Fin (e + 1)) ∉ S →
      ∃ U U' : Matrix (Fin (e + 1)) (Fin (e + 1)) (SkewSeries C p),
        (∀ i j, (U i j).IsPoly) ∧ (∀ i j, (U' i j).IsPoly) ∧ U * U' = 1 ∧ U' * U = 1 ∧
        ∀ i ∈ S, (U * B) i 0 = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨1, 1, hpolyOne, hpolyOne, by simp, by simp, ?_⟩
        intro i hi
        simp at hi
    | insert i S hni ih =>
        intro h0not
        have h0S : (0 : Fin (e + 1)) ∉ S := fun h => h0not (Finset.mem_insert_of_mem h)
        have hi0 : i ≠ 0 := fun h => h0not (h ▸ Finset.mem_insert_self i S)
        obtain ⟨U, U', hUp, hU'p, hUU', hU'U, hclearS⟩ := ih h0S
        let N : Matrix (Fin (e + 1)) (Fin (n + 1)) (SkewSeries C p) := U * B
        have hNp : ∀ k m, (N k m).IsPoly :=
          isPoly_matrix_mul hUp hB
        obtain ⟨W, W', g, hWp, hW'p, hWW', hW'W, hrow0, hrow1⟩ :=
          exists_two_row_euclid (N 0 0) (N i 0) (hNp 0 0) (hNp i 0)
        let M : Matrix (Fin (e + 1)) (Fin (e + 1)) (SkewSeries C p) := twoBlock i W
        let M' : Matrix (Fin (e + 1)) (Fin (e + 1)) (SkewSeries C p) := twoBlock i W'
        have hMp : ∀ k l, (M k l).IsPoly := twoBlock_isPoly i hWp
        have hM'p : ∀ k l, (M' k l).IsPoly := twoBlock_isPoly i hW'p
        have hMM' : M * M' = 1 := by
          have h : M * M' = twoBlock i (W * W') := twoBlock_mul_same i hi0 W W'
          rw [h, hWW', twoBlock_one i hi0]
        have hM'M : M' * M = 1 := by
          have h : M' * M = twoBlock i (W' * W) := twoBlock_mul_same i hi0 W' W
          rw [h, hW'W, twoBlock_one i hi0]
        refine ⟨M * U, U' * M', isPoly_matrix_mul hMp hUp, isPoly_matrix_mul hU'p hM'p, ?_, ?_, ?_⟩
        · calc (M * U) * (U' * M') = M * (U * U') * M' := by simp only [Matrix.mul_assoc]
            _ = M * M' := by rw [hUU', Matrix.mul_one]
            _ = 1 := hMM'
        · calc (U' * M') * (M * U) = U' * (M' * M) * U := by simp only [Matrix.mul_assoc]
            _ = U' * U := by rw [hM'M, Matrix.mul_one]
            _ = 1 := hU'U
        · intro k hk
          have hMN : (M * U) * B = M * N := by
            simp only [N, Matrix.mul_assoc]
          rw [hMN]
          rcases Finset.mem_insert.mp hk with hki | hkS
          · rw [hki, twoBlock_mul_apply_i i hi0 W N 0]
            exact hrow1
          · have hk0 : k ≠ 0 := fun h => h0S (h ▸ hkS)
            have hki : k ≠ i := fun h => hni (h ▸ hkS)
            rw [twoBlock_mul_apply_of_ne i hi0 W N hk0 hki 0]
            exact hclearS k hkS
  have hfinal := hclear (Finset.univ.erase (0 : Fin (e + 1))) (by simp)
  obtain ⟨U, U', hUp, hU'p, hUU', hU'U, hclearU⟩ := hfinal
  refine ⟨U, U', hUp, hU'p, hUU', hU'U, fun i hi => ?_⟩
  exact hclearU i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

/-- Helper: `ι : C⟦τ⟧ → C((τ))` is injective. -/
theorem iota_injective_core : Function.Injective (ι : SkewSeries C p → SkewLaurent C p) :=
  OreLocalization.numeratorHom_inj fun x hx =>
    (mem_nonZeroDivisorsLeft_iff _).mpr fun y hy =>
      (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hx)

/-- **E9d-b3. Rows with distinct pivots are independent over `D`.** If row `0` has a nonzero
entry in column `0`, all other rows vanish in column `0`, and the other rows (restricted to the
other columns) are `D`-independent, then all rows are `D`-independent. -/
theorem linearIndependent_cons_pivot {e n : ℕ}
    (B : Matrix (Fin (e + 1)) (Fin (n + 1)) (SkewSeries C p)) (h0 : B 0 0 ≠ 0)
    (hcol : ∀ i : Fin (e + 1), i ≠ 0 → B i 0 = 0)
    (hrest : LinearIndependent (SkewLaurent C p)
      (fun i : Fin e => fun m : Fin n => ι (B i.succ m.succ))) :
    LinearIndependent (SkewLaurent C p) (fun i : Fin (e + 1) => fun m => ι (B i m)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hrest ⊢
  intro g hg
  have hg0 : g 0 = 0 := by
    have hval : g 0 * ι (B 0 0) = 0 := by
      have h := congrFun hg 0
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
      have hsingle : (∑ x : Fin (e + 1), g x * ι (B x 0)) = g 0 * ι (B 0 0) :=
        Finset.sum_eq_single_of_mem (0 : Fin (e + 1)) (Finset.mem_univ 0)
          (fun i _ hi0 => by
            have hBi : B i 0 = 0 := hcol i hi0
            rw [hBi, map_zero, mul_zero])
      rwa [hsingle] at h
    have hι : ι (B 0 0) ≠ 0 := by
      intro h
      exact h0 (iota_injective_core (by simpa using h))
    exact (mul_eq_zero.mp hval).resolve_right hι
  have hsum : (∑ j : Fin e, g j.succ •
      (fun m : Fin n => ι (B j.succ m.succ))) = 0 := by
    funext m
    have h := congrFun hg m.succ
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
    rw [Fin.sum_univ_succ] at h
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    simpa [hg0] using h
  have hrest_g : ∀ j : Fin e, g j.succ = 0 := hrest _ hsum
  intro i
  refine Fin.cases hg0 (fun j => hrest_g j) i

/-- The matrix acting as `V` on indices `1..m` and as the identity on index `0`. -/
def blockDiagOne {m : ℕ} (V : Matrix (Fin m) (Fin m) (SkewSeries C p)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (SkewSeries C p) :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => V i' j') j) i

/-- `blockDiagOne` preserves polynomial entries. -/
theorem blockDiagOne_isPoly {m : ℕ} {V : Matrix (Fin m) (Fin m) (SkewSeries C p)}
    (hV : ∀ i j, (V i j).IsPoly) : ∀ i j, (blockDiagOne V i j).IsPoly := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simpa [blockDiagOne] using isPoly_one
    · simpa [blockDiagOne] using isPoly_zero
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simpa [blockDiagOne] using isPoly_zero
    · simpa [blockDiagOne] using hV i' j'

/-- Row `0` of `blockDiagOne V * N` is unchanged. -/
theorem blockDiagOne_mul_apply_zero {m d : ℕ} (V : Matrix (Fin m) (Fin m) (SkewSeries C p))
    (N : Matrix (Fin (m + 1)) (Fin d) (SkewSeries C p)) (j : Fin d) :
    (blockDiagOne V * N) 0 j = N 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockDiagOne]

/-- Lower rows of `blockDiagOne V * N` are `V` times the lower rows of `N`. -/
theorem blockDiagOne_mul_apply_succ {m d : ℕ} (V : Matrix (Fin m) (Fin m) (SkewSeries C p))
    (N : Matrix (Fin (m + 1)) (Fin d) (SkewSeries C p)) (i : Fin m) (j : Fin d) :
    (blockDiagOne V * N) i.succ j = (V * N.submatrix Fin.succ id) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [blockDiagOne, Matrix.mul_apply]

/-- `blockDiagOne` is multiplicative. -/
theorem blockDiagOne_mul_same {m : ℕ} (V V' : Matrix (Fin m) (Fin m) (SkewSeries C p)) :
    blockDiagOne V * blockDiagOne V' = blockDiagOne (V * V') := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [blockDiagOne_mul_apply_zero]
    refine Fin.cases ?_ (fun j' => ?_) j <;> simp [blockDiagOne]
  · rw [blockDiagOne_mul_apply_succ]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blockDiagOne, Matrix.mul_apply]
    · simp [blockDiagOne, Matrix.mul_apply, Matrix.submatrix_apply]

/-- `blockDiagOne` of the identity is the identity. -/
theorem blockDiagOne_one {m : ℕ} :
    blockDiagOne (1 : Matrix (Fin m) (Fin m) (SkewSeries C p)) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blockDiagOne, Matrix.one_apply]
    · simp [blockDiagOne, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [blockDiagOne, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero i')]
    · simp [blockDiagOne, Matrix.one_apply]

/-- The canonical equivalence between `Fin k` and the subtype `{i : Fin e // i.val < k}`. -/
def finSubtypeEquiv {e k : ℕ} (h : k ≤ e) : Fin k ≃ {i : Fin e // i.val < k} where
  toFun i := ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, i.isLt⟩
  invFun x := ⟨x.1.val, x.2⟩
  left_inv i := by ext; rfl
  right_inv x := by ext; rfl

/-- **E9d-b. Left Hermite form over `C[τ]`.** Unimodular polynomial row operations bring a
polynomial matrix to echelon form: rows `≥ r` vanish, rows `< r` have distinct pivot columns and
are independent over `D`. Induction on columns with repeated E9d-a (Euclid on a column).
*asm*: induction on `n`; E9d-b2 on column `0` (if it is zero, drop it); recurse on the lower-right
block; E9d-b3 for independence; block matrices for `U`. -/
theorem exists_left_hermite {e n : ℕ} (B : Matrix (Fin e) (Fin n) (SkewSeries C p))
    (hB : ∀ k m, (B k m).IsPoly) :
    ∃ (U U' : Matrix (Fin e) (Fin e) (SkewSeries C p)) (r : ℕ),
      (∀ i j, (U i j).IsPoly) ∧ (∀ i j, (U' i j).IsPoly) ∧ U * U' = 1 ∧ U' * U = 1 ∧
      (∀ i : Fin e, r ≤ i.val → ∀ m, (U * B) i m = 0) ∧
      LinearIndependent (SkewLaurent C p)
        (fun i : {i : Fin e // i.val < r} => fun m => ι ((U * B) i m)) := by
  classical
  suffices H : ∀ n (e : ℕ) (B : Matrix (Fin e) (Fin n) (SkewSeries C p)),
      (∀ k m, (B k m).IsPoly) →
      ∃ (U U' : Matrix (Fin e) (Fin e) (SkewSeries C p)) (r : ℕ),
        (∀ i j, (U i j).IsPoly) ∧ (∀ i j, (U' i j).IsPoly) ∧ U * U' = 1 ∧ U' * U = 1 ∧
        r ≤ e ∧
        (∀ i : Fin e, r ≤ i.val → ∀ m, (U * B) i m = 0) ∧
        LinearIndependent (SkewLaurent C p)
          (fun i : {i : Fin e // i.val < r} => fun m => ι ((U * B) i m)) by
    obtain ⟨U, U', r, hUp, hU'p, hUU', hU'U, _, hvan, hli⟩ := H n e B hB
    exact ⟨U, U', r, hUp, hU'p, hUU', hU'U, hvan, hli⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e B hB
    cases e with
    | zero =>
        have hpolyOne : ∀ k l, ((1 : Matrix (Fin 0) (Fin 0) (SkewSeries C p)) k l).IsPoly := by
          intro k l
          exact Fin.elim0 k
        refine ⟨1, 1, 0, hpolyOne, hpolyOne, by simp, by simp, le_refl 0, ?_, ?_⟩
        · intro i _ m
          exact Fin.elim0 i
        · rw [Fintype.linearIndependent_iff]
          intro g _ i
          exact Fin.elim0 i.1
    | succ e' =>
        cases n with
        | zero =>
            have hpolyOne : ∀ k l,
                ((1 : Matrix (Fin (e' + 1)) (Fin (e' + 1)) (SkewSeries C p)) k l).IsPoly := by
              intro k l
              rw [Matrix.one_apply]
              split_ifs
              · exact isPoly_one
              · exact isPoly_zero
            refine ⟨1, 1, 0, hpolyOne, hpolyOne, by simp, by simp, by omega, ?_, ?_⟩
            · intro i _ m
              exact Fin.elim0 m
            · rw [Fintype.linearIndependent_iff]
              intro g _ i
              exact absurd i.2 (Nat.not_lt_zero _)
        | succ n' =>
            obtain ⟨U0, U0', hU0p, hU0'p, hU0U0', hU0'U0, hclear⟩ := exists_clear_column B hB
            let B1 : Matrix (Fin (e' + 1)) (Fin (n' + 1)) (SkewSeries C p) := U0 * B
            have hB1p : ∀ i j, (B1 i j).IsPoly := isPoly_matrix_mul hU0p hB
            have hB1col : ∀ i : Fin (e' + 1), i ≠ 0 → B1 i 0 = 0 := hclear
            by_cases h00 : B1 0 0 = 0
            · let L : Matrix (Fin (e' + 1)) (Fin n') (SkewSeries C p) :=
                B1.submatrix id Fin.succ
              have hLp : ∀ k m, (L k m).IsPoly := fun k m => by
                simpa [L] using hB1p k m.succ
              obtain ⟨V, V', r, hVp, hV'p, hVV', hV'V, hrle, hvanish, hrest⟩ :=
                ih n' (Nat.lt_succ_self n') (e' + 1) L hLp
              let U : Matrix (Fin (e' + 1)) (Fin (e' + 1)) (SkewSeries C p) := V * U0
              let U' : Matrix (Fin (e' + 1)) (Fin (e' + 1)) (SkewSeries C p) := U0' * V'
              have hUp : ∀ i j, (U i j).IsPoly := isPoly_matrix_mul hVp hU0p
              have hU'p : ∀ i j, (U' i j).IsPoly := isPoly_matrix_mul hU0'p hV'p
              have hUU' : U * U' = 1 := by
                calc (V * U0) * (U0' * V') = V * (U0 * U0') * V' := by
                      simp only [Matrix.mul_assoc]
                  _ = V * V' := by rw [hU0U0', Matrix.mul_one]
                  _ = 1 := hVV'
              have hU'U : U' * U = 1 := by
                calc (U0' * V') * (V * U0) = U0' * (V' * V) * U0 := by
                      simp only [Matrix.mul_assoc]
                  _ = U0' * U0 := by rw [hV'V, Matrix.mul_one]
                  _ = 1 := hU0'U0
              have hUB : U * B = V * B1 := by
                simp only [U, B1, Matrix.mul_assoc]
              have hcol0all : ∀ k, B1 k 0 = 0 := by
                intro k
                by_cases hk : k = 0
                · rw [hk]; exact h00
                · exact hB1col k hk
              have hVL : ∀ (i : Fin (e' + 1)) (m : Fin n'),
                  (V * B1) i m.succ = (V * L) i m := by
                intro i m
                simp [L, Matrix.mul_apply, Matrix.submatrix_apply]
              refine ⟨U, U', r, hUp, hU'p, hUU', hU'U, by omega, ?_, ?_⟩
              · intro i hi m
                rw [hUB]
                refine Fin.cases ?_ (fun j => ?_) m
                · rw [Matrix.mul_apply]
                  refine Finset.sum_eq_zero fun k _ => ?_
                  rw [hcol0all k, mul_zero]
                · rw [hVL i j]
                  exact hvanish i hi j
              · rw [Fintype.linearIndependent_iff] at hrest
                rw [hUB, Fintype.linearIndependent_iff]
                intro g hg i0
                have hgL : (∑ i : {i : Fin (e' + 1) // i.val < r},
                    g i • (fun j : Fin n' => ι ((V * L) i j))) = 0 := by
                  funext m
                  have h := congrFun hg m.succ
                  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
                  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
                  have hsumEq : (∑ i : {i : Fin (e' + 1) // i.val < r},
                      g i * ι ((V * L) i m)) =
                      ∑ i : {i : Fin (e' + 1) // i.val < r},
                        g i * ι ((V * B1) i m.succ) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [hVL i m]
                  rw [hsumEq]
                  exact h
                exact hrest g hgL i0
            · let L : Matrix (Fin e') (Fin n') (SkewSeries C p) :=
                B1.submatrix Fin.succ Fin.succ
              have hLp : ∀ k m, (L k m).IsPoly := fun k m => by
                simpa [L] using hB1p k.succ m.succ
              obtain ⟨V, V', r, hVp, hV'p, hVV', hV'V, hrle, hvanish, hrest⟩ :=
                ih n' (Nat.lt_succ_self n') e' L hLp
              let Wm : Matrix (Fin (e' + 1)) (Fin (e' + 1)) (SkewSeries C p) := blockDiagOne V
              let Wm' : Matrix (Fin (e' + 1)) (Fin (e' + 1)) (SkewSeries C p) := blockDiagOne V'
              have hWp : ∀ i j, (Wm i j).IsPoly := blockDiagOne_isPoly hVp
              have hW'p : ∀ i j, (Wm' i j).IsPoly := blockDiagOne_isPoly hV'p
              have hWW' : Wm * Wm' = 1 := by
                have h := blockDiagOne_mul_same V V'
                rw [h, hVV', blockDiagOne_one]
              have hW'W : Wm' * Wm = 1 := by
                have h := blockDiagOne_mul_same V' V
                rw [h, hV'V, blockDiagOne_one]
              let U : Matrix (Fin (e' + 1)) (Fin (e' + 1)) (SkewSeries C p) := Wm * U0
              let U' : Matrix (Fin (e' + 1)) (Fin (e' + 1)) (SkewSeries C p) := U0' * Wm'
              have hUp : ∀ i j, (U i j).IsPoly := isPoly_matrix_mul hWp hU0p
              have hU'p : ∀ i j, (U' i j).IsPoly := isPoly_matrix_mul hU0'p hW'p
              have hUU' : U * U' = 1 := by
                calc (Wm * U0) * (U0' * Wm') = Wm * (U0 * U0') * Wm' := by
                      simp only [Matrix.mul_assoc]
                  _ = Wm * Wm' := by rw [hU0U0', Matrix.mul_one]
                  _ = 1 := hWW'
              have hU'U : U' * U = 1 := by
                calc (U0' * Wm') * (Wm * U0) = U0' * (Wm' * Wm) * U0 := by
                      simp only [Matrix.mul_assoc]
                  _ = U0' * U0 := by rw [hW'W, Matrix.mul_one]
                  _ = 1 := hU0'U0
              have hUB : U * B = Wm * B1 := by
                simp only [U, B1, Matrix.mul_assoc]
              have hNcol : ∀ i : Fin (e' + 1), i ≠ 0 → (Wm * B1) i 0 = 0 := by
                intro i
                refine Fin.cases ?_ (fun k => ?_) i
                · intro hi
                  exact absurd rfl hi
                · intro _
                  rw [blockDiagOne_mul_apply_succ]
                  rw [Matrix.mul_apply]
                  refine Finset.sum_eq_zero fun k' _ => ?_
                  have hzero : B1.submatrix Fin.succ id k' 0 = 0 := by
                    change B1 k'.succ 0 = 0
                    exact hB1col k'.succ (Fin.succ_ne_zero k')
                  rw [hzero, mul_zero]
              have hNsucc : ∀ (i : Fin e') (m : Fin n'),
                  (Wm * B1) i.succ m.succ = (V * L) i m := by
                intro i m
                rw [blockDiagOne_mul_apply_succ]
                simp [L, Matrix.mul_apply, Matrix.submatrix_apply]
              let rowMap : Fin (r + 1) → Fin (e' + 1) :=
                fun i => ⟨i.val, by have := i.isLt; omega⟩
              let Bs : Matrix (Fin (r + 1)) (Fin (n' + 1)) (SkewSeries C p) :=
                Matrix.of fun i m => (Wm * B1) (rowMap i) m
              have hrow0Map : rowMap 0 = 0 := by ext; simp [rowMap]
              have hB0 : Bs 0 0 ≠ 0 := by
                have hBs0 : Bs 0 0 = (Wm * B1) 0 0 := by simp [Bs, hrow0Map]
                rw [hBs0, blockDiagOne_mul_apply_zero]
                exact h00
              have hcolS : ∀ i : Fin (r + 1), i ≠ 0 → Bs i 0 = 0 := by
                intro i hi
                have hrowne : rowMap i ≠ 0 := by
                  intro h
                  have hval : i.val = 0 := by
                    simpa [rowMap] using congrArg Fin.val h
                  exact hi (Fin.ext hval)
                have h := hNcol (rowMap i) hrowne
                simpa [Bs] using h
              let eqv : Fin r ≃ {i : Fin e' // i.val < r} := finSubtypeEquiv hrle
              have hrestFin : LinearIndependent (SkewLaurent C p)
                  (fun i : Fin r => fun m : Fin n' => ι ((V * L) (eqv i).1 m)) :=
                hrest.comp eqv eqv.injective
              have hrowMapSucc : ∀ i : Fin r,
                  rowMap i.succ = (eqv i).1.succ := by
                intro i
                ext
                simp [rowMap, eqv, finSubtypeEquiv, Fin.succ]
              have hrestS : LinearIndependent (SkewLaurent C p)
                  (fun i : Fin r => fun m : Fin n' => ι (Bs i.succ m.succ)) := by
                have hfam : (fun i : Fin r => fun m : Fin n' => ι (Bs i.succ m.succ)) =
                    (fun i : Fin r => fun m : Fin n' => ι ((V * L) (eqv i).1 m)) := by
                  funext i m
                  have hBsEq : Bs i.succ m.succ = (V * L) (eqv i).1 m := by
                    simp only [Bs, Matrix.of_apply, hrowMapSucc i]
                    exact hNsucc (eqv i).1 m
                  rw [hBsEq]
                rw [hfam]
                exact hrestFin
              have hFinLI : LinearIndependent (SkewLaurent C p)
                  (fun i : Fin (r + 1) => fun m : Fin (n' + 1) => ι (Bs i m)) :=
                linearIndependent_cons_pivot Bs hB0 hcolS hrestS
              have hSubLI : LinearIndependent (SkewLaurent C p)
                  (fun i : {i : Fin (e' + 1) // i.val < r + 1} =>
                    fun m : Fin (n' + 1) => ι ((Wm * B1) i.1 m)) := by
                let eq2 : Fin (r + 1) ≃ {i : Fin (e' + 1) // i.val < r + 1} :=
                  finSubtypeEquiv (Nat.succ_le_succ hrle)
                have hcomp := hFinLI.comp eq2.symm eq2.symm.injective
                have hfam : (fun x : {i : Fin (e' + 1) // i.val < r + 1} =>
                    fun m : Fin (n' + 1) => ι (Bs (eq2.symm x) m)) =
                    (fun x : {i : Fin (e' + 1) // i.val < r + 1} =>
                    fun m : Fin (n' + 1) => ι ((Wm * B1) x.1 m)) := by
                  funext x m
                  have he : eq2 (eq2.symm x) = x := eq2.apply_symm_apply x
                  have hval : (eq2.symm x).val = x.1.val := by
                    have := congrArg (fun z : {i : Fin (e' + 1) // i.val < r + 1} => z.1.val) he
                    simpa [eq2, finSubtypeEquiv] using this
                  have hrowEq : rowMap (eq2.symm x) = x.1 := Fin.ext (by simpa [rowMap] using hval)
                  have hBsEq : Bs (eq2.symm x) m = (Wm * B1) x.1 m := by
                    simp only [Bs, Matrix.of_apply, hrowEq]
                  rw [hBsEq]
                rw [← hfam]
                exact hcomp
              refine ⟨U, U', r + 1, hUp, hU'p, hUU', hU'U, Nat.succ_le_succ hrle, ?_, ?_⟩
              · intro i hi m
                rw [hUB]
                revert hi
                refine Fin.cases ?_ (fun k => ?_) i
                · intro hi
                  exfalso
                  simp at hi
                · intro hi
                  refine Fin.cases ?_ (fun j => ?_) m
                  · exact hNcol k.succ (Fin.succ_ne_zero k)
                  · rw [hNsucc k j]
                    have hk : r ≤ k.val := by
                      simp only [Fin.val_succ] at hi
                      omega
                    exact hvanish k hk j
              · rw [hUB]
                exact hSubLI

/-- **E9d. Polynomial left kernels.** For a polynomial matrix `B`, the left kernel over
`D = C((τ))` is spanned by polynomial vectors (left kernel over the Ore fraction field of
`C[τ]`, clear denominators; rank does not change from that field to `D`). *asm* (preferred
route): E9d-b; `X` = rows `≥ r` of `U`; if `Y B = 0` then `(Y U')(U B) = 0`, so `(Y U')ᵢ = 0` for
`i < r` by independence, and `Y = Σ_{i≥r} (Y U')ᵢ Uᵢ`. -/
theorem exists_poly_left_kernel [IsAlgClosed C] {e n : ℕ}
    (B : Matrix (Fin e) (Fin n) (SkewSeries C p)) (hB : ∀ k m, (B k m).IsPoly) :
    ∃ (e' : ℕ) (X : Fin e' → Fin e → SkewSeries C p), (∀ j k, (X j k).IsPoly) ∧
      (∀ j m, ∑ k, X j k * B k m = 0) ∧
      ∀ Y : Fin e → SkewSeries C p, (∀ m, ∑ k, Y k * B k m = 0) →
        (fun k => ι (Y k)) ∈ Submodule.span (SkewLaurent C p) (Set.range fun j k => ι (X j k)) := by
  classical
  obtain ⟨U, U', r, hUpoly, hU'poly, hUU', hU'U, hzero, hindep⟩ :=
    exists_left_hermite (C := C) (p := p) B hB
  let X : Fin e → Fin e → SkewSeries C p :=
    fun j k => if r ≤ j.val then U j k else 0
  refine ⟨e, X, ?_, ?_, ?_⟩
  · intro j k
    by_cases hj : r ≤ j.val
    · simp only [X, if_pos hj]; exact hUpoly j k
    · simp only [X, if_neg hj]; exact ⟨0, fun n _ => rfl⟩
  · intro j m
    by_cases hj : r ≤ j.val
    · have hrow : ∀ k, X j k = U j k := fun k => by simp [X, hj]
      simp_rw [hrow]
      simpa [Matrix.mul_apply] using hzero j hj m
    · have hrow : ∀ k, X j k = 0 := fun k => by simp [X, hj]
      simp [hrow]
  · intro Y hYB
    let Z : Fin e → SkewSeries C p := fun i => ∑ k : Fin e, Y k * U' k i
    have hUB : U' * (U * B) = B := by
      rw [← Matrix.mul_assoc, hU'U, Matrix.one_mul]
    have hsumB : ∀ m, ∑ i : Fin e, Z i * (U * B) i m = 0 := by
      intro m
      calc ∑ i : Fin e, Z i * (U * B) i m
          = ∑ i : Fin e, ∑ k : Fin e, Y k * (U' k i * (U * B) i m) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Z]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc]
        _ = ∑ k : Fin e, Y k * ∑ i : Fin e, U' k i * (U * B) i m := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ k : Fin e, Y k * (B k m) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              have := congrFun (congrFun hUB k) m
              rwa [Matrix.mul_apply] at this
        _ = 0 := hYB m
    have hZ0 : ∀ i : {i : Fin e // i.val < r}, Z i.1 = 0 := by
      intro i0
      have hsub : ∀ m, ∑ i : {i : Fin e // i.val < r},
          Z i.1 * (U * B) i.1 m = 0 := by
        intro m
        have htotal : ∑ i : Fin e, Z i * (U * B) i m = 0 := hsumB m
        have hfilter : ∑ i ∈ Finset.univ.filter (fun i : Fin e => i.val < r),
            Z i * (U * B) i m = 0 := by
          rw [Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => ?_), htotal]
          have hnot : ¬ i.val < r := by
            by_contra hlt
            exact hi (by simp [hlt])
          rw [hzero i (by omega) m, mul_zero]
        rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin e => i.val < r))
          (fun i => by simp) (fun i => Z i * (U * B) i m)]
        exact hfilter
      have hli_sum : ∑ i : {i : Fin e // i.val < r},
          (ι (Z i.1)) • (fun m : Fin n => ι ((U * B) i.1 m)) = 0 := by
        funext m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        calc ∑ i : {i : Fin e // i.val < r}, ι (Z i.1) * ι ((U * B) i.1 m)
            = ∑ i : {i : Fin e // i.val < r}, ι (Z i.1 * (U * B) i.1 m) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [map_mul]
          _ = ι (∑ i : {i : Fin e // i.val < r}, Z i.1 * (U * B) i.1 m) := by
                rw [map_sum]
          _ = 0 := by rw [hsub m, map_zero]
      have hcoeff := (Fintype.linearIndependent_iff.mp hindep)
        (fun i : {i : Fin e // i.val < r} => ι (Z i.1)) hli_sum
      have hinj : Function.Injective (ι : SkewSeries C p → SkewLaurent C p) :=
        OreLocalization.numeratorHom_inj fun x hx =>
          (mem_nonZeroDivisorsLeft_iff _).mpr fun y hy =>
            (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hx)
      exact hinj (by rw [hcoeff i0, map_zero])
    have hYk : ∀ k, Y k = ∑ i : Fin e, Z i * U i k := by
      intro k
      symm
      calc ∑ i : Fin e, Z i * U i k
          = ∑ i : Fin e, ∑ j : Fin e, Y j * (U' j i * U i k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Z]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
        _ = ∑ j : Fin e, Y j * ∑ i : Fin e, U' j i * U i k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ j : Fin e, Y j * (U' * U) j k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.mul_apply]
        _ = ∑ j : Fin e, Y j * (1 : Matrix (Fin e) (Fin e) (SkewSeries C p)) j k := by
              rw [hU'U]
        _ = Y k := by
              simp [Matrix.one_apply]
    have hYX : ∀ k, Y k = ∑ j : Fin e, Z j * X j k := by
      intro k
      rw [hYk k]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : r ≤ j.val
      · simp [X, hj]
      · have hlt : j.val < r := by omega
        have hZ : Z j = 0 := hZ0 ⟨j, hlt⟩
        simp [X, hj, hZ]
    have hvec : (fun k => ι (Y k)) = ∑ j : Fin e, ι (Z j) • (fun k => ι (X j k)) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hYX k, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
    rw [hvec]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Helper (E9e): `evalTrunc` of the product of a polynomial `X` with a polynomial row `R` is
`Σ_{a<Mx} X_a (evalTrunc R u Nr)^{p^a}`, once the truncation level is large enough. -/
theorem evalTrunc_mul_poly {N : ℕ} (X : SkewSeries C p) (Mx : ℕ) (hX : ∀ t ≥ Mx, X.coeff t = 0)
    (R : Fin N → SkewSeries C p) (Nr : ℕ) (hR : ∀ j, ∀ t ≥ Nr, (R j).coeff t = 0) (u : Fin N → L)
    (M : ℕ) (hM : Mx + Nr ≤ M) :
    evalTrunc (fun j => X * R j) u M =
      ∑ a ∈ Finset.range Mx, algebraMap C L (X.coeff a) * (evalTrunc R u Nr) ^ (p ^ a) := by
  classical
  let F : Fin N → ℕ → ℕ → L := fun j a b =>
    algebraMap C L (X.coeff a) * (algebraMap C L ((R j).coeff b) * u j ^ (p ^ b)) ^ (p ^ a)
  have hLHS : ∀ j, ∑ t ∈ Finset.range M, algebraMap C L ((X * R j).coeff t) * u j ^ (p ^ t) =
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range (M - a), F j a b := by
    intro j
    rw [← Finset.sum_range_diag_flip M (fun a b => F j a b)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [SkewSeries.coeff_mul, map_sum, Finset.sum_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => algebraMap C L
        (X.coeff a * (R j).coeff b ^ (p ^ a)) * u j ^ (p ^ t))]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hat : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have : p ^ t = p ^ (t - a) * p ^ a := by rw [← pow_add, Nat.sub_add_cancel hat]
    simp only [F, map_mul, map_pow, mul_pow, ← pow_mul]
    rw [this]; ring
  have hRHS : ∀ j, ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range (M - a), F j a b =
      ∑ a ∈ Finset.range Mx, ∑ b ∈ Finset.range Nr, F j a b := by
    intro j
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : Mx ≤ M))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have haM : a < Mx := Finset.mem_range.mp ha
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega : Nr ≤ M - a)) ?_).symm
      intro b _ hb
      have : Nr ≤ b := by simpa using hb
      simp [F, hR j b this, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · intro a _ ha
      have : Mx ≤ a := by simpa using ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [F, hX a this]
  unfold evalTrunc
  simp only [hLHS, hRHS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfrob : ∀ (u' : Fin N → L), (∑ j, u' j) ^ (p ^ a) = ∑ j, u' j ^ (p ^ a) := by
    intro u'
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius L p a) u' Finset.univ
  have hfrob2 : ∀ (u' : ℕ → L) (s : Finset ℕ), (∑ b ∈ s, u' b) ^ (p ^ a) = ∑ b ∈ s, u' b ^ (p ^ a) := by
    intro u' s
    simpa only [iterateFrobenius_def] using map_sum (iterateFrobenius L p a) u' s
  rw [hfrob, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hfrob2, Finset.mul_sum]

/-- **E9e. Combinations of annihilating rows annihilate** (`evalTrunc` of `X·R` is the action of
`X` on the truncations of `R`, which vanish from some level on). -/
theorem polyAnnihilates_comb {e N : ℕ} (R : Fin e → Fin N → SkewSeries C p)
    (hR : ∀ k j, (R k j).IsPoly) (u : Fin N → L) (hann : ∀ k, PolyAnnihilates (R k) u)
    (X : Fin e → SkewSeries C p) (hX : ∀ k, (X k).IsPoly) :
    PolyAnnihilates (fun j => ∑ k, X k * R k j) u := by
  classical
  have hann' := fun k => hann k
  choose Nk hNk using hann'
  have hX' := fun k => hX k
  choose Mk hMk using hX'
  refine ⟨Finset.univ.sup (fun k => Mk k + Nk k), ?_, ?_⟩
  · intro j t ht
    let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
    have := map_sum cH (fun k => X k * R k j) Finset.univ
    simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this]
    refine Finset.sum_eq_zero fun k _ => ?_
    have htk : Mk k + Nk k ≤ t := le_trans (Finset.le_sup (f := fun k => Mk k + Nk k) (Finset.mem_univ k)) ht
    rw [SkewSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < Mk k
    · rw [(hNk k).1 j x.2 (by omega), zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
    · rw [hMk k x.1 (not_lt.mp h1), zero_mul]
  · -- additivity of `evalTrunc` over the sum
    have hadd : ∀ (F : Fin e → Fin N → SkewSeries C p) (M : ℕ),
        evalTrunc (fun j => ∑ k, F k j) u M = ∑ k, evalTrunc (F k) u M := by
      intro F M
      have hterm : ∀ j t, algebraMap C L ((∑ k, F k j).coeff t) * u j ^ (p ^ t) =
          ∑ k, algebraMap C L ((F k j).coeff t) * u j ^ (p ^ t) := by
        intro j t
        let cH : SkewSeries C p →+ C := ⟨⟨fun a => a.coeff t, rfl⟩, fun a b => rfl⟩
        have := map_sum cH (fun k => F k j) Finset.univ
        simp only [cH, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
        rw [this, map_sum, Finset.sum_mul]
      unfold evalTrunc
      simp only [hterm]
      calc ∑ j, ∑ t ∈ Finset.range M, ∑ k, algebraMap C L ((F k j).coeff t) * u j ^ (p ^ t)
          = ∑ j, ∑ k, ∑ t ∈ Finset.range M, algebraMap C L ((F k j).coeff t) * u j ^ (p ^ t) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ k, ∑ j, ∑ t ∈ Finset.range M, algebraMap C L ((F k j).coeff t) * u j ^ (p ^ t) :=
            Finset.sum_comm
    rw [hadd]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hle : Mk k + Nk k ≤ Finset.univ.sup (fun k => Mk k + Nk k) :=
      Finset.le_sup (f := fun k => Mk k + Nk k) (Finset.mem_univ k)
    rw [evalTrunc_mul_poly (X k) (Mk k) (hMk k) (R k) (Nk k) (hNk k).1 u _ hle, (hNk k).2]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]

/-- **L1.7. Telescoping and elimination** (second half of ms Lemma `finite`). Given roots in a
finite-dimensional space as in L1.6, `A` is a left `C((τ))`-combination of polynomial rows
annihilating `g`. Route: with a basis `w` of `V` write `z_b = d_b w`. The rows
`[a_b^{1/p^b}, d_b − τ d_{b+1}]` span a finite-dimensional space, and `Σ_b τ^b · row_b = [A, 0]`.
Eliminate the `w`-columns over `Frac C[τ]`. -/
/- **E9 assembly route** in the comment block above: E9a for every `b` (with `z₀ = 0`), a basis of
the finite-dimensional relation space of `(g, w, w^p)`, E9c, E9d for `B_k = β_k + γ_k τ`, E9e for
the rows `[α_k | B_k]` on `Fin.append g w`, and `P_j = Σ_k X_{jk} α_k`. -/
theorem finite_equations_of_roots [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (A : Fin rg → SkewSeries C p) (V : Submodule C L) (hV : FiniteDimensional C V)
    (hz : ∀ b ≥ 1, ∃ z ∈ V, evalTrunc A g b = z ^ (p ^ b)) :
    ∃ (e : ℕ) (P : Fin e → Fin rg → SkewSeries C p),
      (∀ k i, (P k i).IsPoly) ∧ (∀ k, PolyAnnihilates (P k) g) ∧
      (fun i => ι (A i)) ∈ Submodule.span (SkewLaurent C p) (Set.range fun k i => ι (P k i)) := by
  classical
  let z : ℕ → L := fun b =>
    if hb : b = 0 then 0 else Classical.choose (hz b (by omega))
  have hz0 : z 0 = 0 := by simp [z]
  have hzall : ∀ b, evalTrunc A g b = z b ^ (p ^ b) := by
    intro b
    by_cases hb : b = 0
    · subst hb
      simp [evalTrunc, z]
    · simp only [z, dif_neg hb]
      exact (Classical.choose_spec (hz b (by omega))).2
  have hzm : ∀ b, z b ∈ V := by
    intro b
    by_cases hb : b = 0
    · subst hb
      rw [hz0]
      exact V.zero_mem
    · simp only [z, dif_neg hb]
      exact (Classical.choose_spec (hz b (by omega))).1
  let n := Module.finrank C V
  let bV : Module.Basis (Fin n) C V := Module.finBasis C V
  let w : Fin n → L := fun m => (bV m : L)
  let coord : ℕ → Fin n → C := fun b m => bV.repr ⟨z b, hzm b⟩ m
  have hcoord0 : coord 0 = 0 := by
    funext m
    change (bV.repr ⟨z 0, hzm 0⟩) m = 0
    have hsub : (⟨z 0, hzm 0⟩ : V) = 0 := Subtype.ext hz0
    rw [hsub]
    simp
  have hz_sum : ∀ b, z b = ∑ m, algebraMap C L (coord b m) * w m := by
    intro b
    have h := congrArg (fun x : V => (x : L)) (bV.sum_repr ⟨z b, hzm b⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [coord, w, Algebra.smul_def]
  have hr_ex : ∀ (b : ℕ) (i : Fin rg), ∃ r : C, r ^ (p ^ b) = (A i).coeff b := fun b i =>
    IsAlgClosed.exists_pow_nat_eq ((A i).coeff b) (pow_pos (Fact.out : p.Prime).pos b)
  let r : ℕ → Fin rg → C := fun b i => Classical.choose (hr_ex b i)
  have hr : ∀ b i, r b i ^ (p ^ b) = (A i).coeff b := fun b i =>
    Classical.choose_spec (hr_ex b i)
  have hroot : ∀ b, z (b + 1) ^ p = z b + ∑ i, algebraMap C L (r b i) * g i := by
    intro b
    exact root_recursion (C := C) (L := L) (p := p) g A b (z b) (z (b + 1))
      (hzall b) (hzall (b + 1)) (r b) (hr b)
  have hzpow : ∀ b, z b ^ p = ∑ m, algebraMap C L (coord b m ^ p) * (w m ^ p) := by
    intro b
    rw [hz_sum b]
    have hfrob : ∀ (F : Fin n → L), (∑ m, F m) ^ p = ∑ m, F m ^ p := by
      intro F
      simpa only [iterateFrobenius_def, pow_one] using
        map_sum (iterateFrobenius L p 1) F Finset.univ
    rw [hfrob]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← map_pow]
  let c : ℕ → Fin n → C := fun b m => - coord b m
  have hc0 : c 0 = 0 := by
    funext m
    simp [c, hcoord0]
  let I := Fin rg ⊕ (Fin n ⊕ Fin n)
  let φfun : (I → C) → L := fun v =>
    (∑ i, algebraMap C L (v (Sum.inl i)) * g i) +
      (∑ m, algebraMap C L (v (Sum.inr (Sum.inl m))) * w m) +
      ∑ m, algebraMap C L (v (Sum.inr (Sum.inr m))) * (w m ^ p)
  have hφfun_add : ∀ v v' : I → C, φfun (v + v') = φfun v + φfun v' := by
    intro v v'
    simp only [φfun, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  have hφfun_smul : ∀ (t : C) (v : I → C), φfun (t • v) = t • φfun v := by
    intro t v
    simp only [φfun, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [Algebra.smul_def]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_assoc]
  let φ : (I → C) →ₗ[C] L :=
    { toFun := φfun
      map_add' := hφfun_add
      map_smul' := hφfun_smul }
  haveI : FiniteDimensional C (I → C) := inferInstance
  let R : Submodule C (I → C) := LinearMap.ker φ
  haveI : FiniteDimensional C R := Submodule.finiteDimensional_of_le (S₁ := R) (S₂ := ⊤) le_top
  let e := Module.finrank C R
  let bR : Module.Basis (Fin e) C R := Module.finBasis C R
  let rho : Fin e → I → C := fun k => (bR k).1
  have hrho_mem : ∀ k, φ (rho k) = 0 := fun k => LinearMap.mem_ker.mp (bR k).2
  let α : Fin e → Fin rg → C := fun k i => rho k (Sum.inl i)
  let β : Fin e → Fin n → C := fun k m => rho k (Sum.inr (Sum.inl m))
  let γ : Fin e → Fin n → C := fun k m => rho k (Sum.inr (Sum.inr m))
  let rvec : ℕ → I → C := fun b =>
    Sum.elim (r b) (Sum.elim (coord b) (fun m => - (coord (b + 1) m) ^ p))
  have hφrvec : ∀ b, φfun (rvec b) = 0 := by
    intro b
    simp only [φfun, rvec, Sum.elim_inl, Sum.elim_inr]
    have hneg : (∑ m, algebraMap C L (- (coord (b + 1) m) ^ p) * (w m ^ p)) =
        - ∑ m, algebraMap C L (coord (b + 1) m ^ p) * (w m ^ p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_neg, neg_mul]
    rw [hneg, ← hzpow (b + 1), ← hz_sum b, hroot b]
    ring
  have hmem_R : ∀ b, rvec b ∈ R := fun b => LinearMap.mem_ker.mpr (hφrvec b)
  let uR : ℕ → R := fun b => ⟨rvec b, hmem_R b⟩
  let μ : ℕ → Fin e → C := fun b k => bR.repr (uR b) k
  have hu_rep : ∀ (b : ℕ) (x : I), rvec b x = ∑ k, μ b k * rho k x := by
    intro b x
    have h := congrArg (fun w : R => w.1 x) (bR.sum_repr (uR b))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [show rvec b x = (uR b).1 x from rfl, ← h]
  have hg : ∀ b i, (∑ k, μ b k * α k i) ^ (p ^ b) = (A i).coeff b := by
    intro b i
    have h := hu_rep b (Sum.inl i)
    have hsum : (∑ k, μ b k * α k i) = r b i := by
      rw [← h]
      rfl
    rw [hsum, hr b i]
  have hw : ∀ b m, ∑ k, μ b k * β k m = - c b m := by
    intro b m
    have h := hu_rep b (Sum.inr (Sum.inl m))
    have hsum : (∑ k, μ b k * β k m) = coord b m := by
      rw [← h]
      rfl
    rw [hsum]
    simp [c]
  have hwp : ∀ b m, ∑ k, μ b k * γ k m = c (b + 1) m ^ p := by
    intro b m
    have h := hu_rep b (Sum.inr (Sum.inr m))
    have hsum : (∑ k, μ b k * γ k m) = - (coord (b + 1) m) ^ p := by
      rw [← h]
      rfl
    have hneg : (- coord (b + 1) m) ^ p = - (coord (b + 1) m ^ p) := by
      simpa only [iterateFrobenius_def, pow_one] using
        map_neg (iterateFrobenius C p 1) (coord (b + 1) m)
    rw [hsum]
    simp only [c]
    exact hneg.symm
  obtain ⟨Y, hAY, hYB⟩ :=
    telescoping_rows (C := C) (p := p) α β γ A c hc0 μ hg hw hwp
  let Bmat : Matrix (Fin e) (Fin n) (SkewSeries C p) :=
    fun k m => const (β k m) + const (γ k m) * tau
  have hconst_poly : ∀ a : C, (const (C := C) (p := p) a).IsPoly := by
    intro a
    refine ⟨1, fun t ht => ?_⟩
    change (if t = 0 then a else 0) = 0
    simp [show t ≠ 0 by omega]
  have htau_poly : (tau : SkewSeries C p).IsPoly := by
    refine ⟨2, fun t ht => ?_⟩
    change (if t = 1 then (1 : C) else 0) = 0
    simp [show t ≠ 1 by omega]
  have hBpoly : ∀ k m, (Bmat k m).IsPoly := by
    intro k m
    exact isPoly_add (hconst_poly _) (isPoly_mul (hconst_poly _) htau_poly)
  obtain ⟨e', X, hXpoly, hXB, hYspan⟩ :=
    exists_poly_left_kernel (C := C) (p := p) Bmat hBpoly
  have hYmem : (fun k => ι (Y k)) ∈
      Submodule.span (SkewLaurent C p) (Set.range fun j k => ι (X j k)) :=
    hYspan Y (by simpa [Bmat] using hYB)
  rw [Submodule.mem_span_range_iff_exists_fun] at hYmem
  obtain ⟨cY, hcY⟩ := hYmem
  let P : Fin e' → Fin rg → SkewSeries C p := fun j i => ∑ k, X j k * const (α k i)
  have hPpoly : ∀ j i, (P j i).IsPoly := by
    intro j i
    exact isPoly_finset_sum Finset.univ _ fun k _ =>
      isPoly_mul (hXpoly j k) (hconst_poly (α k i))
  let Rrow : Fin e → Fin (rg + n) → SkewSeries C p := fun k =>
    Fin.append (fun i => const (α k i)) (Bmat k)
  have evalTrunc_append : ∀ (P' : Fin rg → SkewSeries C p) (Q' : Fin n → SkewSeries C p)
      (u1 : Fin rg → L) (u2 : Fin n → L) (N : ℕ),
      evalTrunc (Fin.append P' Q') (Fin.append u1 u2) N =
        evalTrunc P' u1 N + evalTrunc Q' u2 N := by
    intro P' Q' u1 u2 N
    unfold evalTrunc
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.sum_add_distrib]
  have hRpoly : ∀ k r, (Rrow k r).IsPoly := by
    intro k r
    change (Fin.append (fun i => const (α k i)) (Bmat k) r).IsPoly
    refine Fin.addCases ?_ ?_ r
    · intro i
      simpa [Fin.append_left] using hconst_poly (α k i)
    · intro m
      simpa [Fin.append_right] using hBpoly k m
  have hcoeff_const0 : ∀ a : C, (const (C := C) (p := p) a).coeff 0 = a := by
    intro a
    change (if (0 : ℕ) = 0 then a else 0) = a
    simp
  have hcoeff_tau0 : ∀ a : C, (const (C := C) (p := p) a * tau).coeff 0 = 0 := by
    intro a
    have h := (coeff_mul_const_tau_aux (C := C) (p := p) (1 : SkewSeries C p) a 0).2
    simpa using h
  have hcoeff_tau1 : ∀ a : C, (const (C := C) (p := p) a * tau).coeff 1 = a := by
    intro a
    have h := (coeff_mul_const_tau_aux (C := C) (p := p) (1 : SkewSeries C p) a 0).1
    rw [show (1 : SkewSeries C p) * (const a * tau) = const a * tau by rw [one_mul]] at h
    simpa [pow_zero, SkewSeries.coeff_one] using h
  have hconst_eval2 : ∀ (k : Fin e),
      evalTrunc (fun i => const (C := C) (p := p) (α k i)) g 2 =
        ∑ i, algebraMap C L (α k i) * g i := by
    intro k
    unfold evalTrunc
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp [SkewSeries.const, pow_one]
  have hcoeff_const1 : ∀ a : C, (const (C := C) (p := p) a).coeff 1 = 0 := by
    intro a
    change (if (1 : ℕ) = 0 then a else 0) = 0
    simp
  have hBmat_eval2 : ∀ (k : Fin e),
      evalTrunc (Bmat k) w 2 =
        ∑ m, (algebraMap C L (β k m) * w m +
          algebraMap C L (γ k m) * (w m ^ p)) := by
    intro k
    unfold evalTrunc
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Bmat, hcoeff_const0, hcoeff_const1, hcoeff_tau0, hcoeff_tau1, pow_one]
  have hRkeval : ∀ k, evalTrunc (Rrow k) (Fin.append g w) 2 = 0 := by
    intro k
    change evalTrunc (Fin.append (fun i => const (α k i)) (Bmat k))
      (Fin.append g w) 2 = 0
    rw [evalTrunc_append, hconst_eval2, hBmat_eval2]
    rw [Finset.sum_add_distrib]
    have hφ := hrho_mem k
    have hφ' : (∑ i, algebraMap C L (rho k (Sum.inl i)) * g i) +
        (∑ m, algebraMap C L (rho k (Sum.inr (Sum.inl m))) * w m) +
        ∑ m, algebraMap C L (rho k (Sum.inr (Sum.inr m))) * (w m ^ p) = 0 := by
      simpa [φ, φfun] using hφ
    rw [← add_assoc]
    exact hφ'
  have hann_all : ∀ k, PolyAnnihilates (Rrow k) (Fin.append g w) := by
    intro k
    refine ⟨2, ?_, hRkeval k⟩
    intro j t ht
    refine Fin.addCases ?_ ?_ j
    · intro i
      have hleft : Rrow k (Fin.castAdd n i) = const (α k i) := by
        simp [Rrow, Fin.append_left]
      rw [hleft]
      change (if t = 0 then α k i else 0) = 0
      simp [show t ≠ 0 by omega]
    · intro m
      have hright : Rrow k (Fin.natAdd rg m) = Bmat k m := by
        simp [Rrow, Fin.append_right]
      rw [hright]
      have hc1 : (const (C := C) (p := p) (β k m)).coeff t = 0 := by
        change (if t = 0 then β k m else 0) = 0
        simp [show t ≠ 0 by omega]
      have hc3 : (const (C := C) (p := p) (γ k m) * tau).coeff t = 0 := by
        have h := (coeff_mul_const_tau_aux (C := C) (p := p) (1 : SkewSeries C p) (γ k m) (t - 1)).1
        have ht' : t - 1 + 1 = t := by omega
        rw [ht'] at h
        simpa [SkewSeries.coeff_one, show t - 1 ≠ 0 by omega] using h
      dsimp only [Bmat]
      rw [SkewSeries.coeff_add, hc1, hc3, add_zero]
  have hcomb : ∀ j : Fin e',
      PolyAnnihilates (fun r => ∑ k, X j k * Rrow k r) (Fin.append g w) := by
    intro j
    exact polyAnnihilates_comb (C := C) (p := p) Rrow hRpoly (Fin.append g w) hann_all
      (fun k => X j k) (fun k => hXpoly j k)
  have hPann : ∀ j, PolyAnnihilates (P j) g := by
    intro j
    obtain ⟨N, hNcoeff, hNeval⟩ := hcomb j
    refine ⟨N, ?_, ?_⟩
    · intro i t ht
      have hleft : (fun r => ∑ k, X j k * Rrow k r) (Fin.castAdd n i) = P j i := by
        simp [P, Rrow, Fin.append_left]
      have := hNcoeff (Fin.castAdd n i) t ht
      simpa [hleft] using this
    · have hrowEq : (fun r => ∑ k, X j k * Rrow k r) =
          Fin.append (P j) (fun _ => (0 : SkewSeries C p)) := by
        funext r
        refine Fin.addCases ?_ ?_ r
        · intro i
          simp [P, Rrow, Fin.append_left]
        · intro m
          have hz : ∑ k, X j k * Bmat k m = 0 := hXB j m
          simp [Rrow, Fin.append_right, hz]
      rw [hrowEq] at hNeval
      rw [evalTrunc_append] at hNeval
      have hzeroEval : evalTrunc (fun _ : Fin n => (0 : SkewSeries C p)) w N = 0 := by
        simp [evalTrunc]
      rw [hzeroEval, add_zero] at hNeval
      exact hNeval
  have hYk : ∀ k, ι (Y k) = ∑ j : Fin e', cY j * ι (X j k) := by
    intro k
    have h := congrFun hcY k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hAι : ∀ i, ι (A i) = ∑ k, ι (Y k) * ι (const (α k i)) := by
    intro i
    rw [hAY i, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_mul ι _ _
  have hAcomb : ∀ i, ι (A i) = ∑ j : Fin e', cY j * ι (P j i) := by
    intro i
    have hPmap : ∀ j : Fin e', ι (P j i) =
        ∑ k, ι (X j k) * ι (const (α k i)) := by
      intro j
      dsimp only [P]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_mul ι _ _
    calc ι (A i) = ∑ k, ι (Y k) * ι (const (α k i)) := hAι i
      _ = ∑ k, (∑ j : Fin e', cY j * ι (X j k)) * ι (const (α k i)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hYk k]
      _ = ∑ k, ∑ j : Fin e', cY j * (ι (X j k) * ι (const (α k i))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc]
      _ = ∑ j : Fin e', cY j * ∑ k, ι (X j k) * ι (const (α k i)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ j : Fin e', cY j * ι (P j i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hPmap j]
  refine ⟨e', P, hPpoly, hPann, ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨cY, ?_⟩
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (hAcomb i).symm

/-- **L1.6–7. Finite equations** (ms Lemma `finite`). If all partial sums of a formal row `A` on
the generators `g` of `K` are `p^b`-th powers in `K`, then `A` is a left `C((τ))`-combination of
polynomial rows annihilating `g`.

Proof outline: `z_b = S_b^{1/p^b}` all lie in one finite-dimensional `C`-space. Use the
Rees-algebra integral closure (L1.6) instead of the ms's projective model. The relations
`z_b + a_b^{p^{-b}} g − z_{b+1}^p = 0` telescope; eliminate the `w`-columns over `Frac C[τ]` (L1.7). -/
theorem finite_equations [IsAlgClosed C] {rg : ℕ} (g : Fin rg → L)
    (K : IntermediateField C L) (hK : K = IntermediateField.adjoin C (Set.range g))
    (A : Fin rg → SkewSeries C p) (hA : ∀ b ≥ 1, IsPowIn (p := p) K b (evalTrunc A g b)) :
    ∃ (e : ℕ) (P : Fin e → Fin rg → SkewSeries C p),
      (∀ k i, (P k i).IsPoly) ∧ (∀ k, PolyAnnihilates (P k) g) ∧
      (fun i => ι (A i)) ∈ Submodule.span (SkewLaurent C p) (Set.range fun k i => ι (P k i)) := by
  obtain ⟨V, hV, hz⟩ := exists_finiteDimensional_roots g K hK A hA
  exact finite_equations_of_roots g A V hV fun b hb => by
    obtain ⟨z, hzV, _, hzeq⟩ := hz b hb
    exact ⟨z, hzV, hzeq⟩

end CarlitzAxSchanuel.Core
