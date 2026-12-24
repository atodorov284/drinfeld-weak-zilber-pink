module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Infra.Ultraproduct
public import DrinfeldWeakZilberPink.Infra.FibreDim
public import DrinfeldWeakZilberPink.Infra.RelSys
public import DrinfeldWeakZilberPink.Proofs.FormalASVariety
public import DrinfeldWeakZilberPink.Proofs.AnalyticAS

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `thm:UAS` (uniform Ax-Schanuel, task A5)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 3, task A5.
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:UAS` and its
proof (§ "Proof of Theorem thm:UAS").

The proof follows route R2 of `goals/weak-zilber-pink/INFRA.md`. If no finite list works, choose
for every finite set `F` of relation systems a counterexample to the list `F ∪ {lieAll}`, and take
the ultraproduct along an ultrafilter `𝒰 ≥ atTop` on `Finset RelSys`. Since `Kb` is countable,
`Finset RelSys` is small, so the index set can be taken in the universe `u` of the fields `C`
(`thm:ultraAS` needs `ι : Type u`).

* `UltraASConcl`: the conclusion of the frozen `ultraAS` for `G` at universe `u`, taken as a
  hypothesis until `ultraAS` is proved (then `UAS_proof := UAS_of G (ultraAS_proof hP hT G) I`).
* `sat_honest`: `x_N` satisfies `R_∞` for `𝒰`-almost all `N` (`R_∞` is finite dimensional).
* `dim_honest`: `h_N + dim R_∞ ≤ dim W_{c_N}` for `𝒰`-almost all `N`. This is the heart of the
  proof: otherwise `h` is `𝒰`-constant after capping, `dim W_{c*} < h + dim R_∞` by Łoś for the
  quantifier-free fibre dimension condition (`FibreDim.fibreDim_lt_qf`), while `ultraAS` gives
  `h + dim R_∞` algebraically independent coordinates of a point of `W_{c*}` over `𝒞`
  (`card_le_varDim_of_point`).
* `UAS_of`: the statement of `thm:UAS`, from `UltraASConcl`.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

namespace UAS

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The conclusion of the frozen `thm:ultraAS` (`WeakZilberPink.ultraAS`) for `G`, at universe
`u`. -/
def UltraASConcl.{w, w₁, w₂} {Fq : Type w₁} [Field Fq] [Fintype Fq] {Kb : Type w₂} [Field Kb]
    [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb) : Prop :=
  ∀ {ι : Type w} (𝒰 : Ultrafilter ι) (C : ι → Type w) [∀ N, Field (C N)]
    [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)]
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) [∀ N, (𝔭 N).IsPrime] (h : ℕ),
    (∀ᶠ N in (𝒰 : Filter ι), (h : WithBot ℕ∞) ≤ ringKrullDim (SS (C N) G.n (𝔭 N))) →
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.honestRelSys 𝒰 C 𝔭).dim ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) G.n (𝔭 N)))).fieldRange
        (fun j : s => Ultraproduct.mk 𝒰 (fun N => LL (C N) G.n (𝔭 N))
          (fun N => G.graphL (C N) (𝔭 N) j.1))

/-! ### Countability: the index set `Finset RelSys` is small -/

/-- `k̄` is countable (algebraic over the countable field `𝔽_q(T)`). -/
theorem countable_Kb {Fq : Type*} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] : Countable Kb := by
  haveI : Countable (RatFunc Fq) := by
    have hsurj : Function.Surjective (fun pq : Polynomial Fq × {q : Polynomial Fq // q ≠ 0} =>
        RatFunc.mk pq.1 pq.2.1) := by
      intro x
      induction x using RatFunc.induction_on' with
      | _ p q hq => exact ⟨(p, ⟨q, hq⟩), rfl⟩
    exact hsurj.countable
  have h := Algebra.IsAlgebraic.lift_cardinalMk_le_max (RatFunc Fq) Kb
  have h1 : Cardinal.lift.{v} (Cardinal.mk (RatFunc Fq)) ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0_iff.2 inferInstance)
  have h2 : Cardinal.lift (Cardinal.mk Kb) ≤ Cardinal.aleph0 :=
    h.trans (max_le h1 le_rfl)
  exact Cardinal.mk_le_aleph0_iff.1 (Cardinal.lift_le_aleph0.1 h2)

/-- A Noetherian module over a ring that is countable has countably many submodules. -/
theorem countable_submodule {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] [Countable V]
    [IsNoetherian K V] : Countable (Submodule K V) := by
  classical
  refine Function.Injective.countable
    (f := fun S : Submodule K V => (IsNoetherian.noetherian S).choose) ?_
  intro S T hST
  rw [← (IsNoetherian.noetherian S).choose_spec, ← (IsNoetherian.noetherian T).choose_spec]
  exact congrArg (fun t : Finset V => Submodule.span K (t : Set V)) hST

/-- There are countably many relation systems. -/
theorem countable_relSys (G : ProdModule Fq Kb) : Countable G.RelSys := by
  haveI := countable_Kb (Fq := Fq) (Kb := Kb)
  haveI : ∀ lam, Countable (Submodule (G.E lam) (G.Idx lam → G.E lam)) := fun lam =>
    countable_submodule
  refine Function.Injective.countable (f := fun R : G.RelSys => R.R) ?_
  intro R R' h
  cases R
  cases R'
  simp only at h
  rw [h]

/-! ### Varieties -/

/-- `dim X ≤ |σ|` for `X ⊆ C^σ`. -/
theorem varDim_le_card {σ C : Type*} [Finite σ] [Field C] (X : Set (σ → C)) :
    varDim X ≤ (Nat.card σ : WithBot ℕ∞) := by
  unfold varDim
  refine (ringKrullDim_quotient_le _).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]

/-- Specialization of a polynomial in `(y, c)` over `Kb` at the parameter `c ∈ C^m`. -/
def specG {ι Kb' C : Type*} [Field Kb'] [Field C] [Algebra Kb' C] {m : ℕ} (c : Fin m → C)
    (f : MvPolynomial (ι ⊕ Fin m) Kb') : MvPolynomial ι C :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (c i)))
    (MvPolynomial.map (algebraMap Kb' C) f)

theorem eval₂_specG {ι Kb' C L : Type*} [Field Kb'] [Field C] [Algebra Kb' C] [CommRing L]
    [Algebra Kb' L] (ψ : C →+* L) (hψ : ∀ r, ψ (algebraMap Kb' C r) = algebraMap Kb' L r)
    {m : ℕ} (c : Fin m → C) (z : ι → L) (f : MvPolynomial (ι ⊕ Fin m) Kb') :
    MvPolynomial.eval₂ ψ z (specG c f) = MvPolynomial.aeval (Sum.elim z (fun i => ψ (c i))) f := by
  have h : (MvPolynomial.eval₂Hom ψ z).comp
      ((MvPolynomial.aeval (R := C) (Sum.elim MvPolynomial.X
        (fun i => MvPolynomial.C (c i)))).toRingHom.comp (MvPolynomial.map (algebraMap Kb' C))) =
      (MvPolynomial.aeval (Sum.elim z (fun i => ψ (c i)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, hψ]
    · intro i
      cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (ι ⊕ Fin m) Kb' →+* L => φ f) h

/-- The fibre `W_c` is the zero set of the specialized ideal. -/
theorem fibre_eq_zeroLocus_specG {ι Kb' C : Type*} [Field Kb'] [Field C] [Algebra Kb' C] {m : ℕ}
    (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb')) (c : Fin m → C) :
    fibre I c = MvPolynomial.zeroLocus C (Ideal.span (specG c '' (I : Set (MvPolynomial (ι ⊕ Fin m) Kb')))) := by
  have key : ∀ (y : ι → C) (f : MvPolynomial (ι ⊕ Fin m) Kb'),
      MvPolynomial.aeval y (specG c f) = MvPolynomial.aeval (Sum.elim y c) f := by
    intro y f
    rw [MvPolynomial.aeval_def]
    exact eval₂_specG (Kb' := Kb') (algebraMap C C) (fun r => rfl) c y f
  ext y
  simp only [fibre, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hy f hf
    have hle : Ideal.span (specG c '' (I : Set (MvPolynomial (ι ⊕ Fin m) Kb'))) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      change MvPolynomial.aeval y (specG c g) = 0
      rw [key]
      exact hy g hg
    exact hle hf
  · intro hy f hf
    rw [← key]
    exact hy _ (Ideal.subset_span ⟨f, hf, rfl⟩)

/-! ### Counterexample data -/

variable (G : ProdModule Fq Kb)

/-- The data of an instance of `thm:UAS` for the family `I`: a field `C`, a parameter `c`, a
shift `(a, b)` and a formal family `(S, x)` of dimension `≥ h` whose shifted graph point lies on
`W_c`. -/
structure Data {m : ℕ} (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb)) where
  C : Type u
  [fld : Field C]
  [ac : IsAlgClosed C]
  [alg : Algebra Kb C]
  c : Fin m → C
  a : Fin G.n → C
  b : Fin G.n → C
  𝔭 : Ideal (MvPowerSeries (Fin G.n) C)
  prime : 𝔭.IsPrime
  h : ℕ
  hdim : (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭)
  hvan : ∀ f ∈ I, MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0

attribute [instance] Data.fld Data.ac Data.alg

variable {G}

/-- `x_N` satisfies the honest relation system `R_∞` for `𝒰`-almost all `N`. -/
theorem sat_honest {ι : Type*} (𝒰 : Ultrafilter ι) (C : ι → Type*) [∀ N, Field (C N)]
    [∀ N, Algebra Kb (C N)] (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) :
    ∀ᶠ N in (𝒰 : Filter ι), (G.honestRelSys 𝒰 C 𝔭).Sat (G.xS (C N) (𝔭 N)) := by
  classical
  have hfin : ∀ lam, ∀ᶠ N in (𝒰 : Filter ι),
      (G.honestRelSys 𝒰 C 𝔭).R lam ≤ (G.relSysOf (G.xS (C N) (𝔭 N))).R lam := by
    intro lam
    let b := Module.finBasis (G.E lam) ((G.honestRelSys 𝒰 C 𝔭).R lam)
    have hb : ∀ i, ∀ᶠ N in (𝒰 : Filter ι),
        G.form (SS (C N) G.n (𝔭 N)) lam (b i : G.Idx lam → G.E lam)
          (G.nu (G.xS (C N) (𝔭 N))) = 0 :=
      fun i => (G.mem_honestRelSys_iff 𝒰 C 𝔭 lam (b i)).1 (b i).2
    filter_upwards [Filter.eventually_all.2 hb] with N hN
    intro c hc
    have hc' : c = ∑ i, b.repr ⟨c, hc⟩ i • (b i : G.Idx lam → G.E lam) := by
      have := congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [hc']
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((G.mem_relSysOf_iff _ lam _).2 (hN i))
  filter_upwards [Filter.eventually_all.2 hfin] with N hN
  exact (G.sat_iff_le_relSysOf _ _).2 hN

/-- **Heart of the proof of `thm:UAS`.** Along an ultrafilter, `h_N + dim R_∞ ≤ dim W_{c_N}` for
`𝒰`-almost all `N`. -/
theorem dim_honest (hU : UltraASConcl.{u} G) {m : ℕ}
    (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb))
    {ι : Type u} (𝒰 : Ultrafilter ι) (D : ι → Data.{u} G I) :
    ∀ᶠ N in (𝒰 : Filter ι), ((D N).h : WithBot ℕ∞) +
      ((G.honestRelSys 𝒰 (fun N => (D N).C) (fun N => (D N).𝔭)).dim : WithBot ℕ∞) ≤
        varDim (fibre I (D N).c) := by
  classical
  set C : ι → Type u := fun N => (D N).C with hCdef
  set 𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N)) := fun N => (D N).𝔭 with h𝔭def
  haveI : ∀ N, (𝔭 N).IsPrime := fun N => (D N).prime
  set R := G.honestRelSys 𝒰 C 𝔭 with hRdef
  set k := R.dim with hkdef
  by_contra hne
  have hlt : ∀ᶠ N in (𝒰 : Filter ι),
      varDim (fibre I (D N).c) < ((D N).h : WithBot ℕ∞) + (k : WithBot ℕ∞) := by
    filter_upwards [Ultrafilter.eventually_not.2 hne] with N hN
    exact lt_of_not_ge hN
  -- cap `h_N` at `B = 2n + 1`
  set B := 2 * G.n + 1 with hB
  let h' : ι → ℕ := fun N => min (D N).h B
  have hlt' : ∀ᶠ N in (𝒰 : Filter ι),
      varDim (fibre I (D N).c) < ((h' N + k : ℕ) : WithBot ℕ∞) := by
    filter_upwards [hlt] with N hN
    by_cases hle : (D N).h ≤ B
    · have : h' N = (D N).h := min_eq_left hle
      rw [this, Nat.cast_add]
      exact hN
    · have : h' N = B := min_eq_right (le_of_not_ge hle)
      rw [this]
      have h1 := varDim_le_card (fibre I (D N).c)
      rw [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      refine lt_of_le_of_lt h1 ?_
      exact_mod_cast (show G.n + G.n < B + k by omega)
  -- `h'` is constant along `𝒰`
  obtain ⟨h0, -, hh0⟩ : ∃ h0 ∈ ((Finset.range (B + 1) : Finset ℕ) : Set ℕ),
      {N | h' N = h0} ∈ 𝒰 := by
    refine (Ultrafilter.finite_biUnion_mem_iff (Finset.finite_toSet _)).1 ?_
    refine Filter.mem_of_superset Filter.univ_mem fun N _ => ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    exact ⟨h' N, Nat.lt_succ_of_le (min_le_right _ _), rfl⟩
  have hh0' : ∀ᶠ N in (𝒰 : Filter ι), h' N = h0 := hh0
  have hh : ∀ᶠ N in (𝒰 : Filter ι), (h0 : WithBot ℕ∞) ≤ ringKrullDim (SS (C N) G.n (𝔭 N)) := by
    filter_upwards [hh0'] with N hN
    rw [← hN]
    exact le_trans (by exact_mod_cast min_le_left _ _) (D N).hdim
  obtain ⟨s, hs, hind⟩ := hU 𝒰 C 𝔭 h0 hh
  -- upper bound: `dim W_{c*} < h0 + k` by Łoś
  obtain ⟨Φ, hΦ⟩ := FibreDim.fibreDim_lt_qf (Kb := Kb) I (h0 + k)
  have hev : ∀ᶠ N in (𝒰 : Filter ι), Φ.Holds (fun t => (D N).c t) := by
    filter_upwards [hlt', hh0'] with N h1 h2
    rw [hΦ]
    rw [h2] at h1
    exact h1
  let 𝒞 := Ultraproduct 𝒰 C
  haveI : IsAlgClosed 𝒞 := Ultraproduct.isAlgClosed (U := 𝒰) (K := C)
  let cst : Fin m → 𝒞 := fun t => Ultraproduct.mk 𝒰 C (fun N => (D N).c t)
  have hstar : Φ.Holds cst :=
    (Ultraproduct.holds_mk_iff (U := 𝒰) (K := C) Φ (fun t N => (D N).c t)).2 hev
  have hup : varDim (fibre I cst) < ((h0 + k : ℕ) : WithBot ℕ∞) := (hΦ 𝒞 cst).1 hstar
  -- lower bound: `h0 + k` independent coordinates of a point of `W_{c*}`
  let LL' : ι → Type u := fun N => LL (C N) G.n (𝔭 N)
  let Kst := Ultraproduct 𝒰 LL'
  let φ : 𝒞 →+* Kst := ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) G.n (𝔭 N)))
  letI : Algebra 𝒞 Kst := φ.toAlgebra
  let zst : Fin G.n ⊕ Fin G.n → Kst := fun j =>
    Ultraproduct.mk 𝒰 LL' (fun N => G.graphL (C N) (𝔭 N) j)
  have hind' : AlgebraicIndependent 𝒞 (fun j : s => zst j.1) :=
    AlgebraicIndependent.of_ringHom_of_comp_eq (R := 𝒞) (x := fun j : s => zst j.1)
      φ.rangeRestrictField (RingHom.id Kst) hind φ.rangeRestrictField.injective (by
        ext x; rfl)
  let abst : Fin G.n ⊕ Fin G.n → 𝒞 := fun j =>
    Ultraproduct.mk 𝒰 C (fun N => Sum.elim (D N).a (D N).b j)
  let z : Fin G.n ⊕ Fin G.n → Kst := fun j => algebraMap 𝒞 Kst (abst j) + zst j
  have hindz : AlgebraicIndependent 𝒞 (fun j : s => z j.1) :=
    algebraicIndependent_add_algebraMap hind' (fun j => abst j.1)
  have hψ : ∀ r : Kb, φ (algebraMap Kb 𝒞 r) = algebraMap Kb Kst r := by
    intro r
    rw [Ultraproduct.algebraMap_eq, Ultraproduct.algebraMap_eq]
    change ultraMap _ _ (Ultraproduct.mk _ _ _) = _
    rw [ultraMap_mk]
    congr 1
    funext N
    exact (IsScalarTower.algebraMap_apply Kb (C N) (LL (C N) G.n (𝔭 N)) r).symm
  have hpt : Sum.elim z (fun i => φ (cst i)) = fun t => Ultraproduct.mk 𝒰 LL' (fun N =>
      algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N))
        (G.shiftedPt (C N) (𝔭 N) (D N).a (D N).b (D N).c t)) := by
    funext t
    rcases t with (i | i) | i
    · change φ (abst (Sum.inl i)) + zst (Sum.inl i) = _
      change ultraMap _ _ (Ultraproduct.mk _ _ _) + _ = _
      rw [ultraMap_mk, ← map_add]
      congr 1
      funext N
      simp only [ProdModule.shiftedPt, ProdModule.graphL, Sum.elim_inl, map_add]
      rfl
    · change φ (abst (Sum.inr i)) + zst (Sum.inr i) = _
      change ultraMap _ _ (Ultraproduct.mk _ _ _) + _ = _
      rw [ultraMap_mk, ← map_add]
      congr 1
      funext N
      simp only [ProdModule.shiftedPt, ProdModule.graphL, Sum.elim_inl, Sum.elim_inr, map_add]
      rfl
    · change ultraMap _ _ (Ultraproduct.mk _ _ _) = _
      rw [ultraMap_mk]
      rfl
  have hz : ∀ f ∈ Ideal.span (specG cst '' (I : Set (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb))), MvPolynomial.aeval z f = 0 := by
    have hle : Ideal.span (specG cst '' (I : Set (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb))) ≤
        RingHom.ker (MvPolynomial.aeval (R := 𝒞) z).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      change MvPolynomial.aeval z (specG cst g) = 0
      rw [MvPolynomial.aeval_def]
      change MvPolynomial.eval₂ φ z (specG cst g) = 0
      rw [eval₂_specG φ hψ, hpt, Ultraproduct.aeval_mk Kb g, Ultraproduct.mk_eq_zero_iff]
      refine Filter.Eventually.of_forall fun N => ?_
      change MvPolynomial.aeval (algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) ∘
        G.shiftedPt (C N) (𝔭 N) (D N).a (D N).b (D N).c) g = 0
      rw [MvPolynomial.aeval_algebraMap_apply, (D N).hvan g hg, map_zero]
    exact fun f hf => hle hf
  have hcard := card_le_varDim_of_point _ z hz s hindz
  rw [← fibre_eq_zeroLocus_specG, hs] at hcard
  exact absurd (lt_of_le_of_lt hcard hup) (by push_cast; exact lt_irrefl _)

variable (G)

/-- **`thm:UAS`**, from the conclusion of `thm:ultraAS`. -/
theorem UAS_of (hU : UltraASConcl.{u} G) {m : ℕ}
    (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb)) :
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧ (RelSys.lieAll : G.RelSys) ∈ 𝓛 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ I, MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧ (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibre I c) := by
  classical
  haveI := countable_relSys G
  -- the index set `Finset RelSys`, shrunk to `Type u`
  let e : Shrink.{u} (Finset G.RelSys) ≃ Finset G.RelSys := (equivShrink _).symm
  let 𝒰 : Ultrafilter (Shrink.{u} (Finset G.RelSys)) :=
    Ultrafilter.of (Filter.map e.symm Filter.atTop)
  have hmem : ∀ R : G.RelSys, ∀ᶠ i in (𝒰 : Filter _), R ∈ e i := by
    intro R
    apply Ultrafilter.of_le
    refine Filter.mem_map.2 ?_
    filter_upwards [Filter.eventually_ge_atTop {R}] with F hF
    simpa using hF (Finset.mem_singleton_self R)
  by_contra hne
  have hcex : ∀ F : Finset G.RelSys, Nonempty {D : Data G I // ∀ R ∈ insert RelSys.lieAll
      (F : Set G.RelSys), ¬ (R.Sat (G.xS D.C D.𝔭) ∧
        (D.h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibre I D.c))} := by
    intro F
    by_contra hF
    apply hne
    refine ⟨insert RelSys.lieAll (F : Set G.RelSys), F.finite_toSet.insert _,
      Set.mem_insert _ _, ?_⟩
    intro C _ _ _ c a b 𝔭 h𝔭 h hh hvan
    by_contra hR
    exact hF ⟨⟨Data.mk (G := G) (I := I) C c a b 𝔭 h𝔭 h hh hvan,
      fun R hR' hRs => hR ⟨R, hR', hRs⟩⟩⟩
  let D : Shrink.{u} (Finset G.RelSys) → Data G I := fun i => (Classical.choice (hcex (e i))).1
  have hD : ∀ i, ∀ R ∈ insert RelSys.lieAll ((e i : Finset G.RelSys) : Set G.RelSys),
      ¬ (R.Sat (G.xS (D i).C (D i).𝔭) ∧ ((D i).h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤
        varDim (fibre I (D i).c)) := fun i => (Classical.choice (hcex (e i))).2
  set Rinf := G.honestRelSys 𝒰 (fun i => (D i).C) (fun i => (D i).𝔭)
  obtain ⟨i, hi1, hi2, hi3⟩ := ((sat_honest 𝒰 (fun i => (D i).C) (fun i => (D i).𝔭)).and
    ((dim_honest hU I 𝒰 D).and (hmem Rinf))).exists
  exact hD i Rinf (Set.mem_insert_of_mem _ hi3) ⟨hi1, hi2⟩

end UAS

end

end WeakZilberPink
