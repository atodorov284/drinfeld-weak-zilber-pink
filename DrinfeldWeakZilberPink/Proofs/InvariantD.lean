module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Foundations.InvariantCurves
public import DrinfeldWeakZilberPink.Unified.SupportingV2

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `thm:invariant` in the frozen form (`WeakZilberPink.invariant`)

`invariant_proof` has the type of the frozen `invariant` (`Statement.lean`). It is
`WeakZilberPink.Invariant.invariant_curve` (`InvariantCurves.lean`, modules with coefficients in
`K`, curve given by a prime ideal) transported to the frozen setting (modules over `Kb = k̄`, points
in `K ⊇ Kb`, curve given as an irreducible Zariski closed set):

* the modules are base changed along `Kb → K` (`DrinfeldData.mapAlgHom`), and `Φ_a` on `K^n` is the
  same map (`Phi_eq_PhiA`);
* `V = Z(I(V))` with `I(V)` prime, `varDim V = dim K[Y]/I(V)`;
* the fixed point has coordinates algebraic over `k`, hence in `Kb` (algebraically closed);
* `B = Z(J)` with `J` prime of dimension one gives `I(B) = J` (Nullstellensatz), hence
  `IsConnAlgSubgroup B`, `varDim B = 1`.
-/

namespace WeakZilberPink

open DenisAxSchanuel

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

namespace InvariantD

variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable {K : Type*} [Field K] [Algebra Kb K] [Algebra (RatFunc Fq) K]
  [IsScalarTower (RatFunc Fq) Kb K]

theorem addCompPowG_map' (f : Kb →+* K) (Q : ℕ) (D : ℕ → Kb) :
    ∀ m j, addCompPowG Q (fun i => f (D i)) m j = f (addCompPowG Q D m j) := by
  intro m
  induction m with
  | zero => intro j; simp only [addCompPowG, addIdG]; split_ifs <;> simp
  | succ m ih =>
      intro j
      simp only [addCompPowG, addCompG, ih, map_sum, map_mul, map_pow]

theorem phiAG_mapAlgHom (φ : DrinfeldData Fq Kb) (a : Polynomial Fq) (m : ℕ) :
    Invariant.phiAG (φ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)) a m =
      algebraMap Kb K (WeakZilberPink.phiAG φ a m) := by
  have hD : (φ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)).phiCoeffsG =
      fun i => algebraMap Kb K (φ.phiCoeffsG i) := by
    funext j
    unfold DrinfeldData.phiCoeffsG
    split_ifs
    · simp [theta, ← IsScalarTower.algebraMap_apply]
    · rfl
  simp only [Invariant.phiAG, WeakZilberPink.phiAG, hD, map_sum, map_mul,
    addCompPowG_map' (algebraMap Kb K), ← IsScalarTower.algebraMap_apply]

end InvariantD

open InvariantD in
theorem invariant_proof {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
    [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb) {K : Type*} [Field K] [IsAlgClosed K] [Algebra Kb K]
    (a : Polynomial Fq) (ha : 0 < a.natDegree) (V : Set (Fin G.n → K))
    (hV : IsIrred V) (hdim : varDim V = 1) (hinv : ∀ y ∈ V, G.Phi K a y ∈ V) :
    ∃ x₀ : Fin G.n → Kb, G.Phi K a (ofBase x₀) = ofBase x₀ ∧
      ∃ B : Set (Fin G.n → K), G.IsSubModule K B ∧ varDim B = 1 ∧
        V = transl (ofBase x₀) B := by
  classical
  letI : Algebra (RatFunc Fq) K := Algebra.compHom K (algebraMap (RatFunc Fq) Kb)
  haveI : IsScalarTower (RatFunc Fq) Kb K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ' : Fin G.n → DrinfeldData Fq K :=
    fun i => (G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)
  have hPhi : ∀ (b : Polynomial Fq) (y : Fin G.n → K), G.Phi K b y = Invariant.PhiA φ' b y := by
    intro b y
    funext i
    simp only [ProdModule.Phi, Invariant.PhiA, evalAdd, φ', phiAG_mapAlgHom,
      Algebra.algebraMap_self, RingHom.id_apply]
  -- the curve as the zero locus of a prime
  obtain ⟨J₀, hJ₀⟩ := hV.1
  set I := MvPolynomial.vanishingIdeal K V with hI
  haveI : I.IsPrime := hV.2
  have hVI : MvPolynomial.zeroLocus K I = V := by
    apply le_antisymm
    · have h : J₀ ≤ I := by rw [hI, hJ₀]; exact MvPolynomial.le_vanishingIdeal_zeroLocus J₀
      exact (MvPolynomial.zeroLocus_anti_mono h).trans hJ₀.symm.le
    · exact MvPolynomial.zeroLocus_vanishingIdeal_le V
  have hinv' : Set.MapsTo (Invariant.PhiA φ' a) (MvPolynomial.zeroLocus K I)
      (MvPolynomial.zeroLocus K I) := by
    rw [hVI]
    intro y hy
    rw [← hPhi]
    exact hinv y hy
  obtain ⟨x₀, hfix, halg, B, hB, hVB⟩ :=
    Invariant.invariant_curve φ' (fun i => G.s_eq i) a ha I hdim hinv'
  -- the fixed point is defined over `Kb`
  have hx : ∀ i, ∃ b : Kb, algebraMap Kb K b = x₀ i := by
    intro i
    have h1 : IsAlgebraic Kb (x₀ i) :=
      (halg i).extendScalars (algebraMap (RatFunc Fq) Kb).injective
    exact (h1.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := Kb)
      (IsAlgClosed.splits _))
  choose xb hxb using hx
  have hofBase : (ofBase xb : Fin G.n → K) = x₀ := funext hxb
  obtain ⟨J, hJ, hJdim, hBJ⟩ := hB.curve
  haveI := hJ
  have hIB : MvPolynomial.vanishingIdeal K (B : Set (Fin G.n → K)) = J := by
    rw [hBJ]; exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus J
  refine ⟨xb, by rw [hofBase, hPhi, hfix], (B : Set (Fin G.n → K)), ⟨⟨⟨⟨J, hBJ⟩, B.zero_mem,
    fun x hx y hy => B.add_mem hx hy, fun x hx => B.neg_mem hx⟩, by rw [hIB]; exact hJ⟩,
    fun y hy => by rw [hPhi]; exact hB.stable _ y hy⟩, ?_, ?_⟩
  · unfold varDim; rw [hIB]; exact hJdim
  · rw [← hVI, hVB, hofBase]; rfl


open InvariantD in
/-- **`thm:invariant`, converse**, the frozen `invariant_converse`. The frozen sub-module `B` is only
assumed stable under `Φ_T`; `Invariant.invariant_curve` applied to `B` itself (with `a = T`) gives
`B = y₀ + B'` with `B'` a sub-`Φ`-module curve in the sense of `IsSubPhiModuleCurve` (stable under
every `Φ_b`), and `0 ∈ B` forces `B = B'`. Then `Invariant.invariant_curve_converse` applies. -/
theorem invariant_converse_proof {Kb : Type*} [Field Kb] [IsAlgClosed Kb]
    [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra Kb K]
    (a : Polynomial Fq) (ha : 0 < a.natDegree) (B : Set (Fin G.n → K))
    (hB : G.IsSubModule K B) (hdim : varDim B = 1) (x₀ : Fin G.n → K)
    (hx : G.Phi K a x₀ - x₀ ∈ B) :
    G.Phi K a '' transl x₀ B = transl x₀ B := by
  classical
  letI : Algebra (RatFunc Fq) K := Algebra.compHom K (algebraMap (RatFunc Fq) Kb)
  haveI : IsScalarTower (RatFunc Fq) Kb K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ' : Fin G.n → DrinfeldData Fq K :=
    fun i => (G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)
  have hPhi : ∀ (b : Polynomial Fq) (y : Fin G.n → K), G.Phi K b y = Invariant.PhiA φ' b y := by
    intro b y
    funext i
    simp only [ProdModule.Phi, Invariant.PhiA, evalAdd, φ', phiAG_mapAlgHom,
      Algebra.algebraMap_self, RingHom.id_apply]
  -- `B` as the zero locus of its (prime) vanishing ideal
  obtain ⟨⟨⟨J₀, hJ₀⟩, h0, -, -⟩, hprime⟩ := hB.1
  set I := MvPolynomial.vanishingIdeal K B with hI
  haveI : I.IsPrime := hprime
  have hBI : MvPolynomial.zeroLocus K I = B := by
    apply le_antisymm
    · have h : J₀ ≤ I := by rw [hI, hJ₀]; exact MvPolynomial.le_vanishingIdeal_zeroLocus J₀
      exact (MvPolynomial.zeroLocus_anti_mono h).trans hJ₀.symm.le
    · exact MvPolynomial.zeroLocus_vanishingIdeal_le B
  have hinvT : Set.MapsTo (Invariant.PhiA φ' Polynomial.X) (MvPolynomial.zeroLocus K I)
      (MvPolynomial.zeroLocus K I) := by
    rw [hBI]
    intro y hy
    rw [← hPhi]
    exact hB.2 y hy
  obtain ⟨y₀, -, -, B', hB', hBB'⟩ :=
    Invariant.invariant_curve φ' (fun i => G.s_eq i) Polynomial.X
      (by rw [Polynomial.natDegree_X]; exact Nat.one_pos) I hdim hinvT
  -- `0 ∈ B` gives `B = B'`
  rw [hBI] at hBB'
  obtain ⟨b₀, hb₀, hb₀eq⟩ := (hBB' ▸ h0 : (0 : Fin G.n → K) ∈ _)
  have hy₀ : y₀ = -b₀ := by linear_combination hb₀eq
  have hBset : B = (B' : Set (Fin G.n → K)) := by
    rw [hBB']
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      show y₀ + b ∈ B'
      rw [hy₀, neg_add_eq_sub]
      exact B'.sub_mem hb hb₀
    · intro hz
      exact ⟨z + b₀, B'.add_mem hz hb₀, by show y₀ + (z + b₀) = z; rw [hy₀]; abel⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hx' : Invariant.PhiA φ' a x₀ - x₀ ∈ B' := by
    rw [← hPhi]; rw [hBset] at hx; exact hx
  have key := Invariant.invariant_curve_converse φ' (fun i => G.s_eq i) a ha0 B' hB' x₀ hx'
  have hfun : G.Phi K a = Invariant.PhiA φ' a := funext (hPhi a)
  rw [hfun, hBset]
  exact key


end

end WeakZilberPink
