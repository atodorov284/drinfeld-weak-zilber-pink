module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
set_option warningAsError false

/-!
# Completeness of `S[g]` for an integral element `g`

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, proof of `lem:ultra`(b),
route R3.6 of `goals/weak-zilber-pink/INFRA.md`: instead of the integral closure `S'` (Nagata),
use the finite `S`-algebra `S[g] ⊆ K`, where `g^{p^e} = u ∈ 𝔪_S`. If `S` is finite over an
`I`-adically complete Noetherian ring `R` (for a formal family, `R = C⟦X⟧`, `I = (X)`), then
`S[g]` is `I`-adically complete by Tau Ceti `IsAdicComplete.of_finite`
(`TauCeti/RingTheory/AdicCompletion/Finite.lean:75`). That Tau Ceti module is not built in the
lab's pinned copy (`/Users/atodrv/dev/tauceti-v4.36.0`), so this file only provides the
finiteness input `finite_adjoin_of_isIntegral`; the completeness step is one line once the module
is available:
`haveI := finite_adjoin_of_isIntegral (R := R) g hg; exact IsAdicComplete.of_finite I _`.
-/

@[expose] public section

set_option autoImplicit false

namespace WeakZilberPink

/-- `S[g]` is a finite `R`-module when `S` is finite over `R` and `g` is integral over `S`. -/
theorem finite_adjoin_of_isIntegral {R S L : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [CommRing L] [Algebra R L] [Algebra S L] [IsScalarTower R S L] (g : L)
    (hg : IsIntegral S g) : Module.Finite R (Algebra.adjoin S {g}) := by
  haveI : Module.Finite S (Algebra.adjoin S {g}) :=
    Module.Finite.iff_fg.2 hg.fg_adjoin_singleton
  exact Module.Finite.trans S _

/-- A root of `X^m - s` is integral. -/
theorem isIntegral_of_pow_eq {S L : Type*} [CommRing S] [CommRing L] [Algebra S L] (g : L) {m : ℕ}
    (hm : 0 < m) (s : S) (hs : g ^ m = algebraMap S L s) : IsIntegral S g := by
  refine ⟨Polynomial.X ^ m - Polynomial.C s, Polynomial.monic_X_pow_sub_C s hm.ne', ?_⟩
  simp [hs]

end WeakZilberPink
