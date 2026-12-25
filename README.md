# Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000061.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000061&version=1)

This repository contains the preprint *Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld
Modules* by A. Todorov, Hexagon preprint
[hexagon:2612.07175](https://hexagonmath.org/2612.07175) (2026), included as
[`manuscript/uniform-ax-schanuel-weak-zilber-pink-drinfeld-modules.pdf`](manuscript/uniform-ax-schanuel-weak-zilber-pink-drinfeld-modules.pdf),
and a formalization in the Lean 4 proof assistant with the Mathlib library. The main theorems,
Theorems A to E, and the other results listed under [Lean statements](#lean-statements) are
formalized, with no `sorry` and only the standard axioms. The statements that rest on the Ax-Schanuel theorem of the
earlier preprint use Pink's open image theorem and the Tate conjecture for Drinfeld modules as
hypotheses (see [Hypotheses](#hypotheses)).

> **Status.** The formalization is registered in Palomar as
> [entry PALOMAR-2026-12-25-000061, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000061&version=1).

## Abstract

Let $`q`$ be a prime power, let $`\mathbb{F}_q`$ be the finite field with $`q`$ elements and let
$`k = \mathbb{F}_q(\theta)`$. We prove an analogue of the weak Zilber-Pink conjecture for
products of Drinfeld $`\mathbb{F}_q[T]`$-modules of generic characteristic and arbitrary ranks
defined over the algebraic closure of $`k`$. It follows from a uniform Ax-Schanuel theorem for
the exponential map of such a product, which holds over every algebraically closed field
containing $`k`$. We also prove Ax-Schanuel and Ax-Lindemann theorems for these products, and we
show that every curve in such a product that is invariant under a nonconstant element of
$`\mathbb{F}_q[T]`$ is a torsion translate of a one-dimensional sub-module. In place of the
differential fields used in characteristic zero, the proofs use ultraproducts of fields with
Hasse-Schmidt derivations. The only transcendence input is an Ax-Schanuel theorem for Drinfeld
modules in formal families.

## Main results

Let $`\phi_1, \ldots, \phi_n`$ be Drinfeld $`\mathbb{F}_q[T]`$-modules of generic characteristic
and arbitrary ranks with coefficients in the algebraic closure $`\bar k`$ of $`k`$, let $`G`$ be
their product, the additive group $`\mathbb{G}_a^n`$ with the action
$`\Phi_a = (\phi_{1,a}, \ldots, \phi_{n,a})`$, and let $`e_G`$ be its exponential. Each
$`\phi_i`$ is related by an isogeny and a purely inseparable map to a normalized module, and the
normalized modules fall into isogeny classes with endomorphism fields $`E_\lambda`$. This gives a
homomorphism $`\pi : G \to G^\natural`$ with finite kernel and an additive polynomial map
$`\nu`$ of the Lie algebra with $`\pi \circ e_G = e_{G^\natural} \circ \nu`$. For a subspace
$`L`$ of $`\mathrm{Lie}\thinspace G^\natural`$ cut out, class by class, by linear forms over the
fields $`E_\lambda`$ (an $`E`$-rational subspace), the special subgroup $`H_L`$ is the identity
component of $`\pi^{-1}(e_{G^\natural}(L))`$. A weakly special subvariety is a translate of a
special subgroup. A formal family over an algebraically closed field $`C \supseteq \bar k`$ is a
complete local domain $`S`$ over $`C`$ with generators $`x_1, \ldots, x_n`$ of its maximal ideal,
and its dimension $`h`$ is the Krull dimension of $`S`$.

- **Theorem A (uniform Ax-Schanuel, Theorems 5.1 and 5.2).** For an algebraic family $`(W_c)`$
  of subvarieties of $`\mathbb{A}^n \times \mathbb{A}^n`$ over $`\bar k`$ there is a finite set
  $`\mathcal{L}`$ of $`E`$-rational subspaces such that, for every algebraically closed
  $`C \supseteq \bar k`$ and every formal family $`(S, x)`$ of dimension $`h`$ over $`C`$ with
  $`(a + x, b + e_G(x))`$ on a fibre $`W_c`$, there is $`L \in \mathcal{L}`$ with
  $`\nu(x) \in L \otimes \mathrm{Frac}\thinspace S`$ and $`h + \dim L \leq \dim W_c`$.
- **Theorem B (weak Zilber-Pink, Theorems 6.1 and 6.4).** For an algebraic family $`(U_p)`$ of
  irreducible subvarieties of $`G`$, (a) there is a finite set of proper special subgroups such
  that every atypical component of an intersection $`U_p \cap (\gamma + J)`$ with a weakly
  special subvariety lies in a translate of one of them, of the right codimension, and is typical
  there, and (b) the special closures of the weakly optimal subvarieties of the $`U_p`$ form a finite
  set. Consequently the anomalous locus of a subvariety is Zariski closed (Corollary 6.5).
- **Theorem C (Ax-Schanuel and Ax-Lindemann, Theorems 4.1 to 4.3 and Proposition 4.5).** For a
  formal family $`(S, x)`$ of dimension $`h`$,
  $`\mathrm{trdeg}_C\thinspace C(x, e_G(x)) \geq h + \dim L_x`$, where $`L_x`$ is the smallest
  $`E`$-rational subspace with $`\nu(x) \in L_x \otimes \mathrm{Frac}\thinspace S`$, and the
  analogous bound holds for rigid analytic subvarieties over $`\mathbb{C}_\infty`$. The image
  under $`e_G`$ of a maximal algebraic subvariety of $`\mathrm{Lie}\thinspace G`$ that $`e_G`$
  maps into an algebraic subvariety $`V`$ is weakly special. The special subgroups are exactly the
  sub-$`\Phi`$-modules if and only if any two factors with isogenous normalizations are isogenous.
- **Theorem D (invariant curves, Theorem 7.7).** If $`a \in \mathbb{F}_q[T]`$ is nonconstant and
  $`V \subset G`$ is an irreducible curve with $`\Phi_a(V) \subseteq V`$, then $`V = x_0 + B`$
  with $`\Phi_a(x_0) = x_0`$, $`x_0`$ defined over $`\bar k`$, and $`B`$ a one-dimensional
  sub-$`\Phi`$-module.
- **Theorem E (Proposition 7.4).** For the Drinfeld module $`\psi`$ of special characteristic
  with $`\psi_T(Z) = Z^q`$, the conclusion of Theorem B(a) fails for $`\psi^4`$ with the connected
  sub-modules as special subgroups, already for the surface $`V \times V`$, where $`V`$ is the
  hyperbola $`xy = 1`$.

The transcendence input is Theorem 1(a) in setting (F) of Todorov,
*A Unified Schanuel Inequality for Drinfeld Modules*, Hexagon preprint
[hexagon:2612.05993](https://hexagonmath.org/2612.05993) (2026), formalized in
[unified-drinfeld-schanuel](https://github.com/atodorov284/unified-drinfeld-schanuel).

## Lean statements

All statements are in [`DrinfeldWeakZilberPink/Main.lean`](DrinfeldWeakZilberPink/Main.lean),
in namespace `DrinfeldWeakZilberPink`, and use only the definitions of
[`DrinfeldWeakZilberPink/Defs.lean`](DrinfeldWeakZilberPink/Defs.lean). Their docstrings quote
the paper and explain how each statement is encoded. The statements marked with an asterisk are
among those checked by Comparator in [`Challenge.lean`](Challenge.lean).

| Result | Lean |
|---|---|
| Lemma 3.3 (structure of $`S_L`$ and $`H_L`$) | `lieSet_isConnAlgSubgroup`, `special_isConnAlgSubgroup`*, `specialSet_subset_iff`, `subspace_interL_sumL`, `specialSet_inter_add`, `special_exp_image`*, `exp_preimage_special` |
| Special subgroups are defined over $`\bar k`$ (after Definition 3.2) | `specialIdeal_baseChange` |
| Lemma 3.4 (formal criterion) | `formal_criterion` |
| Corollary 3.5 (special closure) | `special_closure`*, `weaklySpecial_closure`* |
| Theorem 4.1 (formal Ax-Schanuel, Theorem C) | `formalAS`*, `formalAS_variety` |
| Theorem 4.2 (analytic Ax-Schanuel) | `analyticAS`* |
| Theorem 4.3 (Ax-Lindemann, Theorem C) | `AL`*, `AL_maximal`* |
| Proposition 4.4 (intrinsic characterization, formal part) | `intrinsic`* |
| Proposition 4.5 (sub-modules, Theorem C) | `submodule_special`, `submodule_iff_blocks`, `special_eq_submodule_iff`* |
| Theorems 5.1 and 5.2 (uniform Ax-Schanuel, Theorem A) | `UAS`*, `UASgeneral` |
| Lemma 5.5, Lemma 5.6, Theorem 5.7 (Hasse-Schmidt fields) | `HSE`, `HSformal`, `HSformal_frob`, `HSAS` |
| Proposition 5.10, Theorem 5.11 (ultraproducts) | `multiscale`, `ultraAS` |
| Theorem 6.1 (weak CIT, Theorem B(a)) | `weakCIT`* |
| Theorem 6.4 (weakly optimal closures, Theorem B(b)) | `optimal`* |
| Corollary 6.5 (anomalous locus) | `anomalous`* |
| Proposition 7.4 (special characteristic, Theorem E) | `specialchar_counterexample`* |
| Theorem 7.7 (invariant curves, Theorem D) | `invariant`*, `invariant_isogenous`, `invariant_converse` |
| Theorem 7.9 (periodic points) | `periodic` |

[`DrinfeldWeakZilberPink/Supporting.lean`](DrinfeldWeakZilberPink/Supporting.lean) shows that
every hypothesis of these statements other than `H_Pink` and `H_Tate` can be satisfied: every
finite family of Drinfeld modules over $`\mathbb{F}_q[T]`$ with coefficients in $`\bar k`$ carries
the normalization and isogeny class data of a product, products with non-isogenous factors exist,
algebraic families with irreducible fibres of every dimension exist, the module $`\chi \times C`$
of Example 3.7 has a special subgroup that is not a sub-module, the hypotheses of Theorem E can be
met, and fields with the properties of $`\mathbb{C}_\infty`$ exist. Four of these statements are
in the Challenge.

### Hypotheses

The statements that use Theorem 1(a) of the earlier preprint, among them Theorems A, B and C,
assume `H_Pink` (Pink's open image theorem for Drinfeld modules, Pink 1997, Theorem 0.2) and
`H_Tate` (the Tate conjecture for Drinfeld modules, proved by Taguchi and by Tamagawa, in the
form stated in Pink and Rütsche 2009, Theorem 1.1, for homomorphisms between two Drinfeld
modules) as hypotheses. Both are published theorems that the earlier preprint uses as such, and
they enter the Lean statements in the same form as in
[unified-drinfeld-schanuel](https://github.com/atodorov284/unified-drinfeld-schanuel). Theorems D
and E, the results of Section 3 and the Hasse-Schmidt lemmas do not use them.

## Repository layout

| Path | Contents |
|---|---|
| [`DrinfeldWeakZilberPink/Defs.lean`](DrinfeldWeakZilberPink/Defs.lean) | All definitions in the statements |
| [`DrinfeldWeakZilberPink/Main.lean`](DrinfeldWeakZilberPink/Main.lean) | The statements of the paper |
| [`DrinfeldWeakZilberPink/Supporting.lean`](DrinfeldWeakZilberPink/Supporting.lean) | The hypotheses can be satisfied |
| [`DrinfeldWeakZilberPink/Bridge.lean`](DrinfeldWeakZilberPink/Bridge.lean) | Identification of `Defs.lean` with the definitions of the development |
| [`DrinfeldWeakZilberPink/Foundations/`](DrinfeldWeakZilberPink/Foundations), [`Infra/`](DrinfeldWeakZilberPink/Infra), [`Proofs/`](DrinfeldWeakZilberPink/Proofs) | The proofs: special subgroups, Hasse-Schmidt fields, ultraproducts, the uniform theorem, weak Zilber-Pink, invariant curves |
| [`DrinfeldWeakZilberPink/Unified/`](DrinfeldWeakZilberPink/Unified) | The part of the formalization of *A Unified Schanuel Inequality for Drinfeld Modules* that the proofs use, copied from that release |
| [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json) | The statements checked by Comparator |
| [`formalization.yaml`](formalization.yaml) | Metadata for the Palomar registry |

## Verification

The toolchain (Lean v4.36.0) and dependencies (Mathlib and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti)) are pinned in
[`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).
Run from the repository root:

```bash
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

The last command prints, for each theorem of `Main.lean` and `Supporting.lean`,

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

To check that the development proves exactly the statements in `Challenge.lean`:

```bash
lake build Challenge Solution
scripts/check-challenge.sh
```

This script is a quick local stand-in for Comparator. The authoritative sandboxed
Comparator run is in the [Palomar workflow](.github/workflows/palomar.yml).

## References

- Baker, D. C. (2026). *Unlikely intersections for Drinfeld modules: André-Oort, uniform Bogomolov, and Zilber-Pink in special characteristic* [Preprint]. Zenodo. [doi:10.5281/zenodo.25553629](https://doi.org/10.5281/zenodo.25553629)
- Binyamini, G., Novikov, D., Saettone, F. M. (2026). *The Pila-Zannier strategy for Drinfeld modules and Drinfeld modular curves* [Preprint]. [arXiv:2607.19952](https://arxiv.org/abs/2607.19952)
- Daw, C., Ren, J. (2018). Applications of the hyperbolic Ax-Schanuel conjecture. *Compositio Math.* 154, 1843-1888. [doi:10.1112/S0010437X1800725X](https://doi.org/10.1112/S0010437X1800725X)
- Kirby, J. (2009). The theory of the exponential differential equations of semiabelian varieties. *Selecta Math. (N.S.)* 15, 445-486. [doi:10.1007/s00029-009-0001-7](https://doi.org/10.1007/s00029-009-0001-7)
- Pink, R. (1997). The Mumford-Tate conjecture for Drinfeld-modules. *Publ. Res. Inst. Math. Sci.* 33, 393-425.
- Pink, R., Rütsche, E. (2009). Image of the group ring of the Galois representation associated to Drinfeld modules. *J. Number Theory* 129, 866-881.
- Taguchi, Y. (1995). The Tate conjecture for $`t`$-motives. *Proc. Amer. Math. Soc.* 123, 3285-3287.
- Taguchi, Y. (1996). On $`\varphi`$-modules. *J. Number Theory* 60, 124-141.
- Tamagawa, A. (1994). The Tate conjecture for $`A`$-premotives [Preprint].
- Todorov, A. (2026a). *A Unified Schanuel Inequality for Drinfeld Modules* [Preprint]. [Hexagon 2612.05993](https://hexagonmath.org/2612.05993). Lean formalization: [doi:10.5281/zenodo.25572795](https://doi.org/10.5281/zenodo.25572795)
- Todorov, A. (2026b). *Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules* [Preprint]. [Hexagon 2612.07175](https://hexagonmath.org/2612.07175)
- Zilber, B. (2002). Exponential sums equations and the Schanuel conjecture. *J. London Math. Soc.* 65, 27-44. [doi:10.1112/S0024610701002861](https://doi.org/10.1112/S0024610701002861)

## Citation and license

Citation metadata are in [`CITATION.cff`](CITATION.cff). To cite the paper:

```bibtex
@misc{todorov2026weakzilberpink,
  author       = {Todorov, Aleksandar},
  title        = {Uniform {Ax-Schanuel} and Weak {Zilber-Pink} for {Drinfeld} Modules},
  year         = {2026},
  howpublished = {Hexagon preprint 2612.07175},
  url          = {https://hexagonmath.org/2612.07175}
}
```

The project is licensed under [Apache-2.0](LICENSE). The file
[`DrinfeldWeakZilberPink/Unified/Vendor/TauCeti/NewtonPolygonEntire.lean`](DrinfeldWeakZilberPink/Unified/Vendor/TauCeti/NewtonPolygonEntire.lean)
is copied from Tau Ceti (Apache License 2.0). AI agents wrote the Lean code under human
direction. The author reviewed the development and takes responsibility for it. The review
history and provenance are recorded in [`formalization.yaml`](formalization.yaml).
