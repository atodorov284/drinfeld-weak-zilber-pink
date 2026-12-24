# Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

This repository contains the preprint *Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld
Modules* by A. Todorov. The current version is included as
[`manuscript/uniform-ax-schanuel-weak-zilber-pink-drinfeld-modules.pdf`](manuscript/uniform-ax-schanuel-weak-zilber-pink-drinfeld-modules.pdf).
A Lean 4 formalization of the main theorems is in progress and will be added to this
repository.

## Abstract

Let $q$ be a prime power, let $\mathbb{F}_q$ be the finite field with $q$ elements and let
$k = \mathbb{F}_q(\theta)$. We prove the weak Zilber-Pink conjecture for products of Drinfeld
$\mathbb{F}_q[T]$-modules of generic characteristic and arbitrary ranks defined over the
algebraic closure of $k$. For every algebraic family of subvarieties of such a product, the
intersections with translates of special subgroups whose dimension is larger than expected come
from finitely many special subgroups. The special subgroups are the connected algebraic
subgroups whose preimage under the exponential map is algebraic near the origin. Every
sub-module is special, but not conversely. We deduce this from a uniform Ax-Schanuel theorem
for the exponential map, which holds over every algebraically closed field containing $k$. We
also prove Ax-Schanuel and Ax-Lindemann theorems for these products, and we show that every
curve that is invariant under a nonconstant element of $\mathbb{F}_q[T]$ is a torsion translate
of a special subgroup. Since derivations do not detect $p$-th powers, the methods of
characteristic zero do not apply directly, and we instead use ultraproducts of fields with
Hasse-Schmidt derivations. The only transcendence input is an Ax-Schanuel theorem for Drinfeld
modules in formal families.

## Main results

Let $G$ be a product of Drinfeld $\mathbb{F}_q[T]$-modules of generic characteristic and
arbitrary ranks with coefficients in the algebraic closure $\bar k$ of $k$, and let $e_G$ be its
exponential.

- **Theorem A (uniform Ax-Schanuel).** For every algebraic family of subvarieties of
  $\mathrm{Lie}\thinspace G \times G$, one finite list of subspaces of the Lie algebra accounts for all intersections
  of the members of the family with the graph of $e_G$ whose dimension is larger than expected,
  over every algebraically closed field containing $\bar k$.
- **Theorem B (weak Zilber-Pink).** In an algebraic family of subvarieties of $G$, the atypical
  components of the intersections with translates of special subgroups lie in translates of
  finitely many proper special subgroups.
- **Theorem C (Ax-Schanuel and Ax-Lindemann).** The Ax-Schanuel inequality for $e_G$ in formal
  families, and the Ax-Lindemann theorem: the image under $e_G$ of a maximal algebraic
  subvariety of the Lie algebra that $e_G$ maps into an algebraic subvariety is a translate of a
  special subgroup.
- **Theorem D (invariant curves).** Every irreducible curve in $G$ that is invariant under a
  nonconstant element of $\mathbb{F}_q[T]$ is a torsion translate of a special subgroup.
- **Theorem E.** The hypothesis of generic characteristic is necessary: weak Zilber-Pink fails
  in special characteristic, already for sub-modules.

The input to Theorem C is Theorem 1 of Todorov,
*A Unified Schanuel Inequality for Drinfeld Modules*, Hexagon preprint
[hexagon:2612.05993](https://hexagonmath.org/2612.05993) (2026).

## Citation and license

The contents of this repository are released under the Apache License 2.0 (see
[`LICENSE`](LICENSE)). Citation metadata is in [`CITATION.cff`](CITATION.cff).
