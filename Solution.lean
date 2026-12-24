module

public import DrinfeldWeakZilberPink

@[expose] public section

/-!
# Solution

Imports the full development, which proves the theorems listed in `comparator.json`: the uniform
Ax-Schanuel theorem (Theorem A), weak CIT and the finiteness of weakly optimal closures
(Theorem B), the Ax-Schanuel and Ax-Lindemann theorems (Theorem C), invariant curves
(Theorem D), the counterexample in special characteristic (Theorem E), and supporting statements.
Comparator checks that these are exactly the statements in `Challenge.lean` and that they use
only the permitted axioms.
-/
