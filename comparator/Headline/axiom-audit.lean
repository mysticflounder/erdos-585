import Headline.Solution

/-
Axioms of every theorem listed in `config.json`. Each report must be a subset of
{propext, Classical.choice, Quot.sound}.

Run: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.existsUnique_isRoot
#print axioms Headline.erdos_585
#print axioms Headline.erdos_585_numeric
