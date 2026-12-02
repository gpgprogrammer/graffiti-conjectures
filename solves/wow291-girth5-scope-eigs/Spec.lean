/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 291 (p. 79, girth >= 5 section):
    "If girth is >= 5 then the scope of positive eigenvalues <= size / mean gravity."
  scope = largest minus smallest positive adjacency eigenvalue; size = number of edges;
  Gravity(u,v) = deg(u) deg(v) / ((n-1) dist(u,v)) (WoW 348), mean over ordered pairs of distinct vertices.
  Girth >= 5: no 3-cycles and no 4-cycles (adjacency form).
  NO connectedness hypothesis: the theorem holds for every finite simple graph of girth >= 5. For a
  disconnected graph the gravity of a pair in different components is 0, exactly as in WoW 348
  ("0 if u and v are in different components"); Lean's dist = 0 and x / 0 = 0 give the same value.
  (WoW p. 2 restricts distance conjectures to connected graphs; this statement covers both readings.)
  Normalisation: mean gravity divides by n(n-1) (distinct pairs). The n^2 "mean matrix entry" reading
  gives a smaller mean, hence a larger right-hand side, so this statement implies that reading.
  n >= 2 only excludes K1, which has no positive eigenvalue (the statement is empty there).
-/
import Mathlib

open Matrix Finset

namespace WoW291

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
lemma adjH : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix (R := ℝ)

/-- Adjacency eigenvalues (with multiplicity). -/
noncomputable def eig : V → ℝ := (adjH G).eigenvalues

noncomputable def gravity (u v : V) : ℝ :=
  ((G.degree u : ℝ) * (G.degree v : ℝ)) / (((Fintype.card V : ℝ) - 1) * (G.dist u v : ℝ))

noncomputable def meanGravity : ℝ :=
  (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Size = number of edges. -/
def size : ℕ := G.edgeFinset.card

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW291.wow291`. -/
def spec : Prop :=
  ∀ (h2 : 2 ≤ Fintype.card V)
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (i j : V) (hi : 0 < eig G i) (hj : 0 < eig G j),
    eig G i - eig G j ≤ (size G : ℝ) / meanGravity G

end WoW291
