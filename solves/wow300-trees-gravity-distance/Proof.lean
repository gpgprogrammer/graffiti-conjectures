/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 300 (p. 80, Aug 1988):
    "If G is a tree then the (mean distance)(mean gravity) <= n-1."
  Gravity(u,v) = deg(u) deg(v) / ((n - 1) dist(u,v))  (WoW p. 84, conj. 348), u ≠ v.
  Means over ordered pairs of distinct vertices; `wow300_any_normalisation` covers every
  denominator >= n(n-1) (e.g. the mean entry of the n×n gravity / distance matrices).
  The n(n-1) normalisation used in `spec` gives the largest left-hand side, i.e. the strongest reading.
  n >= 2: for the one-vertex tree both means are averages over an empty set (undefined in the source).
-/
import Mathlib

open Finset

namespace WoW300

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def gravity (u v : V) : ℚ :=
  ((G.degree u : ℚ) * (G.degree v : ℚ)) / (((Fintype.card V : ℚ) - 1) * (G.dist u v : ℚ))

noncomputable def meanGravity : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

noncomputable def meanDistance : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma dist_le_card_sub_one (hG : G.Connected) (u v : V) : G.dist u v ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have := (p.isPath_of_length_eq_dist hp).length_lt
  omega

/-- Σ_{u≠v} f(u) f(v) = (Σ f)² − Σ f². -/
lemma sum_offDiag_mul (f : V → ℚ) :
    ∑ p ∈ (univ : Finset V).offDiag, f p.1 * f p.2 = (∑ v, f v) ^ 2 - ∑ v, f v ^ 2 := by
  have h1 : ∑ p ∈ (univ : Finset V) ×ˢ (univ : Finset V), f p.1 * f p.2 = (∑ v, f v) ^ 2 := by
    rw [sum_product, sq, sum_mul_sum]
  have h2 : ∑ p ∈ (univ : Finset V).diag, f p.1 * f p.2 = ∑ v, f v ^ 2 := by
    rw [Finset.diag, sum_map]
    simp [sq, Function.diag]
  have h3 := Finset.sum_union (f := fun p : V × V => f p.1 * f p.2)
    (Finset.disjoint_diag_offDiag (s := (univ : Finset V)))
  rw [Finset.diag_union_offDiag] at h3
  linarith

/-- **WoW 300.** -/
theorem wow300 (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    meanDistance G * meanGravity G ≤ (Fintype.card V : ℚ) - 1 := by
  have hG := hT.connected
  set n : ℚ := (Fintype.card V : ℚ) with hn_def
  have hn2 : (2 : ℚ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hN : (0 : ℚ) < n * (n - 1) := by nlinarith
  set S : ℚ := ∑ v, (G.degree v : ℚ) with hS
  -- S = 2(n-1)
  have hSval : S = 2 * (n - 1) := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    have h1' : S = 2 * (G.edgeFinset.card : ℚ) := by rw [hS]; exact_mod_cast h1
    have h2' : (G.edgeFinset.card : ℚ) + 1 = n := by rw [hn_def]; exact_mod_cast h2
    rw [h1']; linarith
  -- Cauchy–Schwarz: S² ≤ n Σ d²
  have hCS : S ^ 2 ≤ n * ∑ v, (G.degree v : ℚ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => (G.degree v : ℚ))
    simpa [hS, hn_def] using this
  have hoff : ∑ p ∈ (univ : Finset V).offDiag, (G.degree p.1 : ℚ) * (G.degree p.2 : ℚ)
      ≤ S ^ 2 - S ^ 2 / n := by
    rw [sum_offDiag_mul (fun v => (G.degree v : ℚ))]
    have hn0 : 0 < n := by linarith
    have : S ^ 2 / n ≤ ∑ v, (G.degree v : ℚ) ^ 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  -- gravity ≤ d d / (n-1)
  have hn1 : (0 : ℚ) < n - 1 := by linarith
  have hgrav : ∀ p ∈ (univ : Finset V).offDiag,
      gravity G p.1 p.2 ≤ ((G.degree p.1 : ℚ) * (G.degree p.2 : ℚ)) / (n - 1) := by
    intro p hp
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.1 hp
    have hd : (1 : ℚ) ≤ (G.dist p.1 p.2 : ℚ) := by exact_mod_cast hG.pos_dist_of_ne hne
    unfold gravity
    apply div_le_div_of_nonneg_left (by positivity) hn1
    nlinarith
  have hsumgrav : (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) ≤ (S ^ 2 - S ^ 2 / n) / (n - 1) := by
    calc _ ≤ ∑ p ∈ (univ : Finset V).offDiag, ((G.degree p.1 : ℚ) * (G.degree p.2 : ℚ)) / (n - 1) :=
          sum_le_sum hgrav
      _ = (∑ p ∈ (univ : Finset V).offDiag, (G.degree p.1 : ℚ) * (G.degree p.2 : ℚ)) / (n - 1) := by
          rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right hoff hn1.le
  have hcard : (((univ : Finset V).offDiag.card : ℕ) : ℚ) = n * (n - 1) := by
    rw [Finset.offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _), hn_def]
    push_cast; ring
  have hsumdist : (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) ≤ (n * (n - 1)) * (n - 1) := by
    calc _ ≤ ∑ _p ∈ (univ : Finset V).offDiag, (n - 1) := by
          apply sum_le_sum; intro p _
          have h := dist_le_card_sub_one G hG p.1 p.2
          have : ((G.dist p.1 p.2 : ℕ) : ℚ) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by exact_mod_cast h
          rw [Nat.cast_sub (by omega)] at this; simpa [hn_def] using this
      _ = (n * (n - 1)) * (n - 1) := by rw [sum_const, nsmul_eq_mul, hcard]
  have hMD : meanDistance G ≤ n - 1 := by
    unfold meanDistance; rw [div_le_iff₀ hN]; nlinarith
  have hMG : meanGravity G ≤ (S ^ 2 - S ^ 2 / n) / (n - 1) / (n * (n - 1)) := by
    unfold meanGravity; exact div_le_div_of_nonneg_right hsumgrav hN.le
  have hMD0 : 0 ≤ meanDistance G := by unfold meanDistance; apply div_nonneg _ hN.le; positivity
  have hMG0 : 0 ≤ meanGravity G := by
    unfold meanGravity; apply div_nonneg _ hN.le
    apply sum_nonneg; intro p _; unfold gravity; positivity
  have key : (S ^ 2 - S ^ 2 / n) / (n - 1) / (n * (n - 1)) = 4 * (n - 1) / n ^ 2 := by
    rw [hSval]; field_simp; ring
  calc meanDistance G * meanGravity G
      ≤ (n - 1) * (4 * (n - 1) / n ^ 2) := by
        rw [← key]; exact mul_le_mul hMD hMG hMG0 hn1.le
    _ ≤ n - 1 := by
        have hn0 : 0 < n ^ 2 := by positivity
        have : 4 * (n - 1) / n ^ 2 ≤ 1 := by rw [div_le_one hn0]; nlinarith
        nlinarith

/-- WoW 300 under every averaging convention (denominators `a, b ≥ n(n-1)`, e.g. `n²`). -/
theorem wow300_any_normalisation (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) (a b : ℚ)
    (ha : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ≤ a)
    (hb : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ≤ b) :
    ((∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) / a) *
      ((∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) / b) ≤ (Fintype.card V : ℚ) - 1 := by
  have hn2 : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
  have hN : (0 : ℚ) < (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by nlinarith
  have hg0 : 0 ≤ ∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2 := by
    apply sum_nonneg; intro p _; unfold gravity
    have : (0 : ℚ) ≤ (Fintype.card V : ℚ) - 1 := by linarith
    positivity
  have hd0 : 0 ≤ ∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ) := by positivity
  have h1 : (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) / a ≤ meanDistance G := by
    unfold meanDistance; exact div_le_div_of_nonneg_left hd0 hN ha
  have h2 : (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) / b ≤ meanGravity G := by
    unfold meanGravity; exact div_le_div_of_nonneg_left hg0 hN hb
  have h0 : 0 ≤ (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) / b := div_nonneg hg0 (by linarith)
  have hmd : 0 ≤ meanDistance G := by unfold meanDistance; exact div_nonneg hd0 hN.le
  calc _ ≤ meanDistance G * meanGravity G := mul_le_mul h1 h2 h0 hmd
    _ ≤ _ := wow300 G hT hn


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW300.wow300`. -/
def spec : Prop :=
  ∀ (hT : G.IsTree) (hn : 2 ≤ Fintype.card V),
    meanDistance G * meanGravity G ≤ (Fintype.card V : ℚ) - 1

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wow300
  all_goals assumption

end WoW300
#print axioms WoW300.wow300
#print axioms WoW300.wow300_any_normalisation

#print axioms WoW300.result
