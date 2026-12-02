/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 271 (p. 78,
  "Conjectures for arbitrary graphs (246:274)"):
    "(mean Gravity)(mean distance) <= sum of degrees."
  Gravity(u,v) = deg(u) deg(v) / ((n - 1) dist(u,v))   (WoW p. 84), for distinct u, v.
  WoW p. 84 (#348): the gravity matrix has entry 0 on the diagonal (and between components),
  and deg(u) deg(v) / ((n-1) d(u,v)) otherwise.
  G connected. "Mean" is ambiguous: over the n(n-1) ordered pairs of distinct vertices, or over
  all n^2 matrix entries. `wow271` uses the first; `wow271_any_normalisation` covers every
  denominator >= n(n-1), so both readings (and mixed ones) are included. The n(n-1) reading in `spec`
  gives the largest left-hand side, i.e. the strongest statement.
  n >= 2: for one vertex the means are averages over an empty set (undefined in the source).
-/
import Mathlib

open Finset

namespace WoW271

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Gravity of a pair of vertices (WoW p. 84). -/
noncomputable def gravity (u v : V) : ℚ :=
  ((G.degree u : ℚ) * (G.degree v : ℚ)) / (((Fintype.card V : ℚ) - 1) * (G.dist u v : ℚ))

/-- Mean gravity over ordered pairs of distinct vertices. -/
noncomputable def meanGravity : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

/-- Mean distance over ordered pairs of distinct vertices. -/
noncomputable def meanDistance : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

omit [DecidableRel G.Adj] in
lemma dist_le_card_sub_one (hG : G.Connected) (u v : V) :
    G.dist u v ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have := (p.isPath_of_length_eq_dist hp).length_lt
  omega

/-- **WoW 271.** -/
theorem wow271 (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    meanGravity G * meanDistance G ≤ ∑ v, (G.degree v : ℚ) := by
  set n : ℚ := (Fintype.card V : ℚ) with hn_def
  have hn2 : (2 : ℚ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hn1 : (0 : ℚ) < n - 1 := by linarith
  have hnpos : (0 : ℚ) < n := by linarith
  have hN : (0 : ℚ) < n * (n - 1) := by positivity
  set S : ℚ := ∑ v, (G.degree v : ℚ) with hS
  have hS0 : 0 ≤ S := by positivity
  -- each degree ≤ n - 1, so S ≤ n (n - 1)
  have hdeg : ∀ v, (G.degree v : ℚ) ≤ n - 1 := by
    intro v
    have h1 : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    have : ((G.degree v : ℕ) : ℚ) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega)
    rw [Nat.cast_sub (by omega)] at this; simpa using this
  have hSle : S ≤ n * (n - 1) := by
    calc S ≤ ∑ _v : V, (n - 1) := sum_le_sum (fun v _ => hdeg v)
      _ = n * (n - 1) := by simp [hn_def]; ring
  -- off-diagonal card
  have hcard : (((univ : Finset V).offDiag.card : ℕ) : ℚ) = n * (n - 1) := by
    rw [Finset.offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _), hn_def]
    push_cast; ring
  -- gravity bound
  have hgrav : ∀ p ∈ (univ : Finset V).offDiag,
      gravity G p.1 p.2 ≤ ((G.degree p.1 : ℚ) * (G.degree p.2 : ℚ)) / (n - 1) := by
    intro p hp
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.1 hp
    have hd : (1 : ℚ) ≤ (G.dist p.1 p.2 : ℚ) := by
      exact_mod_cast hG.pos_dist_of_ne hne
    unfold gravity
    apply div_le_div_of_nonneg_left (by positivity) hn1
    nlinarith
  have hsumgrav : (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) ≤ S * S / (n - 1) := by
    calc (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2)
        ≤ ∑ p ∈ (univ : Finset V).offDiag, ((G.degree p.1 : ℚ) * (G.degree p.2 : ℚ)) / (n - 1) :=
          sum_le_sum hgrav
      _ ≤ ∑ p ∈ (univ : Finset V) ×ˢ (univ : Finset V),
            ((G.degree p.1 : ℚ) * (G.degree p.2 : ℚ)) / (n - 1) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp; exact (Finset.mem_offDiag.1 hp).1 |> fun h => by simp
          · intros; positivity
      _ = S * S / (n - 1) := by
          rw [← Finset.sum_div, Finset.sum_product, hS, Finset.sum_mul_sum]
  have hsumdist : (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) ≤ (n * (n - 1)) * (n - 1) := by
    calc (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ))
        ≤ ∑ _p ∈ (univ : Finset V).offDiag, (n - 1) := by
          apply sum_le_sum; intro p _
          have h := dist_le_card_sub_one G hG p.1 p.2
          have : ((G.dist p.1 p.2 : ℕ) : ℚ) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by exact_mod_cast h
          rw [Nat.cast_sub (by omega)] at this; simpa using this
      _ = (n * (n - 1)) * (n - 1) := by rw [sum_const, nsmul_eq_mul, hcard]
  have hMG : meanGravity G ≤ S * S / (n - 1) / (n * (n - 1)) :=
    div_le_div_of_nonneg_right hsumgrav hN.le
  have hMD : meanDistance G ≤ n - 1 := by
    unfold meanDistance
    rw [div_le_iff₀ hN]; nlinarith
  have hMG0 : 0 ≤ meanGravity G := by
    unfold meanGravity; apply div_nonneg _ hN.le
    apply sum_nonneg; intro p _; unfold gravity; positivity
  have hMD0 : 0 ≤ meanDistance G := by
    unfold meanDistance; apply div_nonneg _ hN.le; positivity
  calc meanGravity G * meanDistance G
      ≤ (S * S / (n - 1) / (n * (n - 1))) * (n - 1) :=
        mul_le_mul hMG hMD hMD0 (by positivity)
    _ = S * (S / (n * (n - 1))) := by field_simp
    _ ≤ S * 1 := by
        apply mul_le_mul_of_nonneg_left _ hS0
        rw [div_le_one hN]; exact hSle
    _ = S := mul_one S

/-- WoW 271 under every averaging convention: any denominators `a, b ≥ n(n-1)` (e.g. `n^2`). -/
theorem wow271_any_normalisation (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (a b : ℚ)
    (ha : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ≤ a)
    (hb : (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ≤ b) :
    ((∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) / a) *
      ((∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) / b)
      ≤ ∑ v, (G.degree v : ℚ) := by
  have hn2 : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
  have hN : (0 : ℚ) < (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by nlinarith
  have hg0 : 0 ≤ ∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2 := by
    apply sum_nonneg; intro p _; unfold gravity
    have : (0 : ℚ) ≤ (Fintype.card V : ℚ) - 1 := by linarith
    positivity
  have hd0 : 0 ≤ ∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ) := by positivity
  have h1 : (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) / a ≤ meanGravity G := by
    unfold meanGravity; exact div_le_div_of_nonneg_left hg0 hN ha
  have h2 : (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) / b ≤ meanDistance G := by
    unfold meanDistance; exact div_le_div_of_nonneg_left hd0 hN hb
  have h0 : 0 ≤ (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) / b :=
    div_nonneg hd0 (by linarith)
  have hmg : 0 ≤ meanGravity G := by unfold meanGravity; exact div_nonneg hg0 hN.le
  calc _ ≤ meanGravity G * meanDistance G := mul_le_mul h1 h2 h0 hmg
    _ ≤ _ := wow271 G hG hn


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW271.wow271`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (hn : 2 ≤ Fintype.card V),
    meanGravity G * meanDistance G ≤ ∑ v, (G.degree v : ℚ)

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wow271
  all_goals assumption

end WoW271
#print axioms WoW271.wow271
#print axioms WoW271.wow271_any_normalisation

#print axioms WoW271.result
