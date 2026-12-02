/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 854 (fullerene section):
    "The average distance of a fullerene is not more than the number of vertices in a mean interval.
     Intervals are defined in 772."
  WoW 772: the interval [u,v] is the set of all vertices x with d(u,x) + d(x,v) = d(u,v).

  We prove the statement for EVERY finite connected graph (fullerenes included), pairwise:
  d(u,v) + 1 ≤ |[u,v]|. Hence any average of distances is at most the same average of interval
  sizes (minus one), under every averaging convention.
  This is deliberately STRONGER than the published statement in three ways: all connected graphs
  (fullerenes are a special case), every nonempty set of pairs (any averaging convention), and an extra
  margin of 1. The fullerene statement is the special case P = all pairs, G a fullerene.
-/
import Mathlib

open Finset

namespace WoW854

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The interval `[u,v]` (WoW 772). -/
noncomputable def interval (u v : V) : Finset V :=
  (univ : Finset V).filter (fun x => G.dist u x + G.dist x v = G.dist u v)

omit [DecidableEq V] in
/-- Every vertex of a shortest `u`–`v` walk lies in the interval `[u,v]`. -/
lemma getVert_mem_interval (hG : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (i : ℕ) (hi : i ≤ p.length) :
    p.getVert i ∈ interval G u v := by
  classical
  simp only [interval, mem_filter, mem_univ, true_and]
  have h1 : G.dist u (p.getVert i) ≤ i := by
    have := SimpleGraph.dist_le (p.take i)
    rw [SimpleGraph.Walk.take_length] at this; omega
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := by
    have := SimpleGraph.dist_le (p.drop i)
    rwa [SimpleGraph.Walk.drop_length] at this
  have h3 : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v := hG.dist_triangle
  omega

/-- Pairwise form: `d(u,v) + 1 ≤ |[u,v]|` for every pair of vertices of a connected graph. -/
theorem dist_add_one_le_card_interval (hG : G.Connected) (u v : V) :
    G.dist u v + 1 ≤ (interval G u v).card := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hpath := p.isPath_of_length_eq_dist hp
  have hinj : Set.InjOn p.getVert (Set.Iic p.length) := hpath.getVert_injOn
  have hsub : (range (p.length + 1)).image p.getVert ⊆ interval G u v := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact getVert_mem_interval G hG p hp i (by have := mem_range.1 hi; omega)
  have hcard : ((range (p.length + 1)).image p.getVert).card = p.length + 1 := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    exact hinj (Set.mem_Iic.2 (by have := mem_range.1 hi; omega))
      (Set.mem_Iic.2 (by have := mem_range.1 hj; omega)) h
  have := card_le_card hsub
  omega

/-- **WoW 854** (for all connected graphs, hence for fullerenes): the average distance over any
set `P` of vertex pairs is at most the average interval size over `P` (in fact at most that
average minus one). Taking `P = offDiag` gives the usual average distance; `P = univ` gives the
mean over all `n²` ordered pairs. -/
theorem wow854 (hG : G.Connected) (P : Finset (V × V)) (hP : P.Nonempty) :
    (∑ p ∈ P, (G.dist p.1 p.2 : ℚ)) / P.card ≤
      (∑ p ∈ P, ((interval G p.1 p.2).card : ℚ)) / P.card - 1 := by
  have hc : (0 : ℚ) < P.card := by exact_mod_cast hP.card_pos
  rw [div_sub_one hc.ne', div_le_div_iff_of_pos_right hc]
  have key : ∀ p ∈ P, (G.dist p.1 p.2 : ℚ) + 1 ≤ ((interval G p.1 p.2).card : ℚ) := by
    intro p _; exact_mod_cast dist_add_one_le_card_interval G hG p.1 p.2
  calc (∑ p ∈ P, (G.dist p.1 p.2 : ℚ))
      = (∑ p ∈ P, ((G.dist p.1 p.2 : ℚ) + 1)) - P.card := by
        rw [sum_add_distrib]; simp
    _ ≤ (∑ p ∈ P, ((interval G p.1 p.2).card : ℚ)) - P.card := by
        linarith [sum_le_sum key]

omit [DecidableEq V] in
lemma dist_le_card_sub_one (hG : G.Connected) (u v : V) : G.dist u v ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have := (p.isPath_of_length_eq_dist hp).length_lt
  omega

/-- Mixed convention: average distance over the `n(n-1)` distinct ordered pairs is at most the mean
interval size over all `n²` ordered pairs. -/
theorem wow854_mixed (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) /
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) ≤
      (∑ p ∈ (univ : Finset (V × V)), ((interval G p.1 p.2).card : ℚ)) /
        ((Fintype.card V : ℚ) * (Fintype.card V : ℚ)) := by
  set n : ℚ := (Fintype.card V : ℚ) with hn_def
  have hn2 : (2 : ℚ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hA : 0 < n * (n - 1) := by nlinarith
  have hB : 0 < n * n := by nlinarith
  set S := ∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ) with hS
  -- sum of distances over all pairs equals S (diagonal distances are 0)
  have hdiag : ∑ p ∈ (univ : Finset (V × V)), (G.dist p.1 p.2 : ℚ) = S := by
    rw [hS, ← Finset.sum_subset (Finset.subset_univ _)]
    intro p _ hp
    have : p.1 = p.2 := by
      by_contra h; exact hp (Finset.mem_offDiag.2 ⟨mem_univ _, mem_univ _, h⟩)
    simp [this]
  have hI : S + n * n ≤ ∑ p ∈ (univ : Finset (V × V)), ((interval G p.1 p.2).card : ℚ) := by
    have key : ∀ p ∈ (univ : Finset (V × V)),
        (G.dist p.1 p.2 : ℚ) + 1 ≤ ((interval G p.1 p.2).card : ℚ) := by
      intro p _; exact_mod_cast dist_add_one_le_card_interval G hG p.1 p.2
    have := sum_le_sum key
    rw [sum_add_distrib, hdiag] at this
    simpa [hn_def, Finset.card_univ, Fintype.card_prod] using this
  have hSle : S ≤ n * (n - 1) * (n - 1) := by
    have hcard : (((univ : Finset V).offDiag.card : ℕ) : ℚ) = n * (n - 1) := by
      rw [Finset.offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _), hn_def]
      push_cast; ring
    calc S ≤ ∑ _p ∈ (univ : Finset V).offDiag, (n - 1) := by
          apply sum_le_sum; intro p _
          have h := dist_le_card_sub_one G hG p.1 p.2
          have : ((G.dist p.1 p.2 : ℕ) : ℚ) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by exact_mod_cast h
          rw [Nat.cast_sub (by omega)] at this; simpa [hn_def] using this
      _ = n * (n - 1) * (n - 1) := by rw [sum_const, nsmul_eq_mul, hcard]
  rw [div_le_div_iff₀ hA hB]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  nlinarith [hI, hSle, mul_le_mul_of_nonneg_left hI (le_of_lt hA)]


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW854.wow854`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (P : Finset (V × V)) (hP : P.Nonempty),
    (∑ p ∈ P, (G.dist p.1 p.2 : ℚ)) / P.card ≤
      (∑ p ∈ P, ((interval G p.1 p.2).card : ℚ)) / P.card - 1

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wow854
  all_goals assumption

end WoW854
#print axioms WoW854.dist_add_one_le_card_interval
#print axioms WoW854.wow854
#print axioms WoW854.wow854_mixed

#print axioms WoW854.result
