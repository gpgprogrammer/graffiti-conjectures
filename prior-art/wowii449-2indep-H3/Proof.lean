import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 449

Let `G` be a connected graph on `n > 3` vertices. Then
`α₂(G) ≤ |V ∖ H₃| + ⌈(|E(G[H₃])| − 1)/2⌉`, where `H₃` is the set of vertices of degree at least 3.

We prove it for every finite simple graph. `E(G[S])` is formalised as the edge set of the
spanning subgraph `inducedOn G S` whose edges are the edges of `G` with both ends in `S`.
-/

open Finset

namespace WoWII449

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is 2-independent: every vertex of `I` has at most one neighbour in `I`. -/
def IsTwoIndependent (I : Finset V) : Prop :=
  ∀ v ∈ I, (G.neighborFinset v ∩ I).card ≤ 1

/-- The 2-independence number `α₂(G)`. -/
noncomputable def alpha2 : ℕ := sSup {k | ∃ I : Finset V, IsTwoIndependent G I ∧ I.card = k}

/-- `H₃`: the vertices of degree at least three. -/
def H3 : Finset V := univ.filter (fun v => 3 ≤ G.degree v)

/-- The edges of `G` with both ends in `S` (the edges of the induced subgraph `G[S]`),
as a graph on `V`. -/
def inducedOn (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

instance (S : Finset V) : DecidableRel (inducedOn G S).Adj := fun a b => by
  unfold inducedOn; infer_instance

/-- Key counting bound: `2|I| ≤ 2|V ∖ H₃| + |E(G[H₃])|` for every 2-independent `I`. -/
theorem two_mul_card_le (I : Finset V) (hI : IsTwoIndependent G I) :
    2 * I.card ≤ 2 * (univ \ H3 G).card + (inducedOn G (H3 G)).edgeFinset.card := by
  classical
  set H := H3 G
  set L := univ \ H
  set X := I ∩ H
  have memH : ∀ v, v ∈ H ↔ 3 ≤ G.degree v := fun v => by simp [H, H3]
  -- pairs (x, y) with x ∈ X, y ∉ I adjacent, split by whether y ∈ H
  set P1 := (X ×ˢ (L \ I)).filter (fun p => G.Adj p.1 p.2)
  set P2 := (X ×ˢ (H \ I)).filter (fun p => G.Adj p.1 p.2)
  -- each x ∈ X has at least two neighbours outside I
  have hx2 : ∀ x ∈ X, 2 ≤ (G.neighborFinset x \ I).card := by
    intro x hx
    have hxI := (mem_inter.1 hx).1
    have hdeg : 3 ≤ (G.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (memH x).1 (mem_inter.1 hx).2
    have h1 := hI x hxI
    have := card_sdiff_add_card_inter (G.neighborFinset x) I
    omega
  -- 2|X| ≤ |P1| + |P2|
  have hsplit : 2 * X.card ≤ P1.card + P2.card := by
    have hfib : ∀ x ∈ X, (G.neighborFinset x \ I).card ≤
        (P1.filter (fun p => p.1 = x)).card + (P2.filter (fun p => p.1 = x)).card := by
      intro x hx
      have hsub : G.neighborFinset x \ I ⊆
          (P1.filter (fun p => p.1 = x)).image Prod.snd ∪ (P2.filter (fun p => p.1 = x)).image Prod.snd := by
        intro y hy
        simp only [mem_sdiff, SimpleGraph.mem_neighborFinset] at hy
        simp only [mem_union, mem_image, mem_filter, P1, P2, mem_product, mem_sdiff, Prod.exists]
        by_cases hyH : y ∈ H
        · right; exact ⟨x, y, ⟨⟨⟨hx, hyH, hy.2⟩, hy.1⟩, rfl⟩, rfl⟩
        · left; exact ⟨x, y, ⟨⟨⟨hx, by simp [L, hyH], hy.2⟩, hy.1⟩, rfl⟩, rfl⟩
      calc (G.neighborFinset x \ I).card ≤ _ := card_le_card hsub
        _ ≤ _ := card_union_le _ _
        _ ≤ _ := add_le_add card_image_le card_image_le
    have e1 : P1.card = ∑ x ∈ X, (P1.filter (fun p => p.1 = x)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)
    have e2 : P2.card = ∑ x ∈ X, (P2.filter (fun p => p.1 = x)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)
    rw [e1, e2, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun x hx => (hx2 x hx).trans (hfib x hx))
  -- |P1| ≤ 2 |L ∖ I|
  have hP1 : P1.card ≤ 2 * (L \ I).card := by
    have e : P1.card = ∑ y ∈ L \ I, (P1.filter (fun p => p.2 = y)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (mem_product.1 (mem_filter.1 hp).1).2)
    rw [e, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    have hyL : y ∉ H := by simpa [L] using (mem_sdiff.1 hy).1
    have hdeg : G.degree y ≤ 2 := by have := (memH y).not.1 hyL; omega
    have hsub : (P1.filter (fun p => p.2 = y)).image Prod.fst ⊆ G.neighborFinset y := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      have hadj := (mem_filter.1 (mem_filter.1 hp).1).2
      have hpy := (mem_filter.1 hp).2
      rw [← hpy]
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 hadj.symm
    have hinj : Set.InjOn Prod.fst ((P1.filter (fun p => p.2 = y)) : Set (V × V)) := by
      intro p hp q hq hpq
      rw [Finset.mem_coe, mem_filter] at hp hq
      exact Prod.ext hpq (hp.2.trans hq.2.symm)
    rw [← card_image_of_injOn hinj]
    calc _ ≤ (G.neighborFinset y).card := card_le_card hsub
      _ = G.degree y := G.card_neighborFinset_eq_degree y
      _ ≤ 2 := hdeg
  -- |P2| ≤ |E(G[H])|
  have hP2 : P2.card ≤ (inducedOn G H).edgeFinset.card := by
    have hmaps : ∀ p ∈ P2, s(p.1, p.2) ∈ (inducedOn G H).edgeFinset := by
      intro p hp
      simp only [P2, mem_filter, mem_product, mem_sdiff, X, mem_inter] at hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hp.2, hp.1.1.2, hp.1.2.1⟩
    apply card_le_card_of_injOn (fun p => s(p.1, p.2)) (fun p hp => hmaps p hp)
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    simp only [P2, mem_filter, mem_product, mem_sdiff, X, mem_inter] at hp hq
    simp only [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · -- p.1 = q.2 is impossible: p.1 ∈ I but q.2 ∉ I
      exact absurd (h1 ▸ hp.1.1.1) hq.1.2.2
  -- assemble
  have hI_split : I.card = (I \ H).card + X.card := (card_sdiff_add_card_inter I H).symm
  have hIL : (I \ H) = I ∩ L := by ext v; simp [L]
  have hL_split : L.card = (L \ I).card + (L ∩ I).card := (card_sdiff_add_card_inter L I).symm
  have hcomm : (I ∩ L).card = (L ∩ I).card := by rw [inter_comm]
  rw [hIL] at hI_split
  omega

/-- **WoW II 449** (no connectivity or order hypothesis is needed). -/
theorem wowii449 :
    (alpha2 G : ℤ) ≤ ((univ \ H3 G).card : ℤ) +
      ⌈(((inducedOn G (H3 G)).edgeFinset.card : ℚ) - 1) / 2⌉ := by
  set e := (inducedOn G (H3 G)).edgeFinset.card
  set l := (univ \ H3 G).card
  have hceil : ((e / 2 : ℕ) : ℤ) ≤ ⌈((e : ℚ) - 1) / 2⌉ := by
    apply Int.le_ceil_iff.mpr
    have h2 : (2 : ℚ) * ((e / 2 : ℕ) : ℚ) ≤ e := by exact_mod_cast Nat.mul_div_le e 2
    rw [Int.cast_natCast]
    linarith
  have hα : alpha2 G ≤ l + e / 2 := by
    apply csSup_le
    · exact ⟨0, ∅, fun v hv => by simp at hv, rfl⟩
    · rintro k ⟨I, hI, rfl⟩
      have := two_mul_card_le G I hI
      omega
  have : (alpha2 G : ℤ) ≤ (l : ℤ) + ((e / 2 : ℕ) : ℤ) := by exact_mod_cast hα
  linarith


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII449.wowii449`. -/
def spec : Prop :=
  (alpha2 G : ℤ) ≤ ((univ \ H3 G).card : ℤ) +
      ⌈(((inducedOn G (H3 G)).edgeFinset.card : ℚ) - 1) / 2⌉

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec G := by
  unfold spec
  exact wowii449 G

end WoWII449
#print axioms WoWII449.wowii449

#print axioms WoWII449.result
