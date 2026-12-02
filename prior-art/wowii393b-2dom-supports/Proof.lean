import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 393b

If `G` is a connected graph on `n > 2` vertices, then
`γ₂(G) ≤ |V − N(N(P))| + |E(G[N(P)])| + |{v : |N(v) ∩ N(P)| = 1}|`, where `P` is the set of pendants.

We prove it for every finite simple graph and every vertex set `P`.
`E(G[S])` is formalised as the edge set of the spanning subgraph `inducedOn G S` whose edges are
exactly the edges of `G` with both ends in `S`.
-/

open Finset

namespace WoWII393b

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` is 2-dominating: every vertex outside `D` has at least two neighbours in `D`. -/
def IsTwoDominating (D : Finset V) : Prop :=
  ∀ v, v ∉ D → 2 ≤ (G.neighborFinset v ∩ D).card

/-- The 2-domination number `γ₂(G)`. -/
noncomputable def gamma2 : ℕ := sInf {k | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = k}

/-- Open neighbourhood `N(X)` of a vertex set. -/
def nbhd (X : Finset V) : Finset V := univ.filter (fun v => ∃ u ∈ X, G.Adj v u)

/-- The set of pendants (degree-one vertices). -/
def pendants : Finset V := univ.filter (fun v => G.degree v = 1)

/-- The edges of `G` with both ends in `S` (the edges of the induced subgraph `G[S]`),
as a graph on `V`. -/
def inducedOn (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

instance (S : Finset V) : DecidableRel (inducedOn G S).Adj := fun a b => by
  unfold inducedOn; infer_instance

lemma gamma2_le (D : Finset V) (hD : IsTwoDominating G D) : gamma2 G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

lemma degree_inducedOn (S : Finset V) (s : V) (hs : s ∈ S) :
    (inducedOn G S).degree s = (G.neighborFinset s ∩ S).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext u
  rw [SimpleGraph.mem_neighborFinset, mem_inter, SimpleGraph.mem_neighborFinset]
  change (G.Adj s u ∧ s ∈ S ∧ u ∈ S) ↔ _
  tauto

/-- The bound for an arbitrary vertex set `P`. -/
theorem bound_any (P : Finset V) :
    gamma2 G ≤ (univ \ nbhd G (nbhd G P)).card + (inducedOn G (nbhd G P)).edgeFinset.card +
      (univ.filter (fun v => (G.neighborFinset v ∩ nbhd G P).card = 1)).card := by
  set S := nbhd G P
  set X := univ.filter (fun v => (G.neighborFinset v ∩ S).card = 1)
  set Z := S.filter (fun s => 2 ≤ (G.neighborFinset s ∩ S).card)
  -- |Z| ≤ |E(G[S])| by the handshake lemma
  have hZ : Z.card ≤ (inducedOn G S).edgeFinset.card := by
    have hs := (inducedOn G S).sum_degrees_eq_twice_card_edges
    have h1 : ∑ z ∈ Z, 2 ≤ ∑ z ∈ Z, (inducedOn G S).degree z := by
      apply sum_le_sum; intro z hz
      simp only [Z, mem_filter] at hz
      rw [degree_inducedOn G S z hz.1]; exact hz.2
    have h2 : ∑ z ∈ Z, (inducedOn G S).degree z ≤ ∑ v, (inducedOn G S).degree v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simp only [sum_const, smul_eq_mul] at h1
    omega
  let D := (univ \ nbhd G S) ∪ X ∪ Z
  have hSD : S ⊆ D := by
    intro s hs
    simp only [D, mem_union, mem_sdiff, mem_univ, true_and]
    by_cases h0 : (G.neighborFinset s ∩ S).card = 0
    · left; left
      intro hsN
      simp only [nbhd, mem_filter, mem_univ, true_and] at hsN
      obtain ⟨u, hu, hadj⟩ := hsN
      have : u ∈ G.neighborFinset s ∩ S := by simp [hu, hadj]
      rw [card_eq_zero] at h0; simp [h0] at this
    · by_cases h1 : (G.neighborFinset s ∩ S).card = 1
      · left; right; simp only [X, mem_filter, mem_univ, true_and]; exact h1
      · right; simp only [Z, mem_filter]; exact ⟨hs, by omega⟩
  have hD : IsTwoDominating G D := by
    intro v hv
    simp only [D, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hv
    obtain ⟨⟨hvNS, hvX⟩, _⟩ := hv
    have hpos : 0 < (G.neighborFinset v ∩ S).card := by
      simp only [nbhd, mem_filter, mem_univ, true_and] at hvNS
      obtain ⟨u, hu, hadj⟩ := hvNS
      exact card_pos.mpr ⟨u, by simp [hu, hadj]⟩
    have hne : (G.neighborFinset v ∩ S).card ≠ 1 := by
      intro h; apply hvX; simp only [X, mem_filter, mem_univ, true_and]; exact h
    have hsub : G.neighborFinset v ∩ S ⊆ G.neighborFinset v ∩ D := by
      intro u hu; simp only [mem_inter] at hu ⊢; exact ⟨hu.1, hSD hu.2⟩
    have := card_le_card hsub
    omega
  calc gamma2 G ≤ D.card := gamma2_le G D hD
    _ ≤ ((univ \ nbhd G S) ∪ X).card + Z.card := card_union_le _ _
    _ ≤ (univ \ nbhd G S).card + X.card + Z.card := by
        have := card_union_le (univ \ nbhd G S) X; omega
    _ ≤ (univ \ nbhd G S).card + (inducedOn G S).edgeFinset.card + X.card := by omega

/-- **WoW II 393b** (no connectivity or order hypothesis is needed). -/
theorem wowii393b :
    gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card +
      (inducedOn G (nbhd G (pendants G))).edgeFinset.card +
      (univ.filter (fun v => (G.neighborFinset v ∩ nbhd G (pendants G)).card = 1)).card :=
  bound_any G (pendants G)


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII393b.wowii393b`. -/
def spec : Prop :=
  gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card +
      (inducedOn G (nbhd G (pendants G))).edgeFinset.card +
      (univ.filter (fun v => (G.neighborFinset v ∩ nbhd G (pendants G)).card = 1)).card

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec G := by
  unfold spec
  exact wowii393b G

end WoWII393b
#print axioms WoWII393b.wowii393b

#print axioms WoWII393b.result
