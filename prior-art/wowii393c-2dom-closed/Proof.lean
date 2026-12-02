import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 393c

If `G` is a connected graph on `n > 2` vertices, then
`γ₂(G) ≤ |V − N(N(P))| + |N(P)| + |{v : |N(v) ∩ N[P]| = 1}|`, where `P` is the set of pendants.

We prove it for every finite simple graph and every vertex set `P`; the statement for
`P` = pendants is `wowii393c`.
-/

open Finset

namespace WoWII393c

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

lemma gamma2_le (D : Finset V) (hD : IsTwoDominating G D) : gamma2 G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- The bound for an arbitrary vertex set `P`. -/
theorem bound_any (P : Finset V) :
    gamma2 G ≤ (univ \ nbhd G (nbhd G P)).card + (nbhd G P).card +
      (univ.filter (fun v => (G.neighborFinset v ∩ (P ∪ nbhd G P)).card = 1)).card := by
  set S := nbhd G P
  set X := univ.filter (fun v => (G.neighborFinset v ∩ (P ∪ S)).card = 1)
  let D := (univ \ nbhd G S) ∪ S ∪ X
  have hD : IsTwoDominating G D := by
    intro v hv
    simp only [D, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hv
    obtain ⟨⟨hvNS, hvS⟩, hvX⟩ := hv
    -- v has no neighbour in P
    have hnoP : ∀ u ∈ P, ¬ G.Adj v u := fun u hu hadj =>
      hvS (by simp only [S, nbhd, mem_filter, mem_univ, true_and]; exact ⟨u, hu, hadj⟩)
    have heq : G.neighborFinset v ∩ (P ∪ S) = G.neighborFinset v ∩ S := by
      ext u; simp only [mem_inter, mem_union, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact absurd h1 (hnoP u h2)
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
    have hpos : 0 < (G.neighborFinset v ∩ S).card := by
      simp only [nbhd, mem_filter, mem_univ, true_and] at hvNS
      obtain ⟨u, hu, hadj⟩ := hvNS
      exact card_pos.mpr ⟨u, by simp [hu, hadj]⟩
    have hne : (G.neighborFinset v ∩ S).card ≠ 1 := by
      intro h; apply hvX; simp only [X, mem_filter, mem_univ, true_and]; rw [heq]; exact h
    have hsub : G.neighborFinset v ∩ S ⊆ G.neighborFinset v ∩ D := by
      intro u hu; simp only [mem_inter] at hu ⊢
      exact ⟨hu.1, by simp only [D, mem_union]; exact Or.inl (Or.inr hu.2)⟩
    have := card_le_card hsub
    omega
  calc gamma2 G ≤ D.card := gamma2_le G D hD
    _ ≤ ((univ \ nbhd G S) ∪ S).card + X.card := card_union_le _ _
    _ ≤ (univ \ nbhd G S).card + S.card + X.card := by
        have := card_union_le (univ \ nbhd G S) S; omega

/-- **WoW II 393c** (no connectivity or order hypothesis is needed). -/
theorem wowii393c :
    gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card + (nbhd G (pendants G)).card +
      (univ.filter (fun v =>
        (G.neighborFinset v ∩ (pendants G ∪ nbhd G (pendants G))).card = 1)).card :=
  bound_any G (pendants G)


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII393c.wowii393c`. -/
def spec : Prop :=
  gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card + (nbhd G (pendants G)).card +
      (univ.filter (fun v =>
        (G.neighborFinset v ∩ (pendants G ∪ nbhd G (pendants G))).card = 1)).card

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec G := by
  unfold spec
  exact wowii393c G

end WoWII393c
#print axioms WoWII393c.wowii393c

#print axioms WoWII393c.result
