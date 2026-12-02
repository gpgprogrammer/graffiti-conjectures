import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 438b

Let `G` be a connected graph on `n > 3` vertices. Then
`α₂(G) ≤ α(G) + α(G[V − H₂]) + |E(G[H₂])|`, where `H₂` is the set of vertices of degree at most 2.

We prove `α₂(G) ≤ α(G) + α(G[V − A]) + |E(G[A])|` for every finite simple graph and every vertex
set `A` (`bound_any`); 438b is the case `A = H₂` (and 438a the case `A` = minimum-degree vertices).
-/

open Finset

namespace WoWII438b

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is 2-independent: every vertex of `I` has at most one neighbour in `I`. -/
def IsTwoIndependent (I : Finset V) : Prop :=
  ∀ v ∈ I, (G.neighborFinset v ∩ I).card ≤ 1

/-- `J` is independent. -/
def IsIndep (J : Finset V) : Prop := ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v

/-- The 2-independence number `α₂(G)`. -/
noncomputable def alpha2 : ℕ := sSup {k | ∃ I : Finset V, IsTwoIndependent G I ∧ I.card = k}

/-- The independence number of the induced subgraph `G[S]` (`S = univ` gives `α(G)`). -/
noncomputable def alphaOn (S : Finset V) : ℕ :=
  sSup {k | ∃ J : Finset V, J ⊆ S ∧ IsIndep G J ∧ J.card = k}

/-- `H₂`: the vertices of degree at most two. -/
def H2 : Finset V := univ.filter (fun v => G.degree v ≤ 2)

/-- The edges of `G` with both ends in `S` (the edges of `G[S]`), as a graph on `V`. -/
def inducedOn (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

instance (S : Finset V) : DecidableRel (inducedOn G S).Adj := fun a b => by
  unfold inducedOn; infer_instance

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma le_alphaOn (S J : Finset V) (hJ : J ⊆ S) (hi : IsIndep G J) : J.card ≤ alphaOn G S :=
  le_csSup ⟨Fintype.card V, fun _ ⟨J', _, _, h⟩ => h ▸ card_le_univ J'⟩ ⟨J, hJ, hi, rfl⟩

/-- In a 2-independent set, a vertex has at most one neighbour in the set. -/
lemma unique_partner {I : Finset V} (hI : IsTwoIndependent G I) {v a b : V} (hv : v ∈ I)
    (ha : a ∈ I) (hb : b ∈ I) (hva : G.Adj v a) (hvb : G.Adj v b) : a = b := by
  by_contra hab
  have h2 : ({a, b} : Finset V) ⊆ G.neighborFinset v ∩ I := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [*]
  have := card_le_card h2
  rw [card_pair hab] at this
  have := hI v hv; omega

theorem card_le (A I : Finset V) (hI : IsTwoIndependent G I) :
    I.card ≤ alphaOn G univ + alphaOn G (univ \ A) + (inducedOn G A).edgeFinset.card := by
  classical
  -- a linear order on `V` to break ties
  let o : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  -- `v` is the removed endpoint of the edge `vu`
  let rem : V → V → Prop := fun v u =>
    (v ∉ A ∧ (u ∈ A ∨ o v < o u)) ∨ (v ∈ A ∧ u ∈ A ∧ o v < o u)
  have rem_or : ∀ v u, v ≠ u → (rem v u ∨ rem u v) := by
    intro v u hvu
    have hne : o v ≠ o u := fun h => hvu (o.injective h)
    simp only [rem]
    by_cases hv : v ∈ A <;> by_cases hu : u ∈ A <;> rcases Nat.lt_or_gt_of_ne hne with h | h <;>
      simp_all
  have rem_not_both : ∀ v u, rem v u → rem u v → False := by
    intro v u h1 h2
    simp only [rem] at h1 h2
    by_cases hv : v ∈ A <;> by_cases hu : u ∈ A <;> simp_all <;> omega
  set R := I.filter (fun v => ∃ u ∈ I, G.Adj v u ∧ rem v u)
  set J := I \ R
  -- J is independent
  have hJ : IsIndep G J := by
    intro u hu v hv huv
    simp only [J, R, mem_sdiff, mem_filter, not_and, not_exists] at hu hv
    rcases rem_or u v (G.ne_of_adj huv) with h | h
    · exact hu.2 hu.1 v hv.1 huv h
    · exact hv.2 hv.1 u hu.1 huv.symm h
  -- R \ A is independent and lies outside A
  have hRB : IsIndep G (R.filter (fun v => v ∉ A)) := by
    intro v hv w hw hvw
    simp only [R, mem_filter] at hv hw
    obtain ⟨⟨hvI, u, huI, hvu, hrem⟩, hvA⟩ := hv
    obtain ⟨⟨hwI, u', hu'I, hwu', hrem'⟩, hwA⟩ := hw
    have hwu : w = u := unique_partner G hI hvI hwI huI hvw hvu
    have hvu' : v = u' := unique_partner G hI hwI hvI hu'I hvw.symm hwu'
    subst hwu; subst hvu'
    exact rem_not_both _ _ hrem hrem'
  -- R ∩ A injects into the edges of G[A]
  have hRA : (R.filter (fun v => v ∈ A)).card ≤ (inducedOn G A).edgeFinset.card := by
    have hex : ∀ v ∈ R.filter (fun v => v ∈ A), ∃ u, u ∈ I ∧ G.Adj v u ∧ rem v u ∧ u ∈ A := by
      intro v hv
      simp only [R, mem_filter] at hv
      obtain ⟨⟨_, u, huI, hvu, hrem⟩, hvA⟩ := hv
      refine ⟨u, huI, hvu, hrem, ?_⟩
      simp only [rem] at hrem
      rcases hrem with ⟨h, _⟩ | ⟨_, h, _⟩
      · exact absurd hvA h
      · exact h
    choose! p hp using hex
    apply card_le_card_of_injOn (fun v => s(v, p v))
    · intro v hv
      have hvA : v ∈ A := (mem_filter.1 hv).2
      obtain ⟨_, hadj, _, hpA⟩ := hp v hv
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hadj, hvA, hpA⟩
    · intro v hv w hw hvw
      rw [Finset.mem_coe] at hv hw
      simp only [Sym2.eq_iff] at hvw
      rcases hvw with ⟨h, _⟩ | ⟨h1, h2⟩
      · exact h
      · exfalso
        obtain ⟨_, _, hr, _⟩ := hp v hv
        obtain ⟨_, _, hr', _⟩ := hp w hw
        rw [h2] at hr; rw [← h1] at hr'
        exact rem_not_both _ _ hr hr'
  -- assemble
  have h1 : J.card ≤ alphaOn G univ := le_alphaOn G univ J (subset_univ _) hJ
  have h2 : (R.filter (fun v => v ∉ A)).card ≤ alphaOn G (univ \ A) :=
    le_alphaOn G _ _ (fun v hv => by simp [(mem_filter.1 hv).2]) hRB
  have hR : R.card = (R.filter (fun v => v ∈ A)).card + (R.filter (fun v => v ∉ A)).card :=
    (card_filter_add_card_filter_not _).symm
  have hIJ : I.card = J.card + R.card :=
    (card_sdiff_add_card_eq_card (filter_subset _ I)).symm
  omega

theorem bound_any (A : Finset V) :
    alpha2 G ≤ alphaOn G univ + alphaOn G (univ \ A) + (inducedOn G A).edgeFinset.card := by
  apply csSup_le
  · exact ⟨0, ∅, fun v hv => by simp at hv, rfl⟩
  · rintro k ⟨I, hI, rfl⟩
    exact card_le G A I hI

/-- **WoW II 438b** (no connectivity or order hypothesis is needed). -/
theorem wowii438b :
    alpha2 G ≤ alphaOn G univ + alphaOn G (univ \ H2 G) + (inducedOn G (H2 G)).edgeFinset.card :=
  bound_any G (H2 G)


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII438b.wowii438b`. -/
def spec : Prop :=
  alpha2 G ≤ alphaOn G univ + alphaOn G (univ \ H2 G) + (inducedOn G (H2 G)).edgeFinset.card

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec G := by
  unfold spec
  exact wowii438b G

end WoWII438b
#print axioms WoWII438b.wowii438b

#print axioms WoWII438b.result
