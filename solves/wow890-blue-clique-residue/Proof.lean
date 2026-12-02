/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 890 (p. 214, July 1996):
    "If G is a regular (connected) triangle-free graph, and r the residue of the complement of the
     blue graph, then the blue clique number is at least r."
  Blue graph (WoW #822, class P = triangle-free graphs): xy is a blue pair iff x ≠ y, xy is not an
  edge of G, and G + xy is still triangle-free.

  This file proves the statement CONDITIONALLY on the Favaron–Mahéo–Saclé theorem
  (O. Favaron, M. Mahéo, J.-F. Saclé, "On the residue of a graph", J. Graph Theory 15 (1991) 39–64):
  for every finite simple graph H, residue(H) ≤ α(H).  FMS is passed as an explicit hypothesis
  `hFMS`; it is NOT proved here and NOT assumed as an axiom.
-/
import Mathlib

open Finset

namespace WoW890

/-! ### The Havel–Hakimi residue -/

/-- Sort a list of naturals into nonincreasing order. -/
def sortDesc (L : List ℕ) : List ℕ := L.insertionSort (fun a b => b ≤ a)

/-- One run of the Havel–Hakimi process with `fuel` steps: sort nonincreasingly; if the list is
empty return 0; if the largest entry `d` is 0, return the number of (zero) entries left;
otherwise delete `d` and subtract 1 from the next `d` entries, and repeat. -/
def hhResidue : ℕ → List ℕ → ℕ
  | 0, L => L.length
  | fuel + 1, L =>
    match sortDesc L with
    | [] => 0
    | d :: rest =>
      if d = 0 then (d :: rest).length
      else hhResidue fuel ((rest.take d).map (· - 1) ++ rest.drop d)

/-- The residue of a finite graph: the Havel–Hakimi residue of its degree sequence, run with
fuel = number of vertices (each step deletes one entry, so the fuel never runs out). -/
def residue {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] : ℕ :=
  hhResidue (Fintype.card W) ((Finset.univ.val.map fun v => H.degree v).sort (· ≤ ·))

-- sanity checks of the residue: K₃ (degrees 2,2,2) has residue 1, the path P₃ (1,2,1) residue 2,
-- the empty graph on 4 vertices residue 4, the Petersen degree sequence (3^10) residue 3.
example : hhResidue 3 [2, 2, 2] = 1 := by decide +kernel
example : hhResidue 3 [1, 2, 1] = 2 := by decide +kernel
example : hhResidue 4 [0, 0, 0, 0] = 4 := by decide +kernel
example : hhResidue 10 (List.replicate 10 3) = 3 := by decide +kernel

/-! ### The blue graph -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Blue graph of `G` w.r.t. the class of triangle-free graphs: `x y` is blue iff `x ≠ y`, `xy` is
not an edge of `G`, and adding the edge `xy` to `G` keeps it triangle-free. -/
def blue (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ G.Adj x y ∧ (G ⊔ SimpleGraph.edge x y).CliqueFree 3
  symm := ⟨fun x y ⟨h1, h2, h3⟩ => ⟨h1.symm, fun h => h2 h.symm, SimpleGraph.edge_comm x y ▸ h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (G : SimpleGraph V) : DecidableRel (blue G).Adj := Classical.decRel _

omit [Fintype V] in
/-- For a triangle-free `G`, the blue pairs are exactly the non-adjacent distinct pairs without a
common neighbour (so the complement of the blue graph is the square `G²`). -/
lemma blue_adj_iff {G : SimpleGraph V} (hG : G.CliqueFree 3) {x y : V} :
    (blue G).Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z, ¬ (G.Adj x z ∧ G.Adj y z) := by
  constructor
  · rintro ⟨hxy, hn, hcf⟩
    refine ⟨hxy, hn, fun z ⟨hxz, hyz⟩ => hcf {x, y, z} ?_⟩
    rw [SimpleGraph.is3Clique_triple_iff]
    refine ⟨Or.inr ?_, Or.inl hxz, Or.inl hyz⟩
    simp [SimpleGraph.edge_adj, hxy]
  · rintro ⟨hxy, hn, hz⟩
    refine ⟨hxy, hn, fun s hs => ?_⟩
    have hx : x ∈ s := hG.mem_of_sup_edge_isNClique hs
    have hy : y ∈ s := hG.mem_of_sup_edge_isNClique (SimpleGraph.edge_comm x y ▸ hs)
    have hlt : #({x, y} : Finset V) < #s := by
      rw [hs.card_eq]; exact (Finset.card_le_two).trans_lt (by norm_num)
    obtain ⟨z, hzs, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
    have hxz := hs.isClique hx hzs (Ne.symm hzn.1)
    have hyz := hs.isClique hy hzs (Ne.symm hzn.2)
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hxz hyz
    refine hz z ⟨?_, ?_⟩
    · rcases hxz with h | ⟨h | h, -⟩
      · exact h
      · exact absurd h.2 hzn.2
      · exact absurd h.1 hxy
    · rcases hyz with h | ⟨h | h, -⟩
      · exact h
      · exact absurd h.1 (Ne.symm hxy)
      · exact absurd h.2 hzn.1

omit [Fintype V] [DecidableEq V] in
/-- The blue clique number equals the independence number of the complement of the blue graph
(true for any graph). -/
lemma cliqueNum_eq_indepNum_compl (B : SimpleGraph V) : B.cliqueNum = Bᶜ.indepNum := by
  rw [SimpleGraph.indepNum_compl]

/-- **WoW 890, conditional on Favaron–Mahéo–Saclé.**  Assuming the FMS theorem
`residue H ≤ α(H)` for all finite graphs `H` (passed as the hypothesis `hFMS`), every regular
connected triangle-free graph `G` satisfies `residue((blue G)ᶜ) ≤ ω(blue G)`.  (Regularity and
connectivity are not needed.) -/
theorem wow890_of_FMS
    (hFMS : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      residue H ≤ H.indepNum)
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (_hreg : G.IsRegularOfDegree k) (_hconn : G.Connected)
    (_htf : G.CliqueFree 3) :
    residue (blue G)ᶜ ≤ (blue G).cliqueNum := by
  rw [cliqueNum_eq_indepNum_compl]
  exact hFMS V (blue G)ᶜ

/-- The statement: WoW 890 under the FMS theorem. -/
def spec : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      residue H ≤ H.indepNum) →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    G.IsRegularOfDegree k → G.Connected → G.CliqueFree 3 →
    residue (blue G)ᶜ ≤ (blue G).cliqueNum

theorem result : spec := fun hFMS _ _ _ G _ k hreg hconn htf =>
  wow890_of_FMS hFMS G k hreg hconn htf

end WoW890

#print axioms WoW890.wow890_of_FMS
#print axioms WoW890.result
