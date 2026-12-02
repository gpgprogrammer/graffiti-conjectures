/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 716 (p. 106):
    "For every connected graph G: diameter(G) - radius(G) ≤ matching number of G."

  Matching number: the largest number of pairwise vertex-disjoint edges of G.
-/
import Mathlib

open scoped Classical

namespace WoW716

variable {α : Type*} [Fintype α]

/-- A set of edges of `G` that are pairwise vertex-disjoint (a matching). -/
def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x, x ∈ e → x ∉ f

/-- The matching number: the maximum size of a matching. -/
noncomputable def matchingNumber (G : SimpleGraph α) : ℕ :=
  ((Finset.univ : Finset (Finset (Sym2 α))).filter (IsEdgeMatching G)).sup Finset.card

lemma le_matchingNumber {G : SimpleGraph α} {M : Finset (Sym2 α)} (h : IsEdgeMatching G M) :
    M.card ≤ matchingNumber G :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

omit [Fintype α] in
/-- Every path of length `L` contains a matching with `L / 2` edges. -/
lemma matching_of_path {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (hp : p.IsPath) :
    ∃ M : Finset (Sym2 α), IsEdgeMatching G M ∧ M.card = p.length / 2 := by
  set k := p.length / 2 with hk
  have h2k : 2 * k ≤ p.length := Nat.mul_div_le p.length 2
  let f : ℕ → Sym2 α := fun i => s(p.getVert (2 * i), p.getVert (2 * i + 1))
  have hinj := hp.getVert_injOn
  -- the vertex indices used by edge i are 2i and 2i+1
  have hidx : ∀ i, i < k → 2 * i + 1 ≤ p.length := fun i hi => by omega
  refine ⟨(Finset.range k).image f, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    have hi' : i < k := Finset.mem_range.1 hi
    exact p.adj_getVert_succ (by have := hidx i hi'; omega)
  · intro e he e' he' hne x hx hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he'
    have hi' : i < k := Finset.mem_range.1 hi
    have hj' : j < k := Finset.mem_range.1 hj
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    have hi1 := hidx i hi'
    have hj1 := hidx j hj'
    simp only [f, Sym2.mem_iff] at hx hx'
    have key : ∀ a b, a ≤ p.length → b ≤ p.length → p.getVert a = p.getVert b → a = b :=
      fun a b ha hb h => hinj (Set.mem_Iic.2 ha) (Set.mem_Iic.2 hb) h
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · have := key _ _ (by omega) (by omega) h; omega
    · have := key _ _ (by omega) (by omega) h; omega
    · have := key _ _ (by omega) (by omega) h; omega
    · have := key _ _ (by omega) (by omega) h; omega
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < k := Finset.mem_range.1 hi
    have hj' : j < k := Finset.mem_range.1 hj
    have hi1 := hidx i hi'
    have hj1 := hidx j hj'
    have hv : p.getVert (2 * i) = p.getVert (2 * j) ∨ p.getVert (2 * i) = p.getVert (2 * j + 1) := by
      have : p.getVert (2 * i) ∈ f j := by rw [← hij]; exact Sym2.mem_mk_left _ _
      simpa [f, Sym2.mem_iff] using this
    rcases hv with h | h
    · have := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h; omega
    · have := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h; omega

/-- **WoW 716.** For every connected finite graph, `diam - radius ≤ matching number`. -/
theorem wow716 (G : SimpleGraph α) (hG : G.Connected) :
    G.diam - G.radius.toNat ≤ matchingNumber G := by
  have : Nonempty α := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨M, hM, hcard⟩ := matching_of_path p (p.isPath_of_length_eq_dist hp)
  have hrad : G.radius ≠ ⊤ := (G.radius_ne_top_iff).2 hG
  have hdiam : G.ediam ≠ ⊤ := by
    intro h; exact hrad ((G.ediam_eq_top_iff_radius_eq_top).1 h)
  -- diam ≤ 2 * radius
  have h2 : G.diam ≤ 2 * G.radius.toNat := by
    have := G.ediam_le_two_mul_radius
    have h' : (G.diam : ℕ∞) ≤ ((2 * G.radius.toNat : ℕ) : ℕ∞) := by
      rw [SimpleGraph.diam, ENat.natCast_toNat hdiam]
      push_cast; rwa [ENat.natCast_toNat hrad]
    exact_mod_cast h'
  have hle := le_matchingNumber hM
  rw [hcard, hp, huv] at hle
  omega


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW716.wow716`. -/
def spec : Prop :=
  ∀ (G : SimpleGraph α) (hG : G.Connected),
    G.diam - G.radius.toNat ≤ matchingNumber G

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (α := α)  := by
  unfold spec
  intro G hG
  exact wow716 G hG
end WoW716
#print axioms WoW716.wow716

#print axioms WoW716.result
