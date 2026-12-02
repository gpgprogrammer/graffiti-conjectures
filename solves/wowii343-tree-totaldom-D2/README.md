# Total domination of trees and degree-two components (343)

**Proof** · informal proof + independent check · NOT Lean-verified

New bound γt ≤ (n+j)/2 (j = isolated supports of degree 2) by longest-path induction, j ≤ c for non-paths, A(T̄) ≥ ⌊n/2⌋.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by E. DeLaViña (Graffiti.pc) in *Written on the Wall II (Graffiti.pc conjectures)* (conjecture 343 (Feb 2009)).

## Exact statement

If T is a tree on n > 2 vertices with degree-2 vertices then γt ≤ A(T̄) + ⌈c(⟨D₂⟩)/2⌉.

## Verification

Not Lean-verified: needs formal tree induction (10 reduction rules) for Theorem A', not built. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wowii343-tree-totaldom-D2"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #14.
