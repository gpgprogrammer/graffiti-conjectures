# Total domination of trees and the leaf–support subgraph (344)

**Proof** · informal proof + independent check · NOT Lean-verified

Isolated supports give separate components of ⟨S∪L⟩; with conjecture 332 and A(T̄) ≥ ⌊n/2⌋ the bound follows, and K = 1 forces every non-leaf to be a support.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by E. DeLaViña (Graffiti.pc) in *Written on the Wall II (Graffiti.pc conjectures)* (conjecture 344 (Feb 2009)).

## Exact statement

If T is a tree on n > 2 vertices then γt ≤ A(T̄) − 1 + c(⟨N(L) ∪ L⟩).

## Verification

Not Lean-verified: depends on WoW II 332 (tree induction) not formalized. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wowii344-tree-totaldom-leaves"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #15.
