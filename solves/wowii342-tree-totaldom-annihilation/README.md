# Total domination of trees and the annihilation number of the complement (342)

**Proof** · informal proof + independent check · NOT Lean-verified

Corollary of the catalogue's proven conjecture 332 (γt ≤ (n+i)/2) and A(T̄) ≥ ⌊n/2⌋.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by E. DeLaViña (Graffiti.pc) in *Written on the Wall II (Graffiti.pc conjectures)* (conjecture 342 (Feb 2009)).

## Exact statement

If T is a tree on n > 2 vertices then γt ≤ A(T̄) + ⌈isolates⟨S(T)⟩/2⌉.

## Verification

Not Lean-verified: needs a formal tree-induction proof of WoW II 332 (total domination), not built. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wowii342-tree-totaldom-annihilation"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #13.
