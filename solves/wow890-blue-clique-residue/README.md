# Blue cliques and the residue of the square

**Proof** · informal proof + independent check · NOT Lean-verified

The complement of the blue graph is G², and a blue clique is an independent set of G²; the Favaron–Mahéo–Saclé theorem residue ≤ α finishes.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 890, p.214).

## Exact statement

For regular triangle-free G, the blue clique number is at least the residue of the complement of the blue graph.

## Verification

Not Lean-verified: needs the Favaron-Maheo-Sacle theorem residue <= independence number, not in Mathlib. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wow890-blue-clique-residue"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #7.
