# Radius of cubic graphs via spanning trees with many leaves

**Proof** · informal proof + independent check · NOT Lean-verified

Kleitman–West gives a spanning tree with ≥ n/4+2 leaves; stripping leaves leaves a tree of ≤ n−⌈n/4⌉−2 vertices; diamond necklaces are tight.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 773, p.127).

## Exact statement

The radius of a cubic connected graph is not more than 0.5(n − residue).

## Verification

Not Lean-verified: needs the Kleitman-West spanning-tree leaf theorem (n/4+2 leaves for min degree 3), not in Mathlib. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wow773-cubic-radius-residue"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #8.
