# Algebraic connectivity of girth-five graphs

**Proof** · Lean-verified 2026-12-02 (all four gates)

a(G) ≤ nδ/(n−1) (test vector α·1 + β·e_v), n ≥ 1 + Δδ for girth ≥ 5, and Σ 1/dual ≥ n/Δ.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 287, p.79).

## Exact statement

If girth ≥ 5 then the second smallest Laplacian eigenvalue ≤ the sum of inverses of dual degrees.

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW287.wow287' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow287-girth5-algebraic-connectivity"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: (excluded).
