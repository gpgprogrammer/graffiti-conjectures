# Mean distance times mean gravity in trees

**Proof** · Lean-verified 2026-12-02 (all four gates)

Excluding the diagonal and Cauchy–Schwarz give mean gravity ≤ 4(n−1)/n²; mean distance ≤ n−1; (n−2)² ≥ 0 finishes.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 300, p.80).

## Exact statement

If G is a tree then (mean distance)(mean gravity) ≤ n − 1.

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW300.wow300' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow300-trees-gravity-distance"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #2.
