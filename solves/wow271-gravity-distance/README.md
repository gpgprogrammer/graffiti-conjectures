# Mean gravity times mean distance is at most the degree sum

**Proof** · Lean-verified 2026-12-02 (all four gates)

dist ≥ 1 bounds mean gravity by S²/(n(n−1)²), dist ≤ n−1 bounds mean distance, and S ≤ n(n−1).

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 271, p.78).

## Exact statement

(mean Gravity)(mean distance) ≤ sum of degrees, for connected graphs.

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW271.wow271' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow271-gravity-distance"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #3.
