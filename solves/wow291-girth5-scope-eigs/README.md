# Girth five bounds the spread of positive eigenvalues

**Proof** · Lean-verified 2026-12-02 (all four gates)

Girth ≥ 5 makes second neighbourhoods disjoint, so every eigenvalue satisfies λ² ≤ n−1 and Σd² ≤ n(n−1); mean gravity ≤ 4m²/(n²(n−1)) then closes the inequality.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 291, p.79).

## Exact statement

If girth ≥ 5 then the scope of positive eigenvalues ≤ size / mean gravity.

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW291.wow291' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow291-girth5-scope-eigs"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #1.
