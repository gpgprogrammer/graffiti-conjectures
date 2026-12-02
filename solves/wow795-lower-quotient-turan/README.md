# The lower quotient dominates the Turán bound

**Proof** · Lean-verified 2026-12-02 (all four gates)

Each deletion step of the lower quotient removes at most 1+v₀ terms of value ≥ v₀, contributing at most 1 to the Turán sum.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjectures 794–795, p.145).

## Exact statement

The lower quotient of the degree sequence is not less than the Turán bound Σ 1/(dᵢ+1).

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW795.wow795' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow795-lower-quotient-turan"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #6.
