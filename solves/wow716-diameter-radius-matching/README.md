# Diameter minus radius is at most the matching number

**Proof** · Lean-verified 2026-12-02 (all four gates)

diam ≤ 2·rad gives diam − rad ≤ ⌊diam/2⌋, and alternate edges of a diametral path form a matching of that size.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 716, p.106).

## Exact statement

For every connected graph, diameter − radius ≤ matching number.

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW716.wow716' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow716-diameter-radius-matching"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #4.
