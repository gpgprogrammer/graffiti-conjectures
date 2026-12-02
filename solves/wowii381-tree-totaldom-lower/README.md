# A lower bound for total domination of trees (381)

**Proof** · Lean-verified 2026-12-02 (all four gates)

Each isolate of ⟨N(S)⟩ is a dominator of an isolated support or one of its other neighbours, so |I| ≤ |D∖S| + (Δ−1)|S| ≤ (Δ−1)γt.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by E. DeLaViña (Graffiti.pc) in *Written on the Wall II (Graffiti.pc conjectures)* (conjecture 381).

## Exact statement

If T is a tree on n > 2 vertices then γt ≥ isolates(⟨N(S)⟩)/(Δ(S) − 1).

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoWII381.wowii381' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wowii381-tree-totaldom-lower"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #16.
