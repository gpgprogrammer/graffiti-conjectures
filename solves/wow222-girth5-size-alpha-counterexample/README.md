# Hoffman–Singleton graph with a pendant path

**Counterexample** · Lean-verified 2026-12-02 (all four gates)

The Hoffman–Singleton graph with a 46-vertex pendant path (n = 96) has size/α = 221/38 > n/avgdist.

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 222, p.74).

## Exact statement

If girth ≥ 5 then size / independence ≤ n / average distance.

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW222.wow222_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow222-girth5-size-alpha-counterexample"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #10.
