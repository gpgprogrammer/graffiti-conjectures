# K8 and a triangle joined by one edge

**Counterexample** · Lean-verified 2026-12-02 (all four gates)

K8–K3 with one bridge has χ = 8, average dual degree 131/22 and at most two positive eigenvalues (the quadratic form is nonpositive on a codimension-2 subspace).

[PDF](paper.pdf) · [Lean](Proof.lean) · [Spec](Spec.lean) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 827, p.159).

## Exact statement

Chromatic number of G is not more than its average dual degree plus the number of positive eigenvalues.

## Verification

Blind statement-fidelity audit passed. Lean 4.37.0-rc1 accepted `Proof.lean` with zero warnings (`-DwarningAsError=true`) using Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```text
'WoW827.wow827_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce

```sh
entry="$PWD/solves/wow827-chromatic-dualdegree-counterexample"
(cd /path/to/lean-project && lake env lean -DwarningAsError=true "$entry/Proof.lean")
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #5.
