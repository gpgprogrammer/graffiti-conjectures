# Hoffman–Singleton graph with a pendant path

**Counterexample** · informal proof + independent check · NOT Lean-verified

The Hoffman–Singleton graph with a 46-vertex pendant path (n = 96) has size/α = 221/38 > n/avgdist.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 222, p.74).

## Exact statement

If girth ≥ 5 then size / independence ≤ n / average distance.

## Verification

Not Lean-verified: needs alpha(Hoffman-Singleton)=15 and a 96-vertex distance computation in the Lean kernel; not attempted. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wow222-girth5-size-alpha-counterexample"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: (excluded).
