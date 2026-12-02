# Double occurrence words of pattern recurrence index two

**Proof** · informal proof + independent check · NOT Lean-verified

Index-2 words have at most four runs; enumerating the 275 run-skeleton classes and summing composition counts gives the polynomial exactly.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by T. Cohen-Rider, M. Riehl, K. W. Hu in *Pattern Recurrence Indices of Double Occurrence Words* (Conjecture 6.1).

## Exact statement

For n ≥ 3 the number of leximin DOWs of size n with pattern recurrence index 2 is 7/3 n³ − 6n² − 7/3 n + 10.

## Verification

Not Lean-verified: needs formal DOW/reduction infrastructure and the authors' maximal-reduction theorem; enumeration of 275 skeleton classes not formalized. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/arxiv2612.00880-dow-pi2"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #12.
