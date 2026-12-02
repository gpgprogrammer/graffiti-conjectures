# Energy of fullerenes and bipartite subgraphs

**Proof** · informal proof + independent check · NOT Lean-verified

Same analytic argument for n ≥ 112; all 4,032,334 fullerenes with 20 ≤ n ≤ 110 checked, ten near cases by exact ILP.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 845, p.188).

## Exact statement

The sum of positive eigenvalues of any fullerene is at most 1 + the order of a largest bipartite subgraph.

## Verification

Not Lean-verified: same as 860 (FKS + McClelland + 4,032,334-graph sweep with ILP). Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wow845-fullerene-energy-bipartite"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #10.
