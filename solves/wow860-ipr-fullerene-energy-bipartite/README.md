# Energy of isolated-pentagon fullerenes and bipartite subgraphs

**Proof** · informal proof + independent check · NOT Lean-verified

Faria–Klein–Stehlík bipartization plus McClelland's energy bound for n ≥ 142; all 578,806 IPR fullerenes with 60 ≤ n ≤ 140 checked.

[PDF](paper.pdf) · [Python](verify.py) · [Audit](verification.txt) · [TeX](paper.tex)

Original statement by S. Fajtlowicz in *Written on the Wall (Graffiti conjectures), July 2004 version* (conjecture 860, p.193).

## Exact statement

The sum of positive eigenvalues of an IP isomer is at most −1 + the order of a largest bipartite subgraph.

## Verification

Not Lean-verified: needs Faria-Klein-Stehlik bipartization theorem and McClelland's energy bound, plus a 578,806-graph floating-point sweep; none formalizable tonight. Gate 4 (independent check) passed; see verification.txt.

## Reproduce

```sh
entry="$PWD/solves/wow860-ipr-fullerene-energy-bipartite"
python3 "$entry/verify.py"
```

Driver claude-opus-5-5. Your numbering: #9.
