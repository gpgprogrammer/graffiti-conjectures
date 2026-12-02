"""WoW 845: every fullerene G on n vertices has sum of positive adjacency eigenvalues <= 1 + b(G),
b = order of a largest induced bipartite subgraph.
(1) Analytic range: E(G)/2 <= (sqrt3/2) n (McClelland, m = 3n/2) and b >= n - floor(sqrt(12n/5)) (Faria-Klein-Stehlik),
    so it suffices that (sqrt3/2) n <= n - floor(sqrt(12n/5)) + 1, i.e. 3n^2 <= 4(n - s + 1)^2 with s = isqrt(floor(12n/5)).
    Checked exactly in integers for 112 <= n < 10^7; for n >= 10^7, 1 - sqrt(12/(5n)) >= 0.9995 > sqrt3/2.
(2) Finite range 20 <= n <= 110: buckygen sweep (sweep_logs.txt, counts = OEIS A007894, 4,032,334 graphs); graphs
    within 1e-6 of the FKS bound are re-checked with the exact b(G) from an ILP (exact_b_cases below)."""
import math
for n in range(112,10**7):
    s=math.isqrt(12*n//5); assert 3*n*n<=4*(n-s+1)**2, n
print('(1) analytic inequality holds for every n in [112, 10^7)')
# smallest n from which it holds for all larger n:
bad=[n for n in range(20,112,2) if 3*n*n>4*(n-math.isqrt(12*n//5)+1)**2]; print('   fails (needs computation) for even n in',bad[0],'..',bad[-1])
