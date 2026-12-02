#!/usr/bin/env python3
"""Graffiti WoW #291 (girth >= 5): scope (max - min) of positive adjacency eigenvalues <= size / mean Gravity,
Gravity(u,v) = deg(u)deg(v) / ((n-1) dist(u,v)) for u != v (WoW p.84), mean over the n(n-1) off-diagonal entries
(the n^2 mean is smaller, which only strengthens the right-hand side).  Proof (n >= 5):
  scope <= lambda_1 <= sqrt(m)                     (Nosal: triangle-free)
  mean Gravity <= (sum_u deg u)^2/((n-1) n (n-1)) = 4m^2/(n(n-1)^2)   (dist >= 1)
  so size/meanGravity >= n(n-1)^2/(4m), and it suffices that 4 m^{3/2} <= n(n-1)^2,
  which holds because C4-free graphs have m <= (n/4)(1 + sqrt(4n-3)) (Reiman) -- checked below for 5 <= n <= 10^6
  (for larger n: LHS ~ n^{9/4}/sqrt(2) << n^3).  n <= 4: girth>=5 graphs are forests, listed below by hand."""
from fractions import Fraction as F
import math
for n in range(5, 10**6):
    mmax = (n / 4) * (1 + math.sqrt(4 * n - 3))
    assert 4 * mmax ** 1.5 <= n * (n - 1) ** 2 * (1 - 1e-12), n
print("4*m^1.5 <= n(n-1)^2 for every C4-free m-bound, 5 <= n < 10^6: OK")
# n<=4 connected forests: K2, P3, P4, K_{1,3}.  positive spectra: {1}, {sqrt2}, {phi, 1/phi}, {sqrt3}: scope 0,0,1,0
# P4: m=3, degrees 1,2,2,1; gravity sum over ordered pairs:
deg = [1, 2, 2, 1]; n = 4
S = sum(F(deg[i] * deg[j], (n - 1) * abs(i - j)) for i in range(4) for j in range(4) if i != j)
mg = S / (n * (n - 1)); print("P4: size/meanGravity =", F(3) / mg, "> scope = 1:", F(3) / mg > 1)
