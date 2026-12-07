# Deletion and dilation obstructions to positive lower cubic density

Let A be a chosen m-site Singer seed of the [uniform-window theorem](SingerUniversalLocalExtensionBound.md), with lift diameter <2v and v=(q+1)(q²+1), m=q+1. Let d≥1 be an integer. Suppose an ordinary B₃ set X contains a translate of d times all but r of its sites, r≤ηm. Put B=max(10⁸,3r+3). For any real length H>0 and any interval of that length,
```
|X ∩ I| ≤ m + d B ceil(H/(d v)).
```
Indeed partition the fresh sites into their d residue classes and into windows of length dv. Within a fixed class one may divide the differences of fresh sites by d. The original signed four-site obstruction and the signed-chart copy argument apply verbatim: for copies with the same orientation and same lift offset an equality of two physical pair sums follows after multiplying back by d. The old sites in the total interval contribute at most m. This holds for every placement, even if the seed is far outside I.

Set b=B/m. If dB≤m, take H=dv ceil(m/(dB)); then H≥mv/B and |X∩[0,H)|≤3m. Thus the normalized count is O(b^(1/3)), since v is comparable to m³. If dB>m, take H=dv. The normalized count is at most O(d^(−1/3)+bd^(2/3)), hence O(b^(1/3)+bd^(2/3)). All constants are absolute and the same inequalities apply to translated counting intervals.

In particular positive lower cubic density excludes arbitrarily large near-complete copies for which b→0 and b d^(2/3)→0. For an intact seed this includes *all* dilations d=o(m^(3/2)). For bounded dilations it excludes every sequence of copies missing o(m) sites. More quantitatively, for any fixed bound on d and any asymptotic cubic lower-density constant α>0, the number of missing sites in every sufficiently large such seed is at least a positive constant times α³m, until the original ηm deletion budget is reached. The estimates apply when the seed is translated or reflected as well: reflecting every site negates four-term differences and preserves the local covering argument.
