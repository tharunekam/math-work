# Explicit primorial covers obtained by disjoint colored pairs

Each vector lists one excluded residue for every consecutive prime through its cutoff. All integer positions strictly between 0 and the listed gap are covered, and both endpoints survive. The covered length is the gap minus one. These are direct lower bounds, with no assertion of global optimality.

The search temporarily frees rows whose removal costs few sites, first covers groups of three or more, and then forms a graph of triples (site, site, row). Distinct triples in a matching have disjoint sites and different prime labels. Since each freed prime exceeds the square root of the interval length, at most one freed prime divides any given site difference. After a matching covers enough sites, separate remaining rows cover individual sites. The algorithm withdraws redundant rows and allocates them across both adjacent flanks. Every accepted vector is checked at every position.

From the repository root, the two current certificates can be checked with the stock Node runtime.

```sh
cd research/math-fleet/workers/w388/research/reserve-exchange/multi-site/one-hole/covers/rainbow/
node -e 'const s=require("./search.cjs"); for (const p of [128257,128959]) {const v=require("./at-"+p+".json"); console.log(s.inspect(v,s.primeList(p)).census)}'
```

For a full deterministic reconstruction, use the corresponding earlier vector in the parent directory (gap 850010 or 855022), set `v` to that object, and replace it with `roundStep(v,i).v` for integers `i` from zero through the last entry of the associated trace. The search uses only its input vectors, iteration count and 32-bit seeded pseudorandom generator. The verifier just needs the final vector.
