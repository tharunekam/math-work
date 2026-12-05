# Independence after deleting a maximum pentagon packing

For every positive integer k there is a triangle-free, C4-free graph with a unique maximal packing of k pentagons whose deletion preserves its independence number. Thus the proposed lower bound α(G) ≥ α(R) + f(k), with f(k) strictly positive, fails for every k. The earlier spanning-pentagon-factor construction addressed the case of an empty remainder. Here a maximum independent set survives every partial deletion.

Let H have girth at least six, let I be a maximum independent set of H, and choose a nonempty independent set S disjoint from I. Take five copies of H indexed by the cyclic group of order five. For each s in S join the five copies of s cyclically. These are the only edges between layers.

Every simple cycle of length at most five is one of the added pentagons. A cycle inside a single layer would violate the girth assumption. One or three interlayer steps cannot have zero total displacement modulo five. Two interlayer steps must reverse direction, between the same two layers and on distinct labels to avoid retracing an edge. In each layer a horizontal path between those distinct labels has length at least two because S is independent. The resulting cycle has length at least six. With four interlayer steps, a single horizontal step cannot return to its initial label, and four interlayer steps alone cannot form a simple cycle in a pentagon. Five interlayer steps give a single added pentagon.

All pentagons are pairwise disjoint, so the unique maximal packing consists of all fibers over S. An independent set uses at most α(H) vertices in each layer, and all five copies of I survive deletion of any chosen fibers. Therefore α(G)=α(R)=5α(H). Taking H to be k disjoint edges and taking I and S to consist of opposite endpoints realizes every k.

For a connected family of arbitrarily large minimum degree, let H be the point-line incidence graph of the projective plane of prime order q. Take its points for S and its lines for I. Each part has m=q²+q+1 vertices, each of degree q+1. Unique joining lines forbid four-cycles, and regular bipartiteness gives a perfect matching, so I is maximum. The constructed G has 10m vertices, degrees q+1 and q+3, and exactly m pentagons. Its remainder consists of 5m line vertices. These instances have |V(G)|=2α(G). The possibility of an additional independence gain under a near-quadratic order hypothesis remains open.

## Finite replay

The following JavaScript enumerates unoriented simple cycles of lengths three, four and five exactly once using their least vertex and an orientation comparison. The final column is the matching-based value of α(G)=α(R).

```js
function certificate(q) {
  const points = [];
  for (let x = 0; x < q; x++) {
    for (let y = 0; y < q; y++) points.push([1, x, y]);
    points.push([0, 1, x]);
  }
  points.push([0, 0, 1]);
  const m = points.length;
  const adj = Array.from({length: 10*m}, () => new Set());
  function edge(u, v) { adj[u].add(v); adj[v].add(u); }
  for (let i = 0; i < 5; i++) {
    for (let p = 0; p < m; p++) {
      const u = 2*m*i + p;
      edge(u, 2*m*((i+1)%5) + p);
      for (let l = 0; l < m; l++) {
        const dot = points[p].reduce((sum, x, j) => sum + x*points[l][j], 0);
        if (dot % q === 0) edge(u, 2*m*i + m + l);
      }
    }
  }
  const counts = Array(6).fill(0);
  function walk(path) {
    const k = path.length, u = path[k-1], first = path[0];
    if (k >= 3 && adj[u].has(first) && path[1] < u) counts[k]++;
    if (k === 5) return;
    for (const v of adj[u]) {
      if (v > first && !path.includes(v)) walk([...path, v]);
    }
  }
  for (let v = 0; v < adj.length; v++) walk([v]);
  const degrees = adj.map(s => s.size);
  return [q, adj.length, Math.min(...degrees), Math.max(...degrees), ...counts.slice(3), 5*m];
}
for (const q of [2, 3, 5]) console.log(certificate(q));
```

| q | vertices | minimum degree | maximum degree | triangles | four-cycles | pentagons | independence |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 70 | 3 | 5 | 0 | 0 | 7 | 35 |
| 3 | 130 | 4 | 6 | 0 | 0 | 13 | 65 |
| 5 | 310 | 6 | 8 | 0 | 0 | 31 | 155 |

The proof is recorded as a mathematical argument. The independent Lean verification of the packing and remainder bound is in verification/attempt-24.
