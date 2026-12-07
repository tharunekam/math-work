import {quickPriceCone} from './sharp-repaired-price.mjs';

function primitiveMidpoint(a, b, massLimit) {
 const sum = v => v.reduce((s, x) => s + BigInt(x), 0n);
 const A = sum(a), B = sum(b);
 const point = a.map((x, k) => BigInt(x) * B + BigInt(b[k]) * A);
 function gcd(x, y) { while (y) [x, y] = [y, x % y]; return x; }
 const divisor = point.reduce(gcd);
 if (!divisor || sum(point) / divisor > BigInt(massLimit)) return null;
 return point.map(x => Number(x / divisor));
}

// Return only fully covered subdivisions. The exact stock price checker replays
// each lottery and its two projective child hulls from the physical input.
export function priceByEdgeSubdivision(adj, poly, options = {}) {
 const {maxDepth = 1, massLimit = 32000, edgeChoices = 1, onSplit, ...pricing} = options;
 function solve(vertices, depth) {
  let dual = [];
  const priced = quickPriceCone(adj, {sites: poly.sites, vertices}, {
   ...pricing, onDual: rows => { dual = rows; }
  });
  if (priced || depth === 0) return priced;
  const edges = dual.filter(x => x.i !== x.j).sort((a,b) => b.weight - a.weight);
  let tried = 0;
  for (const {i, j} of edges) {
   const midpoint = primitiveMidpoint(vertices[i], vertices[j], massLimit);
   if (!midpoint) continue;
   if (++tried > edgeChoices) break;
   const left = vertices.slice(), right = vertices.slice();
   left[i] = midpoint; right[j] = midpoint;
   if (onSplit) onSplit({depth,i,j,active:edges.length});
   const a = solve(left, depth-1);
   if (!a) continue;
   const b = solve(right, depth-1);
   if (b) return {bisect:[i,j],left:a,right:b};
  }
  return null;
 }
 return solve(poly.vertices, maxDepth);
}
