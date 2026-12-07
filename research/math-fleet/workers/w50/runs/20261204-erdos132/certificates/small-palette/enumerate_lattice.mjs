/** Recompute lattice similarity classes by their diameter and radial frequencies.
 * All coordinates, determinants and norm calculations are exact integers
 * below the Number safe-integer limit for the listed bounds.
 * Run with Node from the directory containing small-physical-spectra.jsonl.
 */
import { readFileSync } from "node:fs";

function squaredDistance(p, q) {
  const x = p[0] - q[0];
  const y = p[1] - q[1];
  return x*x + x*y + y*y;
}

function gcd(a, b) {
  return b === 0 ? Math.abs(a) : gcd(b, a % b);
}

// Send both ordered anchor endpoints to 0 and 1 in the complex plane.
// The second coordinate is proportional to the oriented area. The common
// factor sqrt(3) is shared by all points and does not affect comparisons.
function canonicalShape(points, diameter) {
  let answer;
  for (const start of points) {
    for (const finish of points) {
      if (squaredDistance(start, finish) !== diameter) continue;
      const dx = finish[0] - start[0];
      const dy = finish[1] - start[1];
      for (const sign of [-1, 1]) {
        const relative = points.map(point => {
          const x = point[0] - start[0];
          const y = point[1] - start[1];
          return [(2*dx + dy)*x + (dx + 2*dy)*y, sign*(dx*y - dy*x)];
        }).sort((a,b) => a[0] - b[0] || a[1] - b[1]);
        const denominator = relative.flat().reduce(gcd, diameter);
        const reduced = relative.map(([a,b]) => [a/denominator, b/denominator]);
        const encoding = JSON.stringify([diameter/denominator, ...reduced]);
        if (answer === undefined || encoding < answer) answer = encoding;
      }
    }
  }
  return answer;
}

function measurements(points, distances) {
  const norms = [];
  const frequencies = distances.map(() => 0);
  for (let i=0; i<points.length; i++) {
    for (let j=i+1; j<points.length; j++) {
      const index=distances.indexOf(squaredDistance(points[i],points[j]));
      if (index < 0) throw Error("Distance was not in the growing palette");
      norms.push(index);
      frequencies[index]++;
    }
  }
  return {points, distances, frequencies, rare:frequencies.filter(f=>f<=points.length).length,
          lex_word:norms.join("")};
}

function classify(maxDiameter, sites, paletteSize) {
  const representatives = new Map();
  for (let a=1; a*a<=maxDiameter; a++) {
    for (let b=0; b<=a; b++) {
      const start=[0,0], finish=[a,b], diameter=squaredDistance(start,finish);
      if (diameter>maxDiameter) continue;
      const lens=[];
      for (let x=-maxDiameter; x<=maxDiameter; x++) {
        for (let y=-maxDiameter; y<=maxDiameter; y++) {
          const point=[x,y];
          const d0=squaredDistance(point,start), d1=squaredDistance(point,finish);
          if (d0>0 && d1>0 && d0<=diameter && d1<=diameter) lens.push(point);
        }
      }
      function extend(points, candidates, palette) {
        if (points.length===sites) {
          if (palette.size!==paletteSize) return;
          const key=canonicalShape(points,diameter);
          if (!representatives.has(key))
            representatives.set(key,measurements(points,[...palette].sort((x,y)=>x-y)));
          return;
        }
        const needed=sites-points.length;
        for (let j=0; j<=candidates.length-needed; j++) {
          const point=candidates[j];
          const paletteNext=new Set(palette);
          for (const p of points) paletteNext.add(squaredDistance(p,point));
          if (paletteNext.size>paletteSize) continue;
          const remaining=candidates.slice(j+1).filter(p=>squaredDistance(p,point)<=diameter);
          extend([...points,point],remaining,paletteNext);
        }
      }
      extend([start,finish],lens,new Set([diameter]));
    }
  }
  return [...representatives.values()];
}

const source = readFileSync(new URL("small-physical-spectra.jsonl",import.meta.url),"utf8");
const rows=source.trim().split("\n").map(s=>JSON.parse(s));
for (const [n,k,diameter] of [[12,6,16],[13,6,16],[14,7,13],[15,7,13],[16,7,13]]) {
  const computed=classify(diameter,n,k);
  const stored=rows.filter(s=>s.family==="triangular" && s.n===n && s.k===k);
  const byWord=new Map(stored.map(s=>[s.lex_word,s]));
  if (stored.length!==computed.length || byWord.size!==computed.length) throw Error("Class count");
  for (const r of computed) {
    const row=byWord.get(r.lex_word);
    if (!row || JSON.stringify(r.points)!==JSON.stringify(row.points) ||
        JSON.stringify(r.frequencies)!==JSON.stringify(row.frequencies) || r.rare!==row.rare)
      throw Error("Geometric representative or spectrum mismatch");
  }
  console.log(`n=${n}, k=${k}, D≤${diameter}: all ${stored.length} representative words reproduced.`);
}
