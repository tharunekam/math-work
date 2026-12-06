import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";

function fraction(a, b) {
  assert.ok(a >= 0n && b > 0n);
  let x = a, y = b;
  while (y !== 0n) [x, y] = [y, x % y];
  return [String(a/x), String(b/x)];
}

function pointMinimum(poly, cells, root, coefficients, graph) {
  const beta = coefficients.map(BigInt);
  assert.ok(beta.length === 10 && beta.every(x => x > 0n));
  const vertices = cells[root].map(i => poly.vertices[i]);
  const denominator = 2n * BigInt(poly.scale) * beta.reduce((a,b) => a+b, 0n);
  const capacity = Array.from({length:10}, (_,j) =>
    2n * beta.reduce((sum, weight, i) => sum + weight * BigInt(vertices[i][j]), 0n));
  assert.equal(capacity.reduce((a,b)=>a+b,0n), denominator);
  const mass = denominator / 2n;
  let best, selected, candidates = 0;
  for (let mask=0; mask < 2**10; mask++) {
    const half = capacity.map((w,i) => mask & (1<<i) ? w : 0n);
    const remaining = mass - half.reduce((a,b) => a+b, 0n);
    if (remaining < 0n) continue;
    for (let j=0; j<10; j++) {
      if ((mask & (1<<j)) || remaining > capacity[j]) continue;
      half[j] = remaining;
      const cost = graph.reduce((sum,[u,v])=>sum+2n*half[u]*half[v],0n);
      candidates++;
      if (best === undefined || cost < best) {
        best = cost;
        selected = half.slice();
      }
      half[j] = 0n;
    }
  }
  assert.ok(best !== undefined && 25n*best < denominator**2n);
  assert.equal(selected.reduce((a,b)=>a+b,0n),mass);
  assert.ok(selected.every((x,i) => x >= 0n && x <= capacity[i]));
  return {root, minimum:fraction(best,denominator**2n),
    l1Radius:fraction(2n*(denominator**2n - 25n*best),25n*denominator**2n),
    denominator:String(denominator), capacities:capacity.map(String), half:selected.map(String),
    extremeCandidates:candidates};
}

function separation(record, donors, facets, automorphisms) {
  const capacity = record.capacities.map(BigInt);
  const den = BigInt(record.denominator);
  let smallest;
  let tested = 0;
  for (const perm of automorphisms) {
    const image = perm.map(i => capacity[i]);
    for (const id of donors) {
      let best;
      for (const row of facets[id]) {
        const violation = -row.coeff.reduce((sum,a,j) => sum + a*image[j],0n);
        if (violation <= 0n) continue;
        if (!best || violation*best[1] > best[0]*row.norm) best=[violation,row.norm];
      }
      assert.ok(best, "A witness belongs to a whole donor");
      if (!smallest || best[0]*smallest[1] < smallest[0]*best[1]) smallest = best;
      tested++;
    }
  }
  const separationRadius=fraction(smallest[0],2n*smallest[1]*den);
  const [a,b] = record.l1Radius.map(BigInt);
  const [c,d] = separationRadius.map(BigInt);
  return {wholeDonorsTested:donors.length, transformedTests:tested, separationRadius,
    certifiedRadius:a*d < c*b ? record.l1Radius : separationRadius};
}

export function verifyNeighborhoods(poly, cells, rawFacets, automorphisms, witnessTable) {
  const hard = new Set(Object.keys(witnessTable).map(Number));
  const donors = cells.map((_,i)=>i).filter(i=>!hard.has(i));
  assert.equal(hard.size,59);
  assert.equal(donors.length,947);
  const graph=poly.graphs.find(g=>g.key===poly.target).edges;
  const edgeSet=new Set(graph.map(([i,j])=>[Math.min(i,j),Math.max(i,j)].join(",")));
  for (const perm of automorphisms) {
    assert.deepEqual(perm.slice().sort((a,b)=>a-b),Array.from({length:10},(_,i)=>i));
    for (const [u,v] of graph) assert.ok(edgeSet.has([Math.min(perm[u],perm[v]),Math.max(perm[u],perm[v])].join(",")));
  }
  assert.equal(automorphisms.length,4);
  const facets = rawFacets.map(rows => rows.map(row => ({
    coeff:row.map(BigInt), norm:BigInt(Math.max(...row.map(x=>Math.abs(x))))
  })));
  for (const id of donors) for (const row of facets[id]) {
    assert.ok(row.norm>0n);
    for (const v of cells[id]) {
      assert.ok(row.coeff.reduce((sum,a,j)=>sum+a*BigInt(poly.vertices[v][j]),0n)>=0n);
    }
  }
  return [...hard].sort((a,b)=>a-b).map(root => {
    const point=pointMinimum(poly,cells,root,witnessTable[root].weights,graph);
    return {...point,...separation(point,donors,facets,automorphisms)};
  });
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url),"utf8"));
  const result = verifyNeighborhoods(read("../polytope.json"),read("../triangulation.json").simplices,
    read("../simplex-facet-forms.json"),read("../symmetry-cover.json").automorphisms,
    read("../symmetry-947/certificate.json").witnesses);
  assert.deepEqual(result,read("./verified.json"));
  console.log(JSON.stringify({regions:result.length, transformedDonors:result.reduce((s,r)=>s+r.transformedTests,0)}));
}
