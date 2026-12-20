'use strict';

// Positive ranks through 45 keep every tested three-term sum exactly representable.
function phaseGeometry(rank, values) {
  const period = 2 ** rank;
  if (!Number.isSafeInteger(period) || rank < 1 || rank > 45) throw Error('rank');
  const sorted = [...values].sort((a, b) => a - b);
  const residues = new Set(sorted);
  if (!sorted.length || sorted.length !== residues.size ||
      sorted.some(x => !Number.isSafeInteger(x) || x < 0 || x >= period)) throw Error('residue');
  const mod = n => (n % period + period) % period;

  const diff = new Map;
  for (const x of sorted) for (const y of sorted) {
    if (x === y) continue;
    const d = mod(y - x);
    diff.set(d,(diff.get(d) || 0) + 1);
  }
  const rectangleKeys = new Set;
  const triples = [];
  for (const x of sorted) for (const d of diff.keys()) {
    if (residues.has(mod(x+d)) && residues.has(mod(x+2*d))) triples.push([x,d]);
    if (!residues.has(mod(x+d))) continue;
    for (const e of diff.keys()) {
      const vertices = [x,mod(x+d),mod(x+e),mod(x+d+e)].sort((a,b)=>a-b);
      if (vertices.every(v=>residues.has(v)) && new Set(vertices).size===4) {
        const sides = [Math.min(d,period-d),Math.min(e,period-e)].sort((a,b)=>a-b);
        rectangleKeys.add(JSON.stringify([vertices,sides]));
      }
    }
  }
  // Independent enumeration through equal unordered endpoint sums. Equal
  // sums on four distinct vertices select the two diagonals of a rectangle.
  const diagonalKeys = new Set;
  for (let i=0;i<sorted.length;i++) for(let j=i+1;j<sorted.length;j++)
    for(let k=j+1;k<sorted.length;k++) for(let l=k+1;l<sorted.length;l++) {
      const vertices = [sorted[i],sorted[j],sorted[k],sorted[l]];
      for (const [a,b,c,e] of [[0,1,2,3],[0,2,1,3],[0,3,1,2]]) {
        if (mod(vertices[a]+vertices[b]-vertices[c]-vertices[e])) continue;
        const sides = [vertices[c]-vertices[a],vertices[e]-vertices[a]]
          .map(mod).map(n=>Math.min(n,period-n)).sort((n,m)=>n-m);
        diagonalKeys.add(JSON.stringify([vertices,sides]));
      }
    }
  if (JSON.stringify([...diagonalKeys].sort())!==JSON.stringify([...rectangleKeys].sort())) {
    throw Error('independent rectangle mismatch');
  }
  function boxBound(precision) {
    const memo=new Map;
    function dimension(set) {
      const key=set.join(',');
      if (memo.has(key)) return memo.get(key);
      let best=0;
      const contains=new Set(set);
      for (const h of diff.keys()) {
        if(h%(2**precision)===0)continue;
        const next=set.filter(x=>contains.has(mod(x+h)));
        if(!next.length)continue;
        // This full subset supports repetitions of the same nonzero direction.
        if(next.length===set.length)return Infinity;
        best=Math.max(best,1+dimension(next));
      }
      memo.set(key,best);
      return best;
    }
    const v=dimension(sorted);
    return Number.isFinite(v) ? v : 'unbounded';
  }
  const hist={};
  for(const count of diff.values()) hist[count]=(hist[count]||0)+1;
  const largestCosets=[];
  for(let u=0;u<=rank;u++) {
    const bucket=new Map;
    for(const x of sorted) {
      const c=x%(2**u);
      bucket.set(c,1+(bucket.get(c)||0));
    }
    largestCosets.push(Math.max(...bucket.values()));
  }
  return {rank,period,phases:sorted,triple_count:triples.length,
    nonzero_difference_multiplicities:hist,rectangles:[...rectangleKeys].sort().map(JSON.parse),
    maximum_directions_nonzero_modulo_2_to_precision:Array.from({length:rank+1},(_,q)=>boxBound(q)),
    largest_coset_populations:largestCosets};
}
if (typeof module!=='undefined') {
  module.exports={phaseGeometry};
  if(require.main===module) {
    const receipt=JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8'));
    const r=Number(process.argv[3]);
    if(!Number.isInteger(r)) throw Error('supply rank after receipt path');
    const row=receipt.results?.find(s=>s.rank===r);
    const values=row?.residues || (receipt.maximum_rank===r ? receipt.result.admissible_half_size_residues : undefined);
    if(!Array.isArray(values)) throw Error('rank absent from receipt');
    process.stdout.write(JSON.stringify(phaseGeometry(r,values),null,2)+'\n');
  }
}
