import { readFileSync } from "node:fs";

function smallDivisors(n) {
  const values=[];
  for(let i=1;i*i<=n;++i) if(n%i===0) {
    values.push(i);
    if(i*i!==n) values.push(n/i);
  }
  return values;
}

function replay(source) {
  const coefficients = [...source.matchAll(/\(\.node (\d+) \(\d+,\d+,\d+,\d+\)/g)]
    .map(hit=>BigInt(hit[1]));
  if(coefficients.length!==13824) throw Error("Unexpected number of original certificate entries");
  const D=278460n, limit=3101765942n;
  const indices=coefficients.filter(n=>n>1n && n<=D*limit+1n).map(n=>(n-1n)/D);
  const rows=[];
  for(const s of smallDivisors(Number(D)).filter(s=>s%5===0).sort((a,b)=>a-b)) {
    const S=BigInt(s), C=(D+S)/5n, w=1n+D/S;
    const ds=smallDivisors(Number(C)).map(BigInt);
    const reps=ds.concat(ds.map(d=>S*d));
    let checked=0, comparisons=0;
    for(const k of indices) {
      if(k>(w+1n)*C) continue;
      ++checked;
      const m=S*k-1n;
      for(const a of reps) for(const b of reps) {
        ++comparisons;
        if((a+b)%m===0n || (a+w*b)%m===0n) throw Error("Unexpected representative pair");
      }
    }
    rows.push({scale:s,indices:checked,ordered_pairs:comparisons});
  }
  return {original_keys:coefficients.length,small_nonunit_keys:indices.length,
    scale_index_cases:rows.reduce((a,r)=>a+r.indices,0),
    exact_ordered_pairs:rows.reduce((a,r)=>a+r.ordered_pairs,0),rows};
}

console.log(JSON.stringify(replay(readFileSync(process.argv[2],"utf8")),null,2));
