'use strict';

const rows = [
  [79873,524287,852031,1039917313,141928988671,1099376361463],
  [223,852031,1048447,1039917313,83752751101,397156531711,1451917058047],
  [852031,1048447,1039917313,83752751101,397156531711,1167320809471],
];
const bases = [1238926361552897n,
  93461639715357977769163558199606896584051237541638188580280321n];
const wordMod = 1n << 64n;
const squareMod = 4n * wordMod;

function scores(base, tips) {
  let supports = [1n];
  for (const tip of tips) supports=supports.concat(supports.map(d=>d*BigInt(tip)));
  const largest=supports.map(()=>0);
  let x=base%squareMod;
  for(let v=0;v<68;v++){
    const k=(x+3n)/4n;
    for(let i=0;i<supports.length;++i) {
      const residue=(k+supports[i])%wordMod;
      if(residue===0n)throw Error('valuation reached cutoff');
      const val=(residue & -residue).toString(2).length-1;
      if(val>largest[i])largest[i]=val;
    }
    const next=x*x%squareMod;
    if(next===x)return largest;
    x=next;
  }
  throw Error('orbit did not terminate');
}

for (const [i,tips] of rows.entries()) {
  const [f,p]=bases.map(b=>scores(b,tips));
  let best=0;
  for(let a=0;a<f.length;a++)for(let b=0;b<p.length;b++) {
    if((a&b)===0)best=Math.max(best,f[a]+p[b]);
  }
  const result={row:i+1,choices:f.length,f:Math.max(...f),p:Math.max(...p),disjoint:best};
  if (best!==[37,26,29][i])throw Error('unexpected sharp pair');
  console.log(JSON.stringify(result));
}
