import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
import { physicalAdj } from '../capacity-price-cones/generate-price-forest.mjs';

const input = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
const all = input('sharp-hull-equality-tables.json');
const graph = physicalAdj();
const sum = a => a.reduce((s,x) => s+x, 0);
function decode(v,c) {
  const n=v.length, i=c%(n+1), full=Math.floor(c/(n+1));
  assert(Number.isInteger(c) && c>=0 && full<(1<<n) && !(full>>i&1));
  const y=v.map((x,j)=>2*x*((full>>j)&1));
  if (i<n) y[i]=sum(v)-sum(y);
  assert.equal(sum(y),sum(v));
  assert(y.every((a,j)=>a>=0 && a<=2*v[j]));
  return y;
}
function supportsFiveBlowup(rows,nb) {
  const union=rows.reduce((m,v)=>m|v.reduce((q,x,i)=>q|(x?1<<i:0),0),0);
  const byNeighborhood=new Map();
  for (let i=0;i<nb.length;i++) if (union>>i&1) {
    const key=nb[i]&union;
    byNeighborhood.set(key,(byNeighborhood.get(key)||0)|(1<<i));
  }
  const groups=[...byNeighborhood.values()];
  if (groups.length!==5) return false;
  for (const c of groups) {
    const site=31-Math.clz32(c&-c), neighbors=nb[site]&union;
    if ((neighbors&c)!==0) return false;
    const labels=groups.filter(b=>(b&neighbors)!==0);
    if (labels.length!==2 || labels.some(b=>(b&neighbors)!==b)) return false;
  }
  for (const row of rows) for (const c of groups) {
    assert.equal(5*sum(row.map((x,i)=>x*((c>>i)&1))),sum(row));
  }
  return true;
}
const results=[];
for (const {flag,tests} of all) {
  const p=input('sharp-joins-'+flag+'.json');
  const W=p.sharp.map(i=>p.extremeRays[i]),S=W.map(sum);
  const nb=p.sites.map(i=>p.sites.reduce((a,j,k)=>a|(((graph[i]>>j)&1)<<k),0));
  const good=[];
  let exactControls=0;
  for (const {strictPair,endpoint} of tests) {
    assert.equal(endpoint.length,W.length);
    const Y=W.map((w,i)=>decode(w,endpoint[i]));
    const D=Y.map(y=>nb.map(m=>sum(y.map((x,k)=>x*((m>>k)&1)))));
    for (let i=0;i<W.length;i++) for (let j=0;j<=i;j++) {
      let cost=0n;
      for (let k=0;k<nb.length;k++) cost+=BigInt(Y[i][k])*BigInt(D[j][k]);
      const slack=4n*BigInt(S[i])*BigInt(S[j])-25n*cost;
      assert(slack>=0n);
      if (i===strictPair[0]&&j===strictPair[1]) {
        assert(slack>0n);
        good.push([i,j]);
      }
      exactControls++;
    }
  }
  assert.equal(good.length,tests.length);
  let balanced=0,strict=0;
  const hist=Array.from({length:W.length+1},()=>[0,0]);
  for (let m=1;m<(1<<W.length);m++) {
    const rows=W.filter((_,j)=>(m>>j)&1);
    const physical=supportsFiveBlowup(rows,nb);
    const cheaper=good.some(([i,j])=>((m>>i)&1)&&((m>>j)&1));
    assert.notEqual(physical,cheaper);
    if (physical) {balanced++;hist[rows.length][0]++;} else {strict++;hist[rows.length][1]++;}
  }
  results.push({flag,balanced,strict,tests:tests.length,exactControls,byNumberOfPositiveGenerators:hist.slice(1)});
}
console.log(JSON.stringify(results,null,2));
