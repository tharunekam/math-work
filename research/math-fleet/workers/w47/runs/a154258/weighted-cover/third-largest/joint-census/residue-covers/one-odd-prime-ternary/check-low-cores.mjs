import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {commonPhaseBounds,commonCensus,targetedCore} from '../verify-weight12-multisheet.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const source=read('mixed-cores.json'),T0=read('../weight12-small-windows/recognized-true-periods.json');
const groups=Array.from({length:6},(_,i)=>read('../weight12-unknown-support/parts-'+i+'.json')).flat()
  .map(g=>({true_period:g.period,free:g.free,min_bound:g.cutoff}));
assert.equal(groups.length,586);
function gcd(a,b){return b?gcd(b,a%b):a;}
for(const [key,x] of Object.entries(source)){const q=Number(key),J=q===1?9:Math.min(9,11-(q-1)/2);
 assert.equal(x.J,J);assert.equal(x.M,2*q*3**9);assert.equal(x.M%x.K,0);
 const supported=t=>{const d=t/gcd(t,6);return 2*3**9%d===0||2*q*3**J%d===0;};
 const T=Object.fromEntries(Object.entries(T0).filter(([_,t])=>supported(t))),ps=Object.keys(T);
 const rem=groups.flatMap((g,i)=>supported(g.true_period)?[i]:[]);
 const sums=commonCensus({cases:{[x.M]:{groups:rem}}},{cases:{[x.M]:{ps}},parts:groups},T,commonPhaseBounds(T,192))[x.M];
 const sub=ps.filter(p=>6*x.K%T[p]===0);
 for(const s of x.parities){const b=s.parity,r=targetedCore(x.K,b,sub,T,s.required,1000,Infinity);
  assert.equal(r.verdict,true);assert.equal(r.nodes,s.nodes);
  const outer=BigInt(sums.sums[b])-sub.reduce((a,p)=>a+BigInt(sums.pieces[p][b]),0n);
  assert.equal(String(outer),s.outside);assert.equal(s.total,sums.total);
  assert.equal(String(BigInt(s.required+1)*BigInt(x.M/x.K)**2n-outer),s.base);
  console.log(JSON.stringify({q,parity:b,nodes:r.nodes,base:s.base,total:s.total}));
 }
}
