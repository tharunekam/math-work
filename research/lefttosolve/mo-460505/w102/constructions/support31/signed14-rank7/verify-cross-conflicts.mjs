import fs from 'node:fs';
import assert from 'node:assert/strict';
const graph=JSON.parse(fs.readFileSync('graph14-4.json','utf8'));
const F=['1112121','1112212','1121112','1121221','1211111','1211222','1222122','1222211'].map(s=>[...s].map(Number));
const a=[1,2,1,2,2,1,2,1];
const mod=x=>(x%3+3)%3;
const norm=v=>{let x=v.map(mod);let k=x.find(t=>t!==0)||0;return x.map(t=>mod(k*t)).join('')};
const add=(p,q,k)=>norm([...p].map((x,i)=>+x+k*+q[i]));
const image=v=>norm(F.map((f,i)=>a[i]*f.reduce((s,x,j)=>s+x*v[j],0)));
const R=[...Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>+(i===j))),...graph[3][1]].map(image);
const sec=(p,q)=>[add(p,q,1),add(p,q,-1)];
const E=new Set();for(let i=0;i<14;i++)for(let j=i+1;j<14;j++)for(const p of sec(R[i],R[j])){assert(!E.has(p)&&!R.includes(p));E.add(p)}
assert.equal(E.size,182);
function* comb(arr,k,i=0,p=[]){if(k===0){yield p;return;}for(let j=i;j<=arr.length-k;j++)yield*comb(arr,k-1,j+1,[...p,arr[j]])}
const P=[];for(let n=1;n<6561;n++){const v=n.toString(3).padStart(8,'0');if([...v].reduce((s,x)=>s+ +x,0)%3===0&&v===norm([...v].map(Number)))P.push(v)}assert.equal(P.length,1093);
const X=P.filter(p=>!E.has(p)&&!R.includes(p));assert.equal(X.length,897);
const records=JSON.parse(fs.readFileSync('qmissing-all.json','utf8'));
const byQ=new Map(records.map(r=>[r.q.map(v=>v.join('')).join('/'),r]));assert.equal(byQ.size,154);
const hist=new Map();let domains=0,maskChecks=0,edgeChecks=0;
for(const I of comb([0,1,2,3,4,5,6,7],4)){
 const U=P.filter(p=>[...p].every((x,j)=>x==='0'||I.includes(j)));assert.equal(U.length,13);
 const eligible=U.filter(p=>X.includes(p));
 for(const Q of comb(eligible,4)){
  if([...comb(Q,3)].some(([p,q,r])=>sec(p,q).includes(r)))continue;
  domains++;const rec=byQ.get(Q.join('/'));assert(rec);byQ.delete(Q.join('/'));
  // Independent graph: all pairs of cross edges with different Q endpoints. A common
  // nonshort secant point makes their distinct hosts impossible. No use of R-pair labels.
  const edges=[];const adjacency=Array.from({length:56},()=>[]);
  const S=Q.flatMap(q=>R.map(r=>sec(q,r)));
  for(let u=0;u<56;u++)for(let v=u+1;v<56;v++)if(Math.floor(u/14)!==Math.floor(v/14)){
   edgeChecks++;if(S[u].some(p=>S[v].includes(p))){edges.push([u,v]);adjacency[u].push(v);adjacency[v].push(u)}
  }
  assert.deepEqual(edges,rec.edges);
  const components=[];const seen=new Set();for(let u=0;u<56;u++)if(adjacency[u].length&&!seen.has(u)){
   let C=[u];seen.add(u);for(let i=0;i<C.length;i++)for(const v of adjacency[C[i]])if(!seen.has(v)){seen.add(v);C.push(v)}
   components.push(C);
  }
  const ne=U.filter(p=>E.has(p)).length;assert.equal(ne,rec.secants);
  const types=components.map(C=>[C.length,C.reduce((s,u)=>s+adjacency[u].length,0)/2]).sort((x,y)=>x[0]-y[0]);
  if(ne===7){assert.equal(components.length,16);assert(types.every(([n,e])=>n===2&&e===1));}
  else {assert.equal(ne,9);assert.equal(components.length,12);assert.equal(types.filter(([n,e])=>n===2&&e===1).length,6);assert.equal(types.filter(([n,e])=>n===4&&e===3).length,6);assert(components.every(C=>C.every(u=>adjacency[u].length<=2)));}
  for(let mask=0;mask<16;mask++){
   let count=0;
   for(const C of components){const A=C.filter(u=>mask>>Math.floor(u/14)&1);let best=A.length;
    for(let k=0;k<2**A.length;k++){
     const V=new Set(A.filter((u,i)=>k>>i&1));
     if(edges.every(([u,v])=>!A.includes(u)||!A.includes(v)||V.has(u)||V.has(v)))best=Math.min(best,V.size);
    }
    count+=best;
   }
   assert.equal(count,rec.mvc[mask]);maskChecks++;
  }
  const key=JSON.stringify([ne,rec.mvc[15],components.length]);hist.set(key,(hist.get(key)||0)+1);
 }
}
assert.equal(byQ.size,0);assert.equal(domains,154);assert.equal(maskChecks,2464);assert.deepEqual([...hist].sort(),[['[7,16,16]',126],['[9,18,12]',28]]);
console.log('K4 QUADRANGLES',domains,'CROSS-PAIR COMPARISONS',edgeChecks,'POSITIVE-SUBSET COVER CHECKS',maskChecks);console.log([...hist].sort());
