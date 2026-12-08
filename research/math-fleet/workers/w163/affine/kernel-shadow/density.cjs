"use strict";
function auditDensity(){
 const bit=(x,i)=>Number(x>>BigInt(i)&1n), unit=i=>1n<<BigInt(i);
 const pop=x=>{let s=0;while(x){x&=x-1;s++}return s};
 const rankBasis=rows=>{let p=new Map();for(let x of rows)while(x){let i=x.toString(2).length-1;if(p.has(i))x^=p.get(i);else{p.set(i,x);break}}return p};
 const rank=rows=>rankBasis(rows).size;
 const counts={exhaustiveSets:0,randomSets:0,monomialColumns:0,pairIncidenceChecks:0,downsetChecks:0,matchingChecks:0,degeneracyChecks:0};
 let seed=20261208;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 function test(r,X){
  let N=1<<r, m=r*(r-1)/2, order=Array.from({length:N},(_,i)=>i).sort((a,b)=>pop(a)-pop(b)||a-b);
  let pts=[...new Set(X)].sort((a,b)=>a-b);
  if(!pts.includes(0)||Array.from({length:r},(_,i)=>1<<i).some(x=>!pts.includes(x)))throw Error("basis absent");
  let piv=new Map(),chosen=new Set();
  for(let mask of order){let v=pts.reduce((z,x,j)=>z|((x&mask)===mask?unit(j):0n),0n);counts.monomialColumns++;while(v){let k=v.toString(2).length-1;if(piv.has(k))v^=piv.get(k);else{piv.set(k,v);chosen.add(mask);break}}}
  if(chosen.size!==pts.length)throw Error("evaluation rank");
  for(let a of chosen)for(let j=0;j<r;j++)if(a>>j&1){if(!chosen.has(a^(1<<j)))throw Error("not a downset");counts.downsetChecks++}
  const edges=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)edges.push([i,j]);
  let h=rank(pts.map(x=>edges.reduce((z,[i,j],k)=>z|((x>>i&1)&&(x>>j&1)?unit(k):0n),0n)));
  if(h!==edges.filter(([i,j])=>chosen.has((1<<i)|(1<<j))).length)throw Error("pair-incidence dimension");
  counts.pairIncidenceChecks++;
  let missing=edges.filter(([i,j])=>!chosen.has((1<<i)|(1<<j)));
  let memo=new Map();function matching(mask){if(!mask)return 0;if(memo.has(mask))return memo.get(mask);let i=0;while(!(mask>>i&1))i++;let best=matching(mask^(1<<i));for(let [a,b] of missing){let j=a===i?b:b===i?a:-1;if(j>=0&&(mask>>j&1))best=Math.max(best,1+matching(mask^(1<<i)^(1<<j)))}memo.set(mask,best);return best}
  let nu=matching(N-1);
  if(BigInt(pts.length)*(4n**BigInt(nu))>BigInt(N)*(3n**BigInt(nu))||m-h>2*nu*(r-1))throw Error("matching density bound");
  counts.matchingChecks++;
  let g=edges.filter(([i,j])=>chosen.has((1<<i)|(1<<j)));
  let remaining=new Set(Array.from({length:r},(_,i)=>i)),deg=0;
  while(remaining.size){let a=[...remaining].map(v=>[v,g.filter(([i,j])=>i===v&&remaining.has(j)||j===v&&remaining.has(i)).length]).sort((a,b)=>a[1]-b[1])[0];deg=Math.max(deg,a[1]);remaining.delete(a[0])}
  if(deg*(deg+1)/2>h||pts.length>1+r*2**deg)throw Error("degeneracy cardinality bound");
  counts.degeneracyChecks++;
 }
 for(let r=2;r<=4;r++){
  let base=[0,...Array.from({length:r},(_,i)=>1<<i)],others=Array.from({length:1<<r},(_,i)=>i).filter(x=>!base.includes(x));
  for(let mask=0;mask<1<<others.length;mask++){test(r,[...base,...others.filter((x,j)=>mask>>j&1)]);counts.exhaustiveSets++}
 }
 for(let r=5;r<=9;r++){
  let N=1<<r,base=[0,...Array.from({length:r},(_,i)=>1<<i)];
  for(let j=0;j<70;j++){let cutoff=rand()%256;test(r,[...base,...Array.from({length:N},(_,i)=>i).filter(()=>rand()>>>24<cutoff)]);counts.randomSets++}
  for(let s=1;s<r;s++){test(r,[...base,...Array.from({length:1<<s},(_,i)=>i)]);counts.randomSets++}
 }
 return counts;
}
if(require.main===module)console.log(JSON.stringify(auditDensity()));
module.exports=auditDensity;
