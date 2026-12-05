import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function automorphismOrbits(rows) {
 const n=rows.length,V=rows.map((_,i)=>i),bit=(r,i)=>r>>i&1,degree=rows.map(r=>V.filter(j=>bit(r,j)).length);
 const perm=Array(n).fill(-1),autos=[];function extend(used,assigned) {
  if(assigned.length===n){autos.push([...perm]);return}
  let best=null,choices=[];
  for(const i of V)if(perm[i]===-1){
   const c=V.filter(v=>!bit(used,v)&&degree[i]===degree[v]&&assigned.every(k=>bit(rows[i],k)===bit(rows[v],perm[k])));
   if(best===null||c.length<choices.length){best=i;choices=c;if(!c.length)break}
  }
  for(const v of choices){perm[best]=v;extend(used|(1<<v),assigned.concat(best));perm[best]=-1}
 }
 extend(0,[]);const out=[],touched=new Set();for(const i of V)if(!touched.has(i)){const o=[...new Set(autos.map(p=>p[i]))].sort((a,b)=>a-b);o.forEach(v=>touched.add(v));out.push(o)}
 if(JSON.stringify(out)!==JSON.stringify([[0,3,11,12],[1,2,7,10],[4],[5,6,8,9]])||autos.length!==8)throw Error('Original automorphism orbits');
 return autos;
}

function verifyNoninvariant(rows,perms) {
 const V=rows.map((_,i)=>i),edge=V.flatMap(i=>V.filter(j=>i<j&&(rows[i]>>j&1)).map(j=>[i,j]));
 const o=[[0,3,11,12],[1,2,7,10],[4],[5,6,8,9]],sum=a=>a.reduce((l,x)=>l+x,0);
 const mass=(w,F)=>sum(w.map((x,i)=>(F>>i&1)*x)),energy=x=>sum(edge.map(([i,j])=>x[i]*x[j]));
 const ps=[[368,9,1],[428,10,4]],all=new Set;
 for(const p of perms)for(const [F,v] of ps)all.add([V.reduce((a,i)=>F>>i&1?a|(1<<p[i]):a,0),p[v]].join(','));
 if(all.size!==12)throw Error('policy translates');
 function selected(w,W,F,p){const s=w.map((x,i)=>(F>>i&1)*2*x);s[p]=W-sum(s);if(s[p]<0||s[p]>2*w[p])throw Error('infeasible');return s}
 let seed=557541,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%n};
 const W=8000;let trials=0,asymmetric=0,linearFails=0,atMax=0,maxDistance=0;
 for(let trial=0;trial<500;trial++){
   const a=rnd(101),center=V.map(i=>o[0].includes(i)?a:o[1].includes(i)?800-a:i===4?800:1000);
   const w=[...center],transported=trial<26?200:rnd(201);let moved=0;
   while(moved<transported){let i=rnd(13),j=rnd(13);if(i===j||!w[i])continue;const n=Math.min(w[i],transported-moved,1+rnd(130));w[i]-=n;w[j]+=n;moved+=n}
   const r2=sum(w.map((x,i)=>Math.abs(x-center[i])));if(r2>400||sum(w)!==W)throw Error('radius');
   const u4=Array(13).fill(0);for(const block of o)for(const i of block)u4[i]=sum(block.map(j=>w[j]))*4/block.length;
   const deviation8=sum(w.map((x,i)=>Math.abs(4*x-u4[i])));
   if(2*deviation8>12*r2)throw Error('projection distortion');
   let avg=0,lowest=Infinity;
   for(const p of perms)for(const [F,v,k] of ps){const en=energy(selected(p.map(i=>w[i]),W,F,v));avg+=k*en;lowest=Math.min(lowest,en);}
   const d4=u4[5]; // both d4 and 4W use the original integer weighting scale
   // Average energy = avg/(160 W^2). The distance correction is deviation8^2/(128 W^2).
   // Multiply the bound by 640 W^2 to keep every comparison integral.
   if(4*avg>12*W*W-12*(2*d4-W)**2+5*deviation8**2)throw Error('quadratic average bound');
   if(12800*lowest>249*4*W*W)throw Error('closed full-dimensional tube');
   if(40*r2===2*W)atMax++;
   if(deviation8)asymmetric++;
   if(400*r2>2*W)linearFails++;
   maxDistance=Math.max(maxDistance,r2);trials++;
 }
 return {trials,noninvariantTrials:asymmetric,distinctOriginalPolicies:all.size,maximumTotalVariationNumerator:maxDistance,maximumTotalVariationDenominator:2*W,trialsAtFullRadius:atMax,trialsBeyondLinearGuarantee:linearFails};
}

const guard=readFileSync(new URL('../../c00-sharpness/C00PrimitiveGuard.lean', import.meta.url),'utf8');
if (createHash('sha256').update(guard).digest('hex')!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b') throw Error('original graph digest');
const table=guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0];
const rows=[...table.matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
console.log(JSON.stringify(verifyNoninvariant(rows,automorphismOrbits(rows)),null,2));
