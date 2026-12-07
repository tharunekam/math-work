import fs from "node:fs";
import assert from "node:assert/strict";
import * as model from "./nine-rotation-core.mjs";
const here=new URL("./",import.meta.url),read=f=>JSON.parse(fs.readFileSync(new URL(f,here),"utf8"));
function modular(m){const bank=model.universe(m,9),B=model.certifyInjections(m,bank,model.exactArithmetic),p=m.modulus,z=bank.quadratic_nonresidue,M=x=>((x%p)+p)%p;
const add=(a,b)=>[M(a[0]+b[0]),M(a[1]+b[1])],sub=(a,b)=>[M(a[0]-b[0]),M(a[1]-b[1])],mul=(a,b)=>[M(a[0]*b[0]+z*a[1]*b[1]),M(a[0]*b[1]+a[1]*b[0])],pow=(a,k)=>{let e=1;while(k){if(k&1)e=M(e*a);a=M(a*a);k>>=1}return e},div=(a,k)=>mul(a,[pow(k,p-2),0]);const allowed=new Set;for(let n=1;n<=32*m.monic.length**2;n++)if(model.phi(n)<=4*m.monic.length)allowed.add(n);const max=Math.max(...allowed),cache=new Map;function possiblyTorsion(T){if(cache.has(String(T)))return cache.get(String(T));let last=[2,0],now=T;for(let k=1;k<=max;k++){if(allowed.has(k)&&now[0]===2&&!now[1]){cache.set(String(T),k);return k}const nxt=sub(mul(now,T),last);last=now;now=nxt;}cache.set(String(T),0);return 0}
const unresolved=[];const vertices=bank.points.filter(q=>!bank.oldRows.some(v=>!q.point[0][1]&&!q.point[1][1]&&q.point[0][0]===v[0]&&q.point[1][0]===v[1]));
for(let idx=0;idx<vertices.length;idx++){const item=vertices[idx];if(B.lift.has(JSON.stringify(item.point)))continue;const checks=[];for(const desc of item.descriptors){let [kind,i,j,da,db]=desc;if(kind!=="two")throw Error("unlifted exact center");let witness=null;for(const [pin,d] of [[i,da],[j,db]]){for(let a=0;a<10&&!witness;a++)for(let b=a+1;b<10&&!witness;b++){if(m.hues[m.matrix[a][b]]!==d)continue;const T=div(add(sub(item.row[a],item.row[b]),[M(m.hues[m.matrix[pin][b]]-m.hues[m.matrix[pin][a]]),0]),d);if(!possiblyTorsion(T))witness=[pin,a,b,T];}}checks.push(witness);}
unresolved.push({index:idx,descriptors:checks.length,unexcluded:checks.filter(x=>!x).length,w:checks});}return {word:m.word,p,candidates:unresolved,orders:[...allowed]};}
function allPairs(m,remainder){const bank=model.universe(m,9),p=m.modulus,z=bank.quadratic_nonresidue,M=x=>(x%p+p)%p,add=(a,b)=>[M(a[0]+b[0]),M(a[1]+b[1])],sub=(a,b)=>[M(a[0]-b[0]),M(a[1]-b[1])],mul=(a,b)=>[M(a[0]*b[0]+z*a[1]*b[1]),M(a[0]*b[1]+a[1]*b[0])],pow=(a,k)=>{let e=1;while(k){if(k&1)e=M(e*a);a=M(a*a);k>>=1}return e},div=(a,b)=>{const n=M(b[0]**2-z*b[1]**2);if(!n)throw Error("zero denominator");let ni=pow(n,p-2);return mul(a,[M(ni*b[0]),M(-ni*b[1])])};const allowed=new Set(remainder.orders),max=Math.max(...allowed),cache=new Map;function bad(t){let k=String(t);if(cache.has(k))return cache.get(k);let d=[2,0],q=t;for(let i=1;i<=max;i++){if(allowed.has(i)&&q[0]===2&&q[1]===0){cache.set(k,false);return false}const r=sub(mul(q,t),d);d=q;q=r}cache.set(k,true);return true}
const vs=bank.points.filter(q=>!bank.oldRows.some(v=>!q.point[0][1]&&!q.point[1][1]&&q.point[0][0]===v[0]&&q.point[1][0]===v[1]));const output=[];
for(const u of remainder.candidates.filter(q=>q.unexcluded)){const obs=vs[u.index];const D=Array.from({length:11},(_,i)=>Array.from({length:11},(_,j)=>i===10&&j===10?[0,0]:i===10?obs.row[j]:j===10?obs.row[i]:[m.hues[m.matrix[i][j]],0]));const groups=new Map;for(let i=0;i<11;i++)for(let j=i+1;j<11;j++){let key=String(D[i][j]);if(!groups.has(key))groups.set(key,[]);groups.get(key).push([i,j])}
if(groups.size!==9)throw Error("slack must be treated separately");let w=null;
for(const pairs of groups.values())for(let a=0;a<pairs.length&&!w;a++)for(let b=0;b<a&&!w;b++){const [i,j]=pairs[a],[k,l]=pairs[b],t=div(sub(add(D[j][k],D[i][l]),add(D[j][l],D[i][k])),D[i][j]);if(bad(t))w={edges:[i,j,k,l],trace:t}}output.push([u.index,w]);}
return output;}
const cases=read("../nine-labels/inputs.json").filter(r=>r.word===63||r.word===139), first=cases.map(modular);
const second=cases.map(m=>({word:m.word,entries:allPairs(m,first.find(q=>q.word===m.word))}));
assert.deepEqual(first,read("descriptor-torsion-obstructions.json"));
assert.deepEqual(second,read("saturated-torsion-obstructions.json"));
assert(second.every(s=>s.entries.every(([,proof])=>proof!==null)));
console.log(JSON.stringify({unresolved_candidates:first.reduce((x,r)=>x+r.candidates.length,0),
 descriptor_witnesses:first.reduce((x,r)=>x+r.candidates.filter(y=>!y.unexcluded).length,0),
 cap_nine_witnesses:second.reduce((x,r)=>x+r.entries.length,0)}));
