import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {blocks,physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {pentagonParts} from './weighted-pentagon-menu.mjs';
const seed=JSON.parse(readFileSync(new URL('price-forest.json',import.meta.url))),nb=blocks({sites:seed.sites},physicalAdj()).nb;
const sum=v=>v.reduce((s,x)=>s+x,0),dot=(x,y)=>x.reduce((s,a,i)=>s+a*y[i],0),hash=b=>createHash('sha256').update(b).digest('hex');
function decode(v,code){
 const n=v.length;assert.ok(Number.isSafeInteger(code)&&code>=0);
 const m=Math.floor(code/(n+1)),p=code%(n+1);assert.ok(m<2**n);
 const y=v.map((a,k)=>(m>>k&1)?2*a:0);
 if(p<n){assert.equal(m>>p&1,0);y[p]=sum(v)-sum(y);assert.ok(y[p]>0&&y[p]<2*v[p]);}
 assert.equal(sum(y),sum(v));assert.ok(y.every((a,k)=>0<=a&&a<=2*v[k]));return y;
}
export function verifyExclusions(cases,certs,owner=null){
 const out={original_price_charts:cases.length,zero_diagonal_corners:0,nonpentagon_exclusions:0,alternative_lotteries:0,alternative_pair_controls:0,strict_charts:0};
 assert.equal(cases.length,certs.length);
 for(let at=0;at<cases.length;at++){
  const r=cases[at],p=certs[at];assert.equal(r.kind,'entry');assert.deepEqual(p.open,[]);
  const V=r.vertices,S=V.map(sum),E=V.map(()=>new Set()),bad=V.flatMap((v,i)=>pentagonParts(v,nb)?[]:[i]);
  for(const [i,j] of r.contacts){assert.ok(i>j&&j>=0&&i<V.length&&!E[i].has(j));E[i].add(j);E[j].add(i);}
  assert.deepEqual(r.nonbalanced,bad);
  if(p.boundary===true){
   assert.ok(Number.isInteger(owner)&&owner>0);assert.deepEqual(p.records,[]);
   for(const v of V)assert.equal(5*v.reduce((a,x,k)=>a+(owner>>k&1)*x,0),2*sum(v));
   out.zero_diagonal_corners+=V.length;out.boundary_charts=(out.boundary_charts||0)+1;continue;
  }
  assert.deepEqual(p.records.map(q=>q.i).sort((a,b)=>a-b),bad);
  const excluded=new Set();
  out.zero_diagonal_corners+=V.length;out.nonpentagon_exclusions+=bad.length;
  if(!V.length||bad.length===V.length)out.strict_charts++;
  for(const rec of p.records){
   const i=rec.i,T=[i,...E[i]].filter(k=>!rec.after||!excluded.has(k)).sort((a,b)=>a-b);
   function check(T,policy){
    assert.deepEqual(Object.keys(policy).map(Number).sort((a,b)=>a-b),T);
    const D=new Map(),Y=new Map();for(const j of T){const y=decode(V[j],policy[j]);Y.set(j,y);D.set(j,nb.map(r=>y.reduce((u,a,k)=>u+a*((r>>k)&1),0)));}
    for(const a of T)for(const b of T)if(a===b||(a>b&&E[a].has(b))){
     const d=4n*BigInt(S[a])*BigInt(S[b])-25n*Y.get(a).reduce((t,x,k)=>t+BigInt(x)*BigInt(D.get(b)[k]),0n);
     assert.ok(d>=0n);if(a===i&&b===i)assert.ok(d>0n);
     out.alternative_pair_controls++;
    }
    out.alternative_lotteries++;
   }
   if(rec.policy)check(T,rec.policy);else{
    const seen=new Set();
    function visit(t){
     const key=t.join(',');if(seen.has(key))return;
     const q=rec.subsets[key];assert.ok(q&&t.includes(i));seen.add(key);
     if(q.policy)check(t,q.policy);else{
      const [a,b]=q.apart;assert.ok(a!==b&&t.includes(a)&&t.includes(b)&&!E[a].has(b));
      visit(t.filter(k=>k!==a));visit(t.filter(k=>k!==b));
     }
    }
    visit(T);assert.equal(seen.size,Object.keys(rec.subsets).length);
   }
   excluded.add(i);
  }
 }
 return out;
}
if(process.argv[1]===new URL(import.meta.url).pathname){
 const [contact,certificate]=process.argv.slice(2),a=readFileSync(contact),b=readFileSync(certificate),r=JSON.parse(a);
 const out=verifyExclusions(r.contact,JSON.parse(b),r.I);
 console.log(JSON.stringify({signed_root:r.j,owner:r.I,physical_data_sha256:hash(a),certificate_sha256:hash(b),...out}));
}
