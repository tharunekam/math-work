import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
const cert=JSON.parse(readFileSync(new URL("stripe-720-arbitrary-affine-peel.json",import.meta.url),"utf8"));
const X=cert.cutoff,spf=new Uint32Array(X+1);
for(let i=2;i<=X;i++)if(!spf[i]){
  spf[i]=i;if(i*i<=X)for(let j=i*i;j<=X;j+=i)if(!spf[j])spf[j]=i;
}
function pow(a,e,p){let z=1;for(;e;e=Math.floor(e/2)){
  if(e%2)z=z*a%p;a=a*a%p;
}return z;}
function joint(p){
  let e=p-1;for(let t=e;t>1;){
    const q=spf[t];while(t%q===0)t/=q;
    while(e%q===0 && pow(2,e/q,p)===1 && pow(3,e/q,p)===1)e/=q;
  }return e;
}

const pool=[];
for(let p=5;p<=X;p+=2){
  if(spf[p]!==p)continue;
  const e=joint(p);let rough=e;
  for(const t of cert.low_coordinates)while(rough%t===0)rough/=t;
  if(rough===1)continue;
  const low=e/rough,qs=[];
  while(rough>1){const t=spf[rough];qs.push(t);while(rough%t===0)rough/=t;}
  pool.push([p,e,low,qs]);
}
assert.equal(pool.length,cert.high_rows);
const {log,active}=peelUniversal(pool);
assert.deepEqual(log,cert.trace);assert.equal(active.length,cert.high_core);
const qs=[...new Set(active.flatMap(r=>r[3].map(t=>t[0])))].sort((a,b)=>a-b);
assert.deepEqual(qs,cert.high_coordinates);
const mixed=active.filter(r=>r[3].length>1).length;
assert.equal(mixed,cert.core_mixed);assert.equal(active.length-mixed,cert.core_single);
assert.equal(createHash("sha256").update(JSON.stringify(active)).digest("hex"),cert.core_sha256);
console.log("Retained",active.length,"of",pool.length,"unrestricted exterior rows on",qs.length,"high coordinates.");
console.log("Mixed rows",mixed,"single-coordinate rows",active.length-mixed);

function direction(p, e, q) {
  const x=pow(2,e/q,p), y=pow(3,e/q,p);
  if(x===1){assert.notEqual(y,1);return -1;}
  let v=1;
  for(let j=0;j<q;j++){
    if(v===y)return j;
    v=v*x%p;
  }
  throw Error("high direction logarithm missing");
}

// Coefficients indexed by Y-degree in the product of the line normals.
function leadingObstruction(q, slopes) {
  const n=slopes.length;
  if(n>=2*q-2)return false;
  let coeff=[1];
  for(const d of slopes){
    const next=Array(coeff.length+1).fill(0);
    for(let j=0;j<coeff.length;j++){
      if(d===-1)next[j+1]=(next[j+1]+coeff[j])%q;
      else{
        next[j]=(next[j]+coeff[j])%q;
        next[j+1]=(next[j+1]+d*coeff[j])%q;
      }
    }
    coeff=next;
  }
  return coeff.some((value,j)=>value!==0 && j<q && n-j<q);
}

function peelUniversal(pool) {
  const count=new Map(), log=[];
  for(const row of pool)for(const q of row[3])count.set(q,(count.get(q)??0)+1);
  const first=new Set([...count].filter(([q,n])=>n<q).map(x=>x[0]));
  log.push([pool.length,count.size,first.size]);
  let active=pool.filter(r=>r[3].every(q=>!first.has(q))).map(([p,e,h,qs])=>[
    p,e,h,qs.map(q=>[q,direction(p,e,q)])
  ]);
  for(;;){
    const groups=new Map(),drop=new Set();
    for(const row of active)for(const [q,d] of row[3]){
      if(!groups.has(q))groups.set(q,[]);
      groups.get(q).push(d);
    }
    for(const [q,slopes] of groups){
      const n=slopes.length, r=new Set(slopes).size;
      const insufficientRepeats=r<=q && n-r<q-(r===q?2:1);
      if(n<q || insufficientRepeats || leadingObstruction(q,slopes))drop.add(q);
    }
    log.push([active.length,groups.size,drop.size]);
    if(!drop.size)return {log,active};
    active=active.filter(r=>r[3].every(([q])=>!drop.has(q)));
  }
}
