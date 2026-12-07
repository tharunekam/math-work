import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
const json=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
const cert=json("stripe-720-projective-obstruction.json");
const ordinary=json("stripe-720-ordinary-change-budget.json");
const X=cert.cutoff,spf=new Uint32Array(X+1),S=1n<<64n;
assert.equal(X,5000000);assert.deepEqual(cert.ordinary_primes,ordinary.ordinary_coordinates);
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
function direction(p,e,q){
  const x=pow(2,e/q,p),y=pow(3,e/q,p);
  if(x===1){assert.notEqual(y,1);return -1;}
  let z=1;for(let d=0;d<q;d++){if(z===y)return d;z=z*x%p;}
  throw Error("missing high logarithm");
}
const sq=new Map();let rows=[],squareful=0;
for(let p=5;p<=X;p+=2)if(spf[p]===p){
  const e=joint(p);let rough=e;
  for(const q of cert.ordinary_primes)while(rough%q===0)rough/=q;
  if(rough===1)continue;
  const h=e/rough,qs=[];let squared=false;
  while(rough>1){
    const q=spf[rough];qs.push(q);
    if(rough%(q*q)===0){
      const d=direction(p,e,q);if(!sq.has(q))sq.set(q,new Map());
      const counts=sq.get(q);counts.set(d,(counts.get(d)??0)+1);squared=true;
    }
    while(rough%q===0)rough/=q;
  }
  if(squared)squareful++;else rows.push([p,e,h,qs]);
}
assert.equal(squareful,cert.squareful);
assert.equal(rows.length,cert.squarefree);
assert.equal(squareful+rows.length,cert.nonsmooth);
const squares=[...sq].sort((a,b)=>a[0]-b[0]).map(([q,counts])=>{
  const n=[...counts.values()],m=Math.max(...n);assert(m<q);
  return [q,n.reduce((a,b)=>a+b,0),m,[...counts].filter(([d,v])=>v===m).map(r=>r[0]).sort((a,b)=>a-b)];
});
assert.equal(sq.size,cert.squareful_coordinates);assert.deepEqual(squares,cert.squareful_table);

const trace=[];
for(;;){
  const count=new Map();for(const [, , ,qs] of rows)for(const q of qs)count.set(q,(count.get(q)??0)+1);
  const remove=new Set([...count].filter(([q,v])=>v<q+1).map(r=>r[0]));
  if(!remove.size)break;
  trace.push([rows.length,count.size,remove.size]);
  rows=rows.filter(r=>r[3].every(q=>!remove.has(q)));
}
let labeled=rows.map(([p,e,h,qs])=>[p,e,h,qs.map(q=>[q,direction(p,e,q)])]);
for(;;){
  const masks=new Map();
  for(const r of labeled)for(const [q,d] of r[3])masks.set(q,(masks.get(q)??0n)|(1n<<BigInt(d+1)));
  const remove=new Set([...masks].filter(([q,m])=>m!==(1n<<BigInt(q+1))-1n).map(r=>r[0]));
  trace.push([labeled.length,masks.size,remove.size]);if(!remove.size)break;
  labeled=labeled.filter(r=>r[3].every(([q])=>!remove.has(q)));
}
assert.deepEqual(trace,cert.global_peels);assert.equal(labeled.length,cert.core);
assert.equal(labeled.filter(r=>r[3].length>1).length,cert.core_mixed);
const choose=new Map(cert.choices);
const distinct=new Set(labeled.flatMap(r=>r[3].map(s=>s[0])));
assert.equal(choose.size,distinct.size);
for(const q of distinct)assert(choose.has(q) && choose.get(q)>=-1 && choose.get(q)<q);
const matching=labeled.filter(r=>r[3].every(([q,d])=>choose.get(q)===d))
  .map(([p,e,h,fs])=>[p,e,h,...fs.flat()]).sort((a,b)=>a[0]-b[0]);
assert.equal(matching.length,cert.matching);
assert.equal(matching.filter(r=>r.length>5).length,cert.matching_mixed);
assert.deepEqual(matching,cert.matching_rows);
const digest=createHash("sha256");for(const r of matching)digest.update(r.join(" ")+"\n");
assert.equal(digest.digest("hex"),cert.matched_sha256);
const cost=matching.reduce((n,[p,e,h])=>n+(S+BigInt(h)-1n)/BigInt(h),0n);
assert.equal(String(cost),cert.matched_low_cost_units64);
assert.deepEqual(ordinary.covered_by_current_roster.find(r=>r.T===2520).margin,cert.before);
const [n,d]=cert.before.map(BigInt),a=n*S-cost*d,b=d*S;
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
const g=gcd(a,b);assert.deepEqual([String(a/g),String(b/g)],cert.after);assert(a>0n);
console.log("Every mixed signature is avoidable and only",matching.length,"single signatures remain.");
console.log("All primes through",X,"and any two old ordinary phase changes leave low margin",cert.after.join("/"));
