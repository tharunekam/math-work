"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {gcd,terminalWindow,properSourceSurvey} = require("../proper-source-product.cjs");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const plan=read("plan.json"),expected=read("result.json");
function pow(a,e,n){let y=1n;while(e){if(e&1n)y=y*a%n;a=a*a%n;e>>=1n}return y}
const layers=[(13313n**64n+1n)/2n,(39937n**64n+1n)/2n,(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n)];
for(const [i,N] of layers.entries()){
 const {layer,m}=plan.fixed[i],w=plan.compositeWitnesses[i],r=read(layer+".json");
 const residue=pow(BigInt(w.base),N-1n,N);
 assert.notEqual(residue,1n);assert.equal(String(residue),w.residue);
 const v=terminalWindow(N,m);assert.equal(r.m,m);assert.equal(String(N),r.source);
 assert.equal(String(v.u),r.leastPositiveZ);assert.equal(String(v.highestZ),r.highestZ);
 assert.equal(String(v.first),r.first);assert.equal(String(v.count),r.count);
 assert.equal(BigInt(r.blocks)*BigInt(r.block)+BigInt(r.tail),v.count);
 assert.equal(gcd(N,BigInt(r.residue)),1n);assert.equal(r.gcd,"1");
 if(process.argv.includes("--full")){const {elapsedMs,...saved}=r;assert.deepEqual(properSourceSurvey(N,m,r.block),saved)}
 console.log(layer,"every proper-divisor descendant has v2(t+1) <=",m-1);
}
const total={Ns:0,roots:0,nodes:0,mChecks:0,constructive:0,gcdExclusions:0,negativeReplays:0};
for(let n=9;n<=2001;n+=2){
 const N=BigInt(n),roots=[];for(let q=3n;q<N;q+=2n)if(N%q===0n)roots.push(q);
 if(!roots.length)continue;
 total.Ns++;total.roots+=roots.length;
 const perM=new Map(),witnessed=new Set();
 for(let m=2;m<=10;m++){
  const x=terminalWindow(N,m);let all=1n;
  for(let s=0n;s<x.count;s++)all=all*(x.first+s)%N;
  const unit=gcd(N,all)===1n;if(unit)total.gcdExclusions++;
  perM.set(m,{...x,unit});
 }
 function visit(t,H,K,p){
  total.nodes++;assert.equal(N+K,H*t);assert.ok(0n<=K&&K<H);
  assert.equal(H%p,0n);assert.equal(K%p,0n);
  for(let m=2;m<=10;m++){total.mChecks++;
   const M=1n<<BigInt(m);if((t+1n)%M)continue;
   total.constructive++;witnessed.add(m);
   const x=perM.get(m),Z=H+K,s=(Z-x.u)/M;
   assert.equal(Z,x.u+M*s);assert.ok(0n<=s&&s<x.count);
   assert.equal((x.first+s)%p,0n);assert.ok(gcd(N,x.first+s)>1n);assert.equal(x.unit,false);
  }
  for(let v=3n;v<t;v+=2n)if((t+1n)%v===0n)visit(v,H*((t+1n)/v),K+H,p);
 }
 for(const q of roots)visit(q,N/q,0n,N/q);
 for(const [m,x] of perM)if(x.unit){assert.equal(witnessed.has(m),false);total.negativeReplays++}
}
assert.deepEqual(total,expected.calibration);
console.log(JSON.stringify(total));
