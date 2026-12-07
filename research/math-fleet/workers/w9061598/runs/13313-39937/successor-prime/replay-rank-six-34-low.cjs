"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const data=read("rank-six-34-low.json"),previous=read("rank-five-2p50.json");
const src=fs.readFileSync(path.join(__dirname,"../global/rank-six-singleton-tail.js"),"utf8");
const standard=src.slice(0,src.indexOf("function run()"));
const runner=(code,ending)=>vm.runInNewContext(code+"\n"+ending);
const plain=v=>JSON.parse(JSON.stringify(v));
const seed=plain(runner(standard,`(()=>{const roots=initialMasks.map(mask=>initialPrimes.filter((q,i)=>(mask&2**i)!==0));const model=makeModel({cutoff:2**45,pathThreshold:1e11,degree:2});const a=model.prefixes(roots,33554433,2**33-1);return model.prefixes(a.kept,2**33-1,2**40-1).kept})()`));
assert.equal(seed.length,data.inputStates);
let mod=standard;
for(const [before,after] of [["10n**15n","10n**26n"],["const unknownFloor = 2**43","const unknownFloor = 2**48"],["const stats={nodes:0,full:0,over:0,deficiency:0};","const stats={nodes:0,full:0,over:0,deficiency:0}; const fullRows=[];"],["if(xs.length+1>=goal) stats.full++;","if(xs.length+1>=goal) { stats.full++; fullRows.push([...xs,q]); }"],["return {stats,survivors,added:","return {stats,fullRows,survivors,added:"]]){assert.equal(mod.split(before).length,2);mod=mod.replace(before,after)}
const m=runner(mod,"makeModel")({cutoff:2**53,pathThreshold:1e14,degree:3,singleton:true});
const found=plain(m.boundedExtension(seed,34,2**50-1));
assert.deepEqual(found.stats,data.stats);
assert.deepEqual(found.survivors.filter(r=>r.length===32),data.boundary32);
assert.deepEqual(found.survivors.filter(r=>r.length===33),data.boundary33);
const core=[3,5,7,19,31,223,607];
const rows=[...seed.filter(r=>r.length>=34).map(r=>r.slice(0,34)),...found.fullRows];
assert.equal(rows.length,data.completed34);
const nu=p=>{let v=0,x=BigInt(p)+1n;while(x%2n===0n){x/=2n;v++}return v};
let joint=0,attaining=null;
for(const row of rows){const low=[...core,...row],z=low.reduce((p,q)=>p*BigInt(q),1n).toString(2).length+low.reduce((s,q)=>s+nu(q),0);if(z>joint){joint=z;attaining=row}}
assert.equal(joint,data.maxCombined);assert.deepEqual(attaining,data.attaining);
const pool=[...new Set([...core,...found.added,...seed.flat()])].sort((a,b)=>a-b);
assert.deepEqual(pool,data.rankSixPool);
const D=data.poolCertificate.pool.reduce((a,x)=>a*BigInt(x),1n);
const all=[...new Set([...previous.poolCertificate.union,...pool])].sort((a,b)=>a-b);
assert.deepEqual(all,data.poolCertificate.pool);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
function quadraticTrace(t, e, modulus){
 let a=0n, b=1n;
 for(const bit of e.toString(2)){
   const aa=(a*a)%modulus, ab=(a*b)%modulus, bb=(b*b)%modulus;
   const c=(t*aa+2n*ab)%modulus,d=(bb-aa)%modulus;
   if(bit==="1"){a=(t*c+d)%modulus;b=-c}else{a=c;b=d}
 }
 return ((t*a+2n*b)%modulus+modulus)%modulus
}

function tracePair(t,e,n) {
  let x=2n,y=t;
  for (const bit of e.toString(2)) {
    const xy=(x*y-t)%n;
    if (bit==="0") { x=(x*x-2n)%n; y=xy; }
    else { x=xy; y=(y*y-2n)%n; }
  }
  return (x+n)%n;
}


const extra=data.poolCertificate.added.reduce((x,y)=>x*BigInt(y),1n)**51n;
assert.equal(extra.toString(2).length,data.poolCertificate.exponentBits);
for(const [i,r] of previous.poolCertificate.rows.entries()){
 const n=(BigInt(r.base)**64n+1n)/2n,z=tracePair(BigInt(r.residue),extra,n);
 assert.equal(z,quadraticTrace(BigInt(r.residue),extra,n));assert.equal(gcd(D,n),1n);
 assert.deepEqual({base:r.base,residue:String(z),gcd:String(gcd(z-2n,n))},data.poolCertificate.rows[i]);
}
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
assert.equal(gcd(C,D),1n);
const bits=D.toString(2).length;
for(const [i,r] of data.poolCertificate.variable.entries()){
 const b=BigInt(r.t);let v=b%D;for(let j=0;j<bits;j++)v=v*v%D;
 assert.equal(String(gcd(D,v-1n)),r.terminal);
 const small=[];for(let s=[3,9,9][i];;s++){const K=(b**(2n**BigInt(s))+3n)/4n;if(K>D){small.push({s,larger:true});break}const h=gcd(D,K);small.push({s,remainingBits:(K/h).toString(2).length,gcd:String(h)})}
 assert.deepEqual(small,r.small);
}
function checkRankSixBoundaryWords(rows) {
 const valuation=p=>{let n=BigInt(p)+1n,i=0;while(n%2n===0n){n/=2n;i++}return i};
 const oddMod=1n<<64n,upper=1n<<66n,forbidden=new Set();
 const orbits=[];
 for(const base of [1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n,10321n]){
   let k=base%upper;const seen=new Set();
   while(!seen.has(k)){
     seen.add(k);const K=(k+3n)/4n;forbidden.add((oddMod-K)%oddMod);k=k*k%upper;
   }
   if(k!==1n)throw Error("orbit did not stabilize at 1");
   orbits.push(seen.size);
 }
 const out=[];let subcount=0;
 for(const row of rows){
   let tips=[31,223,607];for(const q of row)tips=[...tips.filter(p=>(q+1)%p!==0),q];
   const counter=[1n];for(const p of tips){const len=counter.length,b=BigInt(p);for(let i=0;i<len;i++)counter.push(counter[i]*b%oddMod)}
   subcount+=counter.length;
   if(counter.some(d=>forbidden.has(d)))throw Error("uncertified 64-bit slot");
   const val=[3,5,7,19,31,223,607,...row].reduce((s,p)=>s+valuation(p),0);
   out.push({row,tipCount:tips.length,lowValuation:val,capWithCSpare:val+6+8+3*63+438+490+1523});
 }
 return {orbits,subcount,rows:out,max:Math.max(...out.map(x=>x.capWithCSpare))}
}
const check=checkRankSixBoundaryWords(data.boundary33);
assert.deepEqual({orbits:check.orbits,subsets:check.subcount,number:check.rows.length,largestCapWithSpare:check.max},data.wordControls);
assert.equal(joint+14-1+71+438+490,data.valuationBound);
console.log("34-node branches",rows.length,"joint maximum",joint,"bound",data.valuationBound,"pending 32 / 33",data.boundary32.length,data.boundary33.length);
