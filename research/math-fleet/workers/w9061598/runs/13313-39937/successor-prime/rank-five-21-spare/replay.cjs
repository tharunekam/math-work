"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const plan=read("plan.json"),floor=read("../rank-five-2p55-pairs/result.json"),old=read("../rank-five-final-tip-obstructions.json"),basePool=read("../rank-five-2p50.json").poolCertificate.union.map(String),known=new Set(read("../rank-five-all-named-seventeens.json").pool.pool.map(String));
const {extended,seed}=require("../replay-rank-five-2p50.cjs");
const forest=extended.boundedExtension(seed.kept,17,2**50-1),prefixes=forest.survivors.filter(x=>x.length===16).map(x=>Array.from(x,String)),cuts=read("../rank-five-sixteen-low.json").rankFiveSixteenCuts;
for(const x of read("../rank-five-seventeen-low.json").late)for(const q of x.candidates)prefixes.push([...cuts[x.i].row,q]);
assert.equal(prefixes.length,820);assert.deepEqual(plan.sourceRows.map(x=>x.i),floor.named16WithPotentialUnnamed17);
const group=new Set([1]),used=new Set(),disc=new Set(),tips=new Set(),scores=[];
for(const b of [13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){const u=Number(b%6656n);for(const x of [...group]){let y=x;do{group.add(y);y=y*u%6656}while(y!==x)}}
assert.deepEqual([...group],plan.groupMod6656);
for(const x of plan.sourceRows){const row=prefixes[x.i];assert.deepEqual(row,x.row);
 let open=[31n,223n,607n];for(const v of row){assert.ok(known.has(v));used.add(v);const q=BigInt(v);open=[...open.filter(p=>(q+1n)%p!==0n),q]}
 assert.deepEqual(open.map(String),x.tips);for(const p of open)if(p%4n===3n)disc.add(String(p));
 const subsets=[1n];for(const p of open)if(p%4n===1n)subsets.push(...subsets.map(a=>a*p));
 const passes=subsets.filter(p=>[...group].some(y=>y*Number(p%6656n)%6656===1)).map(String);
 assert.deepEqual(passes,x.allowed);passes.forEach(p=>tips.add(p));
 const low=[3,5,7,19,31,223,607,...row].map(BigInt);let v=0;for(let t of low){t++;while(t%2n===0n){v++;t/=2n}}
 const h=low.reduce((a,b)=>a*b,1n).toString(2).length;scores.push({i:x.i,v,h,total:v+h+5+9-1+22+26+427+475+1508});
}
assert.deepEqual(scores,plan.score);assert.equal(Math.max(...scores.map(x=>x.total)),3180);
assert.deepEqual([...disc],plan.discriminants);assert.deepEqual([...tips],plan.tipProducts);
assert.deepEqual([...used].filter(x=>!basePool.includes(x)).sort((x,y)=>BigInt(x)<BigInt(y)?-1:1),plan.certifiedPoolAdditions);
for(const t of tips){const a=old.tip_certificates.find(x=>x.tip===t);assert.ok(a);assert.ok(a.roots>0);assert.deepEqual(a.hits,[])}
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


function cTipProfile(tips,pool,trace){
 const N=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const known=[2n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
 let E=N**63n*pool.reduce((x,v)=>x*BigInt(v),1n);
 for(const b of known){
   let power=1n;while(power*b<=N+1n)power*=b;E*=power;
 }
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const inverse=(a)=>{let u=0n,v=1n,x=N,y=(a%N+N)%N;while(y){const q=x/y;[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}if(x!==1n)throw Error("denominator has divisor "+x);return (u%N+N)%N};
 const rows=tips.map(p=>{const d=BigInt(p);if(d%4n!==3n)throw Error("wrong sign");const t=2n*(d+4n)*inverse(4n-d)%N;
  const z=trace(t,E,N),g=gcd(N,z-2n);return {prime:p,trace:String(t),residue:String(z),gcd:String(g)}});
 return {exponentBits:E.toString(2).length,rows}
}
function compute(prime,plan,old,basePool){const N=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);const more=plan.certifiedPoolAdditions.map(BigInt).reduce((a,b)=>a*b,1n),prev=old.rows.find(x=>String(x.prime)===String(prime));const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x<0n?-x:x};if(prev){const a=tracePair(BigInt(prev.residue),more,N),b=quadraticTrace(BigInt(prev.residue),more,N);if(a!==b||gcd(N,a-2n)!==1n)throw Error("bad composition");return {prime:String(prime),method:"composition",trace:prev.trace,residue:String(a),gcd:"1"}}const pool=[...basePool,...plan.certifiedPoolAdditions],one=cTipProfile([String(prime)],pool,tracePair),two=cTipProfile([String(prime)],pool,quadraticTrace);if(JSON.stringify(one)!==JSON.stringify(two)||one.rows[0].gcd!=="1")throw Error("bad trace");return {...one.rows[0],method:"full"}}
const map=new Map(Array.from({length:4},(_,i)=>read("trace-"+i+".json")).flat().map(x=>[String(x.prime),x]));
assert.equal(map.size,disc.size);
for(const p of disc){const x=map.get(p);assert.ok(x);assert.equal(x.gcd,"1");if(process.argv.includes("--full"))assert.deepEqual(compute(p,plan,old,basePool),x)}
console.log("21 prefixes, 55 C traces, two excluded products, maximum binary bound 3180.");
