"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const receipt=read("rank-six-33-tip-obstructions.json"),low=read("rank-six-34-low.json");
const group=new Set([1]);
for(const b of [13313n,39937n,10321n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){
 const m=Number(b%6656n);for(const x of [...group]){let y=x;do{group.add(y);y=y*m%6656}while(y!==x)}
}
assert.equal(group.size,receipt.groupSize);
const discriminants=new Set(),products=new Set();assert.equal(low.boundary33.length,receipt.sourceCases);
for(const row of low.boundary33){
 let tips=[31,223,607];for(const q of row)tips=[...tips.filter(p=>(q+1)%p!==0),q];
 for(const q of tips)if(q%4===3)discriminants.add(q);
 let a=[1n];for(const p of tips)if(p%4===1)a.push(...a.map(x=>x*BigInt(p)));
 for(const x of a)if([...group].some(y=>y*Number(x%6656n)%6656===1))products.add(String(x));
}
assert.deepEqual([...discriminants],receipt.certificateRows.map(r=>r.prime));
assert.deepEqual([...products],receipt.rootChecks.map(r=>r.tip));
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
 const known=[2n,10321n,13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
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
function exactFloorRoot(n,e) {
 const k=BigInt(e),bits=n.toString(2).length,t=Math.max(bits-51,0);
 const log=(Math.log2(Number(n>>BigInt(t)))+t)/e,shift=Math.floor(log)-47;
 let x=BigInt(Math.ceil(2**(log-shift)*(1+1e-11)));
 if(shift>=0)x<<=BigInt(shift);else x>>=BigInt(-shift);
 if(x<1n)x=1n;
 while(x**k<n)x+=(x>>40n)+1n;
 while(true){const z=((k-1n)*x+n/(x**(k-1n)))/k;if(z>=x)break;x=z}
 if(x**k>n||(x+1n)**k<=n)throw Error("incorrect root bounds");
 return x
}
function checkTipSatellite(tip,limit=null) {
 const t=BigInt(tip),r0=1n<<48n;
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n;
 const cap=(C/r0+1n)/2n; const hits=[];let Hcount=0,direct=0,roots=0,congruentRoots=0;
 for(let x=t;x<=cap;x*=10321n)for(let u=x;u<=cap;u*=P)for(let v=u;v<=cap;v*=F){
  if(v%6656n!==1n)continue;
  for(let w=v;w<=cap;w*=39937n)for(let H=w;H<=cap;H*=13313n) {
   if(limit!==null && Hcount>=limit)return {Hcount,direct,roots,congruentRoots,hits};
   Hcount++;
   const hmod=H%3n;
   if(hmod===1n && H>1n){direct++;const s=2n*H-1n;if(C%s===0n)hits.push({case:"direct",s:String(s),H:String(H)})}
   const val=C/(2n*H),max=Math.floor((val.toString(2).length-1)/48);
   // r-1>=2^48, hence val >= (2^48)^e.  a is odd, and H*r^b=1 (mod 3).
   for(let e=hmod===1n?3:2;e<=max;e+=2){
    const r=exactFloorRoot(val,e)+1n;roots++;
    if(r%39936n!==13313n || r<=r0)continue;
    congruentRoots++;
    if(C%r===0n)hits.push({case:"root",r:String(r),H:String(H),e});
   }
  }
 }
 return {tip:String(t),Hcount,direct,roots,congruentRoots,hits};
}
const mode=process.argv[2]||"all";
if(["all","traces"].includes(mode)){
 for(const m of [tracePair,quadraticTrace]){const answer=cTipProfile([...discriminants],low.poolCertificate.pool,m);
  assert.equal(answer.exponentBits,receipt.exponentBits);assert.deepEqual(answer.rows,receipt.certificateRows);
  assert.ok(answer.rows.every(x=>x.gcd==="1"));console.log(m.name,answer.rows.length,"verified");}
}
if(["all","roots"].includes(mode)){
 const total={H:0,direct:0,roots:0,congruent:0,hits:0};
 for(const r of receipt.rootChecks){const v=checkTipSatellite(r.tip);assert.deepEqual(v,r);
  total.H+=v.Hcount;total.direct+=v.direct;total.roots+=v.roots;total.congruent+=v.congruentRoots;total.hits+=v.hits.length;}
 assert.deepEqual(total,receipt.results);console.log(total);
}
