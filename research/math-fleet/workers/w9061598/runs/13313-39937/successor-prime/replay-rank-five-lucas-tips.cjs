"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const receipt=read("rank-five-final-tip-obstructions.json"),forest=read("rank-five-2p50.json");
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
const tips=receipt.rows.map(x=>x.prime),pool=forest.poolCertificate.union;
for(const method of [tracePair,quadraticTrace]){
  const replay=cTipProfile(tips,pool,method);
  assert.equal(replay.exponentBits,receipt.E_bits);
  assert.deepEqual(replay.rows,receipt.rows);
  assert.ok(replay.rows.every(x=>x.gcd==="1"));
  console.log(method.name,replay.rows.length,"unit gcds");
}
