"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,"split-profiles-through-379.json"),"utf8"));

function buildProfile(){
 const high=1000000,cut=10n**25n+1n,mark=new Uint8Array(high+1),powers=[],ds=[];
 for(let p=2;p<=high;p++){if(mark[p])continue;for(let k=p*p;k<=high;k+=p)mark[k]=1;const b=BigInt(p);let e=b;while(e*b<=cut)e*=b;powers.push(e);if(p>2&&p<=379)ds.push(p)}
 const L=[13313n,39937n].map(b=>(b**64n+1n)/2n);const R=2n*3n*5n*7n*19n*31n*223n*607n*(2n**3328n+1n)*L[0]*L[1];
 let level=powers;while(level.length>1){let a=[];for(let i=0;i<level.length;i+=2)a.push(i+1<level.length?level[i]*level[i+1]:level[i]);level=a}
 return {layers:L, exponent:R**4n*level[0],discriminants:ds,powers:powers.length}
}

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

function generateProfile(packageData,layer,indices,trace){
 const {layers,exponent,discriminants}=packageData,N=layers[layer],output=[];
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const inverse=(raw)=>{let a=0n,b=1n,r=N,s=(raw%N+N)%N;while(s){const q=r/s;[r,s]=[s,r-q*s];[a,b]=[b,a-q*b]}if(r!==1n)throw Error("denominator not invertible");return (a+N)%N};
 for(const i of indices){const d=BigInt(discriminants[i]),t=2n*(4n+d)*inverse(4n-d)%N;const w=trace(t,exponent,N);const r=Array.isArray(w)?w[0]:w;const h=gcd(N,r-2n);output.push({layer:layer===0?13313:39937,d:Number(d),residue:String(r),gcd:String(h)});if(h!==1n)throw Error("Unexpected nonunit gcd "+h)}
 return output
}

const data=buildProfile();
assert.equal(data.exponent.toString(2).length,receipt.exponent_bits);
assert.equal(data.powers,receipt.small_prime_powers);
assert.equal(data.discriminants.length,receipt.tested_discriminants);
for (const layer of [0,1]) {
  const expected=receipt.rows.filter(r=>r.layer===[13313,39937][layer]);
  for (const method of [tracePair,quadraticTrace]) {
    const actual=generateProfile(data,layer,data.discriminants.map((_,i)=>i),method);
    assert.deepEqual(actual,expected);
    process.stdout.write(`Verified all ${actual.length} profiles for layer ${expected[0].layer} with ${method.name}\n`);
  }
}
