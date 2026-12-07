"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const previous=JSON.parse(fs.readFileSync(path.join(__dirname,"split-profiles-through-379.json"),"utf8"));
const current=JSON.parse(fs.readFileSync(path.join(__dirname,"finite-pool-split-profiles.json"),"utf8"));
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


const extra=current.pool.map(BigInt).reduce((a,b)=>a*b,1n)**4n;
assert.equal(extra.toString(2).length,current.additional_exponent_bits);
assert.equal(previous.rows.length,148);
assert.equal(current.pool.length,236);
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
for(const [i,row] of previous.rows.entries()){
  const n=(BigInt(row.layer)**64n+1n)/2n;
  const t=BigInt(row.residue),v=tracePair(t,extra,n);
  assert.equal(v,quadraticTrace(t,extra,n));
  assert.equal(gcd(n,v-2n),1n);
  assert.deepEqual({...row,residue:String(v),gcd:"1"},current.rows[i]);
}
console.log("Two independent representations agree on all 148 augmented residues and gcds.");
