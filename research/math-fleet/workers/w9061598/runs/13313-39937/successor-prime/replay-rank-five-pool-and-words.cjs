"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const forest=read("rank-five-2p50.json"),final=read("rank-five-final-tip-obstructions.json");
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


const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const A=(13313n**64n+1n)/2n,B=(39937n**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const F=1238926361552897n,P=93461639715357977769163558199606896584051237541638188580280321n;
const info=forest.poolCertificate, D=info.union.reduce((x,p)=>x*BigInt(p),1n),bits=D.toString(2).length;
const gcdData=[F,P].map(t=>{
 let u=t%D;
 for(let j=0;j<bits;j++)u=u*u%D;
 const small=[];
 for(let s=t===F?3:9;;s++){
   const K=(t**(2n**BigInt(s))+3n)/4n;
   if(K>D){small.push({s,larger:true});break}
   const h=gcd(D,K);
   small.push({s,larger:false,cofactorBits:(K/h).toString(2).length,gcd:String(h)});
 }
 return {base:String(t),terminalGcd:String(gcd(D,u-1n)),small};
});
assert.deepEqual({bits,gcdA:String(gcd(D,A)),gcdB:String(gcd(D,B)),gcdC:String(gcd(D,C)),variable:gcdData},forest.variableGcd);
const extra=info.added.reduce((x,p)=>x*BigInt(p),1n)**51n;
assert.equal(extra.toString(2).length,info.extraExponentBits);
for (const [i,data] of final.seed_new_exclusions.entries()){
 const n=i===0?A:B,z=tracePair(BigInt(data.augmentedTrace),extra,n);
 assert.equal(z,quadraticTrace(BigInt(data.augmentedTrace),extra,n));
 assert.deepEqual({base:data.base,residue:String(z),gcd:String(gcd(n,z-2n))},info.rows[i]);
}
const group=new Set([1]);
for(const b of [13313n,39937n,F,P]){
 const base=Number(b%6656n);
 for(const x of [...group]){let y=x;do{group.add(y);y=y*base%6656}while(y!==x)}
}
assert.deepEqual([...group].sort((a,b)=>a-b),final.group_mod_6656);
function val(x){if(x<=0n)throw Error("nonpositive valuation input");let s=0;while(x%2n===0n){x/=2n;s++}return s}
const nonsquare=new Set(),possible=new Set();
for(const [i,row] of forest.fifteen.boundary.entries()){
 let tips=[31,223,607];
 for(const q of row)tips=[...tips.filter(p=>(q+1)%p!==0),q];
 let subsets=[1n];for(const p of tips)subsets.push(...subsets.map(x=>x*BigInt(p)));
 const usable=subsets.filter(t=>[...group].some(x=>Number(t%6656n)*x%6656===1));
 const lowVal=[3,5,7,19,31,223,607,...row].reduce((s,p)=>s+val(BigInt(p+1)),0);
 for(const p of tips)if(p%4===3)nonsquare.add(p);
 for(const t of usable)if(tips.every(p=>p%4!==3||t%BigInt(p)!==0n))possible.add(String(t));
 const caps=[F,P].map(b=>{
   let x=b%(2n**66n),largest=0;
   const seen=new Set();
   while(!seen.has(String(x))){seen.add(String(x));const K=(x+3n)/4n;
     for(const t of subsets)largest=Math.max(largest,val((K+t)%(2n**64n)));
     x=x*x%(2n**66n);
   }
   assert.equal(x,1n);return largest;
 });
 const expected=forest.rowCaps.rows[i];
 assert.deepEqual({row,lowVal,tipCount:tips.length,subsets:subsets.length,usableSatelliteTips:usable.map(String),
   Fmax:caps[0],Pmax:caps[1],sourceBound:lowVal+5+9+caps[0]+caps[1]},expected);
 assert.equal(expected.sourceBound+438+490+1523,final.case_sums[i]);
}
assert.deepEqual([...nonsquare],final.rows.map(x=>x.prime));
assert.deepEqual([...possible],final.surviving_tip_products);
assert.ok(final.case_sums.every(x=>x<3329));
console.log("328-element pool, 35 discriminants, ten valuations and the two remaining tip products verified.");
