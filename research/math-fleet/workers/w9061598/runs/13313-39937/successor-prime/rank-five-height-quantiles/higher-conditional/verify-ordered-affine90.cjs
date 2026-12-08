"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {namedFromTips} = require("./signed-cofactors.cjs");
const {sparseOrbit,scalar,quadratic,gcd} = require("./exclude-large-residual.cjs");
const {charges} = require("./two-spare-rows.cjs");
const {fixedPolynomial,variablePolynomial} = require("./two-affine.cjs");
const {boundedTipValuations} = require("./tip-valuations.cjs");
const {binarySource} = require("./binary-semiprime.cjs");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const row=read("lower-r63-0-199.json")[133];
const saved=read("exception-133-T90-ordinary.json"), earlier=read("exception-133-through78-separation.json");
const lo=13014351736390810625n,hi=13041307102680982529n,interval=[lo,hi];
const names=[];
for(let bit=78;bit<90;bit++)for(const x of namedFromTips(row.tips,bit).candidates)names.push({...x,bit});
assert.equal(names.length,36);
const labels=names.map(q=>q.q),E=labels.reduce((s,x)=>s*BigInt(x),1n)**16n;
const fixed=earlier.fixed.map(x=>{
  const n=(BigInt(x.base)**64n+1n)/2n,t=scalar(BigInt(x.trace),E,n);
  assert(BigInt(labels[0])**16n>n+1n);
  assert.equal(t,quadratic(BigInt(x.trace),E,n));assert.equal(gcd(t-2n,n),1n);
  return {base:x.base,trace:String(t)};
});
const variable=sparseOrbit(row.low,labels);
assert.deepEqual(variable.fixedGcd,["1","1","1"]);
assert(variable.variables.every(v=>v.small.every(x=>x.larger||x.remainingBits>1)));
let primaryTests=0;
for(const [i,z] of variable.variables.entries())for(const label of labels){
  const q=BigInt(label);let v=0,odd=q-1n,x=BigInt(z.base)%q;
  while(!(odd&1n)){v++;odd>>=1n;}
  for(let k=0;k<v;k++){if(k>=[3,8][i]){primaryTests++;assert.notEqual(x,q-1n);}x=x*x%q;}
}
assert.deepEqual({names:labels,fixed,previous:earlier.fixed,variable,primaryTests},saved.separation);
const cases=names.map(q=>{
  const tips=[...row.tips.filter(x=>!q.tips.includes(x)),q.q];
  const knownCharge=charges([...row.low,q.q]).v;
  const val=boundedTipValuations(tips);assert(val.every(x=>!x.zeros));
  const pureMax=val.map(x=>x.max),B=3329-989-knownCharge;
  assert(B-8-127-Math.max(...pureMax)>1523);
  assert(B-8-Math.max(...pureMax)-1523>=128);
  assert(B-8-pureMax[0]-pureMax[1]>1523);
  const fixed=[13313,39937].map(b=>fixedPolynomial(tips,4,1,null,"none",lo,hi,b));
  const variable=variablePolynomial(tips,4,1,null,false,lo,hi);
  const C=[null,4].map(d=>binarySource(tips,d,63,64,0,16,interval));
  assert([...fixed,...variable,...C].every(z=>!z.kept.length));
  return {q:q.q,tips,knownCharge,pureMax,B,fixed,variable,C};
});
assert.deepEqual(cases,saved.cases);
const thresholdCount=cases.flatMap(q=>q.C).flatMap(q=>q.shards).reduce((s,z)=>s+z.roots,0);
assert.equal(thresholdCount,38792);

function possibilities(tips,min,max,bits){
 const T=(1n<<BigInt(bits))-1n,L=(1n<<78n)-1n;
 if(!(78<bits&&bits<=90&&2n*8191n*L>T&&min*min>T))throw Error("multiplier limit");
 const seen=new Map();
 function add(o){const a=o.a,c=o.c,l=a*min+c,h=a*max+c;
  if(l>=T||h<L||l%3n!==1n)return;
  const key=String(a)+","+String(c);if(!seen.has(key)){seen.set(key,{...o,l:l>L?l:L,h});}
 }
 // The first ordinary vertex was excluded for every available root through this cutoff.
 const sup=[...tips.map(x=>[BigInt(x),1]),[13313n,bits],[39937n,bits],[1238926361552897n,bits]];
 for(const [a,c]of [[1n,0n],[4n,-1n]]){
  const maxMul=(T+1n)/(a*min+c);
  function rec(i,n){
   if(i===sup.length){for(let z=2n*n;z<=maxMul;z*=2n)add({a:a*z,c:c*z-1n,why:a===1n?"r":"4r-1"});return}
   const [p,lim]=sup[i];for(let v=0,w=n;v<=lim&&w<=maxMul;v++,w*=p)rec(i+1,w);
  }rec(0,1n);
 }
 for(const o of seen.values()){
  for(let m=2n;m*o.l-1n<T;m*=4n)add({a:m*o.a,c:m*o.c-1n,why:"successor "+o.a+","+o.c});
 }
 const table=[...seen.values()].sort((u,v)=>u.l<v.l?-1:u.l>v.l?1:0);
 return table;
}

function residueUpper(short,lo,hi,table,ps){
 const V=(1n<<163n)-1n,F=1n<<400n,T=(1n<<90n)-1n,S=1n<<172n;
 const ceil=(a,b)=>(a+b-1n)/b, arr=table.map(t=>({...t,a:BigInt(t.a),c:BigInt(t.c),x:BigInt(t.l)}));
 let fixedA=4194304n,fixedB=4196191n;for(const q of short.map(BigInt)){fixedA*=q+1n;fixedB*=q;}
 const L=ps.reduce((d,q)=>d*q,1),weights=arr.map(z=>ceil(S,z.x)),fallback=ceil(S,T);
 const primeBits=ps.map(p=>Array.from({length:p},(_,i)=>Uint8Array.from(arr.map(z=>Number((z.a*BigInt(i)+z.c)%BigInt(p)===0n)))));
 let w=0n,rworst=-1,tops=[],classes=0,unfinished=0,sumK=0n,upper=0n;
 const K=fixedA*(F+1n)**5n*(lo*lo+1n)*(V+1n)*S,D=fixedB*F**5n*lo*lo*V;
 function endpoint(w){const denom=D*(S-w),diff=denom-K;if(diff<=0n)throw Error("zero deficit");
  const bound=denom/(4n*diff);if(bound<lo)return -1n;
  if(bound>=hi)throw Error("unimproved");
  return (bound-lo)/39936n;
 }
 const blocks=new Map();for(let i=0;i<L;i++){
  if(ps.some(q=>i%q===0||(4*i-1)%q===0))continue;
  classes++;const masks=ps.map((p,j)=>primeBits[j][i%p]);let b=0n,selected=[];
  for(let t=0;t<arr.length&&selected.length<12;t++)if(masks.every(m=>!m[t])){b+=weights[t];selected.push(t);}
  if(selected.length<12){unfinished++;b+=BigInt(12-selected.length)*fallback;}
  if(b>w){w=b;rworst=i;tops=selected;}
  // Each class with the same twelve lower bounds has the same rigorous ceiling.
  const key=String(b);let v=blocks.get(key);if(!v){v={weight:b,k:null,residues:[]};blocks.set(key,v);}v.residues.push(i);
 }
 const x=39936n%BigInt(L),e=BigInt(L);function egcd(a,b){if(!b)return[a,1n,0n];const [d,u,v]=egcd(b,a%b);return[d,v,u-(a/b)*v];}const inv=(egcd(x,e)[1]+e)%e;
 for(const v of blocks.values()){
  v.k=endpoint(v.weight);if(v.k<0n)continue;
  if(v.k>upper)upper=v.k;
  for(const residue of v.residues){const r=BigInt(residue);const k=((r-lo%e)*inv%e+e)%e;if(k<=v.k)sumK+=(v.k-k)/e+1n;}
 }
 return {primes:ps,period:L,classes,unfinished,patterns:blocks.size,worstClass:rworst,worstTwelve:tops,weight:String(w),scale:String(S),last:String(lo+upper*39936n),uniformProgressionCount:String(upper+1n),passedClassSensitiveCap:String(sumK)};
}

const table=possibilities(row.tips,lo,hi,90);
const res=residueUpper(row.low,lo,hi,table,[5,7,11,17,19,23]);
const summary=read("ordered-affine90.json");
assert.equal(table.length,summary.affineForms);
assert.equal(names.length,summary.ordinaryNames);
assert.equal(thresholdCount,summary.fixedBinaryThresholds);
assert.deepEqual(res,summary.residueCap);
console.log("E1052_SUPPORT45_AFFINE_RESIDUE_UPPER",res.last,res.passedClassSensitiveCap,
  "possible progression entries;",res.patterns,"distinct ratio bounds");
