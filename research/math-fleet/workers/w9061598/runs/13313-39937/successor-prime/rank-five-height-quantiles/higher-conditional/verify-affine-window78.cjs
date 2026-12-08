"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {namedFromTips}=require("./signed-cofactors.cjs");
const {sparseOrbit,scalar,quadratic,gcd}=require("./exclude-large-residual.cjs");
const {charges}=require("./two-spare-rows.cjs");
const {smooth}=require("./semiprime.cjs");
const {fixedPolynomial,variablePolynomial}=require("./two-affine.cjs");
const {binarySource}=require("./binary-semiprime.cjs");
const {binaryAffine}=require("./binary-affine.cjs");
const {boundedTipValuations}=require("./tip-valuations.cjs");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const meta=read("lower-r63-index.json");
const part=meta.parts.find(p=>p.first<=133&&133<p.first+p.count);
const row=read(part.name)[133-part.first],low=row.low,tips=row.tips;
assert.equal(row.i,133);assert.equal(low.length,18);assert(row.threeSpare&&row.singlePossible);
const known=read("exception-133-through78-shapes.json"),floor=BigInt(known.min),ceil=BigInt(known.max),cut=(1n<<78n)-1n;
let a=4194304n,b=4196191n;
for(const q of low.map(BigInt)){a*=q+1n;b*=q;}
function strict(r){return a*4n*r < b*(4n*r-1n);}
assert(strict(floor)&&!strict(floor-39936n)&&floor%39936n===13313n);
assert.equal(floor,13014351736390810625n);assert.equal(ceil,14208658128156064769n);
const newNames=[];for(let bit=72;bit<78;bit++)for(const x of namedFromTips(tips,bit).candidates)newNames.push({...x,bit});
const sep=read("exception-133-through78-separation.json");assert.deepEqual(sep.available,newNames);
const names=newNames.map(x=>x.q),E=names.reduce((s,q)=>s*BigInt(q),1n)**16n;
assert.deepEqual(sep.previous,meta.separation.fixed);
assert.deepEqual(sep.fixed,meta.separation.fixed.map(x=>{
  const n=(BigInt(x.base)**64n+1n)/2n;
  assert(BigInt(names[0])**16n>n+1n);
  const trace=scalar(BigInt(x.trace),E,n);
  assert.equal(trace,quadratic(BigInt(x.trace),E,n));assert.equal(gcd(trace-2n,n),1n);
  return {base:x.base,trace:String(trace)};
}));
const small=sparseOrbit(low,names);
assert.deepEqual(small,sep.variable);assert.deepEqual(small.fixedGcd,["1","1","1"]);
assert(small.variables.every(v=>v.small.every(x=>x.larger||x.remainingBits>1)));
let primaryTests=0;
for(const [i,z] of small.variables.entries())for(const label of names){
  const q=BigInt(label);let v=0,odd=q-1n,x=BigInt(z.base)%q;
  while(!(odd&1n)){v++;odd>>=1n;}
  for(let k=0;k<v;k++){if(k>=[3,8][i]){primaryTests++;assert.notEqual(x,q-1n);}x=x*x%q;}
}
assert.equal(primaryTests,sep.primaryTests);
for(const q of newNames){
  const t=[...tips.filter(x=>!q.tips.includes(x)),q.q],l=[...low,q.q],knownCharge=charges(l).v;
  const vals=boundedTipValuations(t);assert(vals.every(z=>!z.zeros));
  const pureMax=vals.map(z=>z.max),B=3329-989-knownCharge;
  assert(B-8-127-Math.max(...pureMax)>1523 && B-8-Math.max(...pureMax)-1523>=128 && B-8-pureMax[0]-pureMax[1]>1523);
  const fixed=[13313,39937].map(b=>fixedPolynomial(t,4,1,null,"none",floor,ceil,b));
  const variable=variablePolynomial(t,4,1,null,false,floor,ceil);
  const C=[null,4].map(d=>binarySource(t,d,63,64,0,16));
  assert([...fixed,...variable,...C].every(x=>!x.kept.length));
  assert.deepEqual({q:q.q,tips:t,knownCharge,pureMax,B,fixed,variable,C},read("exception-133-named-"+q.q+".json"));
}
assert.equal(tips[0],"8191");assert.equal(tips[1],"1048573");
assert(2n*13313n*floor-1n>=cut&&4n*8191n*floor-1n>=cut);
assert.equal(2n*8191n*13313n%3n,1n); // Its direct child is divisible by three.
const roots=[];for(let d=4;BigInt(d)*floor-1n<cut;d*=4)roots.push(d);assert.deepEqual(roots,known.roots);
const pairs=[];for(const u of [null,...roots]){
  for(const d of roots)if(d!==u)pairs.push({u,slope:d,offset:1,optional:!!u});
  if(u)for(let m=2;BigInt(m)*(BigInt(u)*floor-1n)-1n<cut;m*=4)pairs.push({u,slope:u*m,offset:m+1,optional:false});
}
assert.deepEqual(pairs,known.pairs);
const cache={};for(const n of [13313,39937])cache[n]=smooth(((BigInt(n)**64n+1n)/2n)/(3n*(4n*floor-1n)));
for(let i=0;i<pairs.length;i+=8){
  const batch=pairs.slice(i,i+8).map(z=>{
    const {u,slope,offset,optional}=z,fx=[],vv=[];
    for(const n of [13313,39937])for(const where of optional?["none","first","second"]:["none"])
      fx.push(fixedPolynomial(tips,slope,offset,u,where,floor,ceil,n,cache[n]));
    for(const use of optional?[false,true]:[false])vv.push(...variablePolynomial(tips,slope,offset,u,use,floor,ceil));
    assert([...fx,...vv].every(v=>!v.kept.length));return {...z,fx,vv};
  });
  assert.deepEqual(batch,read("exception-133-affine78-"+i+"-"+(i+batch.length-1)+".json"));
}
const shapes=[[],...roots.map(a=>[[a,1]]),...roots.flatMap((a,i)=>roots.slice(i+1).map(u=>[[a,1],[u,1]])),
  ...pairs.filter(x=>x.offset!==1).map(x=>[[x.slope,x.offset]])];
assert.deepEqual(shapes,known.shapes);
for(let i=0;i<shapes.length;i+=8){
 const batch=shapes.slice(i,i+8).map(z=>binaryAffine(tips,z,63,64,0,16));
 assert(batch.every(v=>!v.kept.length));assert.deepEqual(batch,read("exception-133-binary78-"+i+"-"+(i+batch.length-1)+".json"));
}
const vals=boundedTipValuations(tips);assert(vals.every(x=>!x.zeros));
const m=vals.map(x=>x.max),B=3329-989-charges(low).v;
assert(roots.every(d=>d<=16384)&&pairs.every(q=>q.slope<=16384));
const twoLow=28; // Each known small vertex contributes at most fourteen.
assert(B-twoLow-254>1523 && B-twoLow-127-Math.max(...m)>1523 && B-twoLow-127-1523>=128);
assert(B-twoLow-m[0]-m[1]>1523 && B-twoLow-1523-Math.max(...m)>=128 && B-twoLow-1523>254);
const H=1n<<400n,V=(1n<<163n)-1n;
function enough(r){const q=4n*r-1n;return a*(q+1n)*(H+1n)**5n*(r*r+1n)*(V+1n)*(cut+1n)**12n>=b*q*H**5n*r*r*V*cut**12n;}
const last=13041307102680982529n;
assert(enough(last)&&!enough(last+39936n));assert.equal(last%39936n,13313n);
assert.equal((last-floor)/39936n+1n,674964099815n);
console.log("E1052_EMPTY_OR_EXPLICIT_R63_WINDOW",String(floor),String(last),"stride",39936,"indices",674964099815);
