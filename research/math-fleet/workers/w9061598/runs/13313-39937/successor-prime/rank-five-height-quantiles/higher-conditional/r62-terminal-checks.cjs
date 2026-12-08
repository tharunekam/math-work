"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {knownHeights}=require("./r63-exception.cjs");
const {namedFromTips}=require("./signed-cofactors.cjs");
const {sparseOrbit,scalar,quadratic,gcd}=require("./exclude-large-residual.cjs");
const {charges}=require("./two-spare-rows.cjs");
const {fixedPolynomial,variablePolynomial}=require("./two-affine.cjs");
const {boundedTipValuations}=require("./tip-valuations.cjs");
const {binarySource}=require("./binary-semiprime.cjs");
const {binaryAffine}=require("./binary-affine.cjs");
const {ratio}=require("./r62-frontier-checks.cjs");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function terminal(front){
 const {rows,paired,result}=front,lo=1n<<62n,hi=(1n<<63n)-1n,step=39936n;
 const first=lo+(13313n-lo%step+step)%step;
 const dead=paired.filter(x=>x.single&&knownHeights(x.low,71,null,lo));
 assert.equal(dead.length,5);assert(dead.every(x=>x.i===222));
 const outright=dead.filter(x=>{const[a,b]=ratio(x.low);return a>=b;});
 assert.equal(outright.length,4);
 const z=dead.find(x=>!outright.includes(x));
 assert.equal(z.key,"first-54795854917455054847");
 const base=rows[222],other=rows[1391],tm=read("r62-row222-terminal.json");
 assert.deepEqual(rows.filter(q=>q.threeSpare&&q.singlePossible).map(q=>q.i),[222,1391]);
 const [a,b]=ratio(base.low);
 assert(a*(4n*hi)>=b*(4n*hi-1n)); // q=4r-1 already violates the strict simple product.
 for(const t of [base,other]){
  assert(!knownHeights(t.low,71,null,lo));assert(!knownHeights(t.low,71,16,lo));
 }
 const earlier=other.first;
 assert(earlier.length>0);
 const max=4709643371935949825n;assert.equal(max%step,13313n);
 assert(knownHeights(other.low,71,4,max));assert(!knownHeights(other.low,71,4,max+step));
 assert(!knownHeights(other.low,72,4,lo));assert(!knownHeights(z.low,73,null,lo));
 const bNames=[...namedFromTips(z.tips,71).candidates,...namedFromTips(z.tips,72).candidates];
 const aNames=namedFromTips(other.tips,71).candidates,late=[...bNames,...aNames].map(q=>q.q);
 assert.deepEqual([bNames.length,aNames.length],[4,6]);
 // At z there is no residual-dependent vertex below T71. Before T73 the
 // only new direct multiplier is 1024, and its first subsequent child is outside.
 assert(first*256n-1n<(1n<<71n)&&256n*hi-1n<(1n<<71n)-1n);
 assert(first*2048n-3n>=(1n<<73n)-1n);assert(BigInt(z.tips[0])*2n*first>(1n<<73n));
 // At other we already know 4r-1 below T71. Only 128(4r-1)-1 can enter T72.
 assert(1024n*first-1n>=(1n<<72n)-1n);
 assert(128n*(4n*first-1n)-1n>=(1n<<71n)-1n);
 assert(32n*(4n*max-1n)-1n<(1n<<71n)-1n);
 assert(512n*(4n*first-1n)-1n>=(1n<<72n)-1n);
 for(const t of [z,other])assert(t.tips.every(x=>BigInt(x)>1024n));
 const E=late.reduce((v,x)=>v*BigInt(x),1n)**16n,prior=result.separation.fixed;
 const fixed=prior.map(x=>{const n=(BigInt(x.base)**64n+1n)/2n,t=scalar(BigInt(x.trace),E,n);
  assert.equal(t,quadratic(BigInt(x.trace),E,n));assert.equal(gcd(t-2n,n),1n);
  return {base:x.base,trace:String(t)};});
 const variable=sparseOrbit([...base.low,...other.low],late);
 assert.deepEqual(variable.fixedGcd,["1","1","1"]);
 assert(variable.variables.every(v=>v.small.every(x=>x.larger||x.remainingBits>1)));
 let primaryTests=0;for(const [i,p]of variable.variables.entries())for(const str of late){
  const x=BigInt(str);let q=x-1n,v=0,t=BigInt(p.base)%x;
  while(!(q&1n)){v++;q>>=1n;}for(let k=0;k<v;k++){if(k>=[3,8][i]){primaryTests++;assert.notEqual(t,x-1n);}t=t*t%x;}
 }
 assert.deepEqual({late,prior,fixed,variable,primaryTests},read("r62-late-ordinary-separation.json"));
 const more=bNames.map(n=>{
  const t=[...z.tips.filter(x=>!n.tips.includes(x)),n.q],val=boundedTipValuations(t),B=3329-989-charges([...z.low,n.q]).v;
  assert(val.every(x=>!x.zeros)&&B-val[0].max-val[1].max>1523);
  const C=binarySource(t,null,62,63,0,16);assert(!C.kept.length);return {n,B,val,C};
 });
 const tips=z.tips,B=3329-989-charges(z.low).v,pm=boundedTipValuations(tips).map(x=>x.max);
 assert(B-10-127-Math.max(...pm)>1523&&B-10-Math.max(...pm)-1523>=128&&B-10-pm[0]-pm[1]>1523);
 const fx=[13313,39937].map(b=>fixedPolynomial(tips,1024,1,null,"none",lo,hi,b));
 const vv=variablePolynomial(tips,1024,1,null,false,lo,hi),bin=[null,1024].map(d=>binarySource(tips,d,62,63,0,16));
 assert([...fx,...vv,...bin].every(q=>!q.kept.length));
 assert.deepEqual({late:more,affine:{tips,B,pm,fixed:fx,variable:vv,bin}},tm);
 const records=aNames.map(q=>{
  const l=[...other.low,q.q],t=[...other.tips.filter(x=>!q.tips.includes(x)),q.q];
  const B=3329-989-charges(l).v,m=boundedTipValuations(t).map(x=>x.max);
  assert(B-8-127-Math.max(...m)>1523&&B-8-Math.max(...m)-1523>=128&&B-8-m[0]-m[1]>1523);
  const fixed=[13313,39937].map(b=>fixedPolynomial(t,4,1,null,"none",lo,max,b)),variable=variablePolynomial(t,4,1,null,false,lo,max);
  const C=[null,4].map(d=>binarySource(t,d,62,63,0,16,[lo,max]));
  assert([...fixed,...variable,...C].every(x=>!x.kept.length));return {q,t,B,m,fixed,variable,C};
 });
 const h=charges(other.low).v,budget=3329-989-h,m=boundedTipValuations(other.tips).map(x=>x.max),w=9;
 assert(budget-w-254>1523&&budget-w-127-Math.max(...m)>1523&&budget-w-127-1523>=128);
 assert(budget-w-m[0]-m[1]>1523&&budget-w-1523-Math.max(...m)>=128&&budget-w-1523>254);
 const cf=[13313,39937].map(b=>fixedPolynomial(other.tips,512,129,null,"none",lo,max,b));
 const cv=variablePolynomial(other.tips,512,129,null,false,lo,max);
 const binaries=[[],[[4,1]],[[512,129]]].map(a=>binaryAffine(other.tips,a,62,63,0,16,[lo,max]));
 assert([...cf,...cv,...binaries].every(x=>!x.kept.length));
 assert.deepEqual({interval:[String(lo),String(max)],out:records,knownCharge:h,B:budget,m,fixed:cf,variable:cv,binaries},
  read("r62-row1391-terminal.json"));
}
module.exports={terminal};
