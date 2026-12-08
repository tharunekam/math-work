"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto"),fs=require("node:fs"),path=require("node:path");
const {confirmedFront,pairedCases,freeCharge}=require("./verify-lower.cjs");
const {cohort}=require("./frontier-three.cjs");
const {charges,terminalBudget}=require("./two-spare-rows.cjs");
const {boundedTipValuations}=require("./tip-valuations.cjs");
const {binarySource}=require("./binary-semiprime.cjs");
const {binaryAffine}=require("./binary-affine.cjs");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const digest=o=>crypto.createHash("sha256").update(JSON.stringify(o)).digest("hex");
function data(){
 const front=confirmedFront(64),prev=read("lower-r63-index.json"),result=cohort(front,64,[],prev.separation.fixed);
 const encoded=read("r62-frontier-digests.json"),{rows,...rest}=result;
 assert.deepEqual({...rest,rowHashFormat:"sha256(JSON.stringify(row)) UTF-8",rowDigests:rows.map(digest),
   entireResult:digest(result),frontDigest:digest(front)},encoded);
 assert.equal(front.length,5207);assert.equal(rows.length,1862);
 const paired=[],binary=[];
 const next=(tips,q)=>[...tips.filter(x=>!q.tips.includes(x)),q.q];
 const bin=(i,key,low,tips,d=null)=>binary.push({i,key,low,tips,d});
 function add(i,key,low,tips,single){
  paired.push({i,key,low,tips,single});
  if(single)for(const d of [null,4,16,64,256])bin(i,key+"-d"+String(d??0),low,tips,d);
 }
 for(const r of rows){
  if(r.twoSpare)add(r.i,"row",r.low,r.tips,r.singlePossible);
  if(r.threeSpare)paired.push({i:r.i,key:"three",low:r.low,tips:r.tips,three:true});
  if(r.binary)bin(r.i,"complete",r.low,r.tips);
  for(const q of r.first){
   const l=[...r.low,q.q],t=next(r.tips,q);
   if(q.binary)bin(r.i,"first-"+q.q,l,t);
   if(q.twoSpare)add(r.i,"first-"+q.q,l,t,q.singlePossible);
   for(const u of q.descendants)if(u.binary)bin(r.i,"second-"+q.q+"-"+u.q,[...l,u.q],next(t,u));
  }
 }
 return {rows,paired,binary,result};
}
function ratio(low){
 let a=4194304n,b=4196191n;for(const q of low.map(BigInt)){a*=q+1n;b*=q;}
 return [a,b];
}
function checkPairs(paired){
 const out=paired.map(({i,key,low,tips,single})=>{
  const valuation=boundedTipValuations(tips),W=freeCharge(low,tips);
  assert(valuation.every(v=>!v.zeros)&&W>438+490&&W-490>=128&&W-71-8>=1024);
  if(single){const m=valuation.map(x=>x.max),B=3329-989-charges(low).v;
   assert(B-8-127-Math.max(...m)>1523&&B-8-Math.max(...m)-1523>=128&&B-8-m[0]-m[1]>1523);}
  const result=pairedCases(tips,64),fixed=result.reduce((s,x)=>s+x.fx.length,0),variable=result.reduce((s,x)=>s+x.vv.length,0);
  return {i,key,W,fixed,variable,digest:digest({i,key,tips,result,valuation})};
 });
 assert.deepEqual(out,read("r62-pairs.json"));return out;
}
function checkBinary(binary){
 const low=1n<<62n,high=(1n<<63n)-1n;
 const out=binary.map(z=>{
  const {i,key,d,tips}=z,[a,b]=ratio(z.low);
  if(a>=b)return {i,key,skip:"strict"};
  const q=d?b/(BigInt(d)*(b-a))+1n:0n,l=q>low?q:low;
  if(l>high)return {i,key,skip:"affine strict"};
  const val=boundedTipValuations(tips),B=3329-989-charges(z.low).v,v=val.map(x=>x.max);
  assert(val.every(x=>!x.zeros)&&B-v[0]-v[1]>1523);
  const C=binarySource(tips,d,62,63,0,16,[l,high]);assert(!C.kept.length);
  return {i,key,d,lower:String(l),roots:C.shards.reduce((s,x)=>s+x.roots,0),
    inProgression:C.shards.reduce((s,x)=>s+x.inProgression,0),digest:digest({B,val,C})};
 });
 assert.deepEqual(out,read("r62-binary.json"));return out;
}
function checkThree(rows){
 const ds=[4,16,64,256],shapes=[[],...ds.map(a=>[[a,1]]),...ds.flatMap((a,j)=>ds.slice(j+1).map(b=>[[a,1],[b,1]]))];
 for(const a of ds)for(let m=2;a*m<512;m*=4)shapes.push([[a*m,m+1]]);
 const lo=1n<<62n,hi=(1n<<63n)-1n;
 const docs=rows.filter(z=>z.threeSpare).map(row=>{
  const {i,tips}=row,B=3329-989-charges(row.low).v,pur=boundedTipValuations(tips),m=pur.map(z=>z.max);
  assert(pur.every(z=>!z.zeros)&&B-16-254>1523&&B-16-127-Math.max(...m)>1523&&B-16-127-1523>=128);
  assert(B-16-m[0]-m[1]>1523&&B-16-1523-Math.max(...m)>=128&&B-16-1523>254);
  const [a,b]=ratio(row.low);
  const tmp=shapes.map(sh=>{
   const passes=r=>{let n=a,d=b;for(const [u,c]of sh){const z=BigInt(u)*r-BigInt(c);n*=z+1n;d*=z;}return n<d;};
   if(!passes(hi))return {sh,skip:"strict"};let h=lo;
   if(!passes(lo)){let x=lo,y=hi;while(x+1n<y){const z=(x+y)/2n;if(passes(z))y=z;else x=z;}h=y;}
   const v=binaryAffine(tips,sh,62,63,0,16,[h,hi]);assert(!v.kept.length);
   return {sh,lo:String(h),roots:v.shards.reduce((s,z)=>s+z.roots,0),
     progression:v.shards.reduce((s,z)=>s+z.inProgression,0),digest:digest(v)};
  });return {i,B,pure:m,shapes:tmp};
 });assert.deepEqual(docs,read("r62-three-spares.json"));return docs;
}
module.exports={data,ratio,checkPairs,checkBinary,checkThree};
