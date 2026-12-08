"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto"),fs=require("node:fs"),path=require("node:path");
const {binarySource}=require("./binary-semiprime.cjs"),{boundedTipValuations}=require("./tip-valuations.cjs");
function read(n){return JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));}
function check(z){
 const {i,key,d,tips}=z;let a=4194304n,b=4196191n;
 for(const q of z.low.map(BigInt)){a*=q+1n;b*=q;}
 if(a>=b)return {i,key,skip:"strict"};
 const floor=1n<<62n,high=(1n<<63n)-1n,required=d?b/(BigInt(d)*(b-a))+1n:0n,l=required>floor?required:floor;
 if(l>high)return {i,key,skip:"affine strict"};
 const val=boundedTipValuations(tips);let v=0;
 for(const x of ["3","5","7","19","31","223","607",...z.low]){
  let n=BigInt(x)+1n;while(!(n&1n)){v++;n>>=1n;}
 }
 const B=3329-989-v;
 assert(val.every(x=>!x.zeros)&&B-val[0].max-val[1].max>1523);
 const C=binarySource(tips,d,62,63,0,16,[l,high]);assert(!C.kept.length);
 return {i,key,d,lower:String(l),roots:C.shards.reduce((s,x)=>s+x.roots,0),
  inProgression:C.shards.reduce((s,x)=>s+x.inProgression,0),
  digest:crypto.createHash("sha256").update(JSON.stringify({B,val,C})).digest("hex")};
}
if(require.main===module){
 const [input,out,first="0",exclusive]=process.argv.slice(2),data=read(input),lo=Number(first),hi=exclusive?Number(exclusive):data.jobs.length;
 assert(Number.isSafeInteger(lo)&&Number.isSafeInteger(hi)&&0<=lo&&lo<=hi&&hi<=data.jobs.length);
 const packet={firstRow:data.firstRow,exclusiveRow:data.exclusiveRow,firstJob:lo,exclusiveJob:hi,cases:data.jobs.slice(lo,hi).map(check)};
 fs.writeFileSync(out,JSON.stringify(packet)+"\n");
 console.log("E1052_R62_BINARY_SLICE",packet.firstRow,packet.exclusiveRow,lo,hi,
  packet.cases.reduce((s,x)=>s+(x.roots||0),0),"isolated thresholds");
}
module.exports={check};
