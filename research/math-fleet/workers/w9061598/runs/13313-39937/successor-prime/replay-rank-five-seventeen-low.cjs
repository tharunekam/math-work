"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {makeWideTail,lowerForPrefix}=require("./wide-fixed-rank-tail.cjs");
const {extended,seed}=require("./replay-rank-five-2p50.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
function uncorrected(row) {let a=4194304n,b=4196191n;for(const v of row){const q=BigInt(v);a*=q+1n;b*=q}return a>=b}
function structural17(f17,cuts,makeWideTail,lowerForPrefix){
 const m=makeWideTail({rank:5,minRRoot:2**52}),scale=10n**26n, minUnknown=1n<<54n;
 const known16=f17.survivors.filter(x=>x.length===16).map(x=>x.map(String)),late=[];
 const rejected=[],unassigned=[];
 for(const case15 of cuts){
   const row=case15.row,low=[(1n<<50n)-1n,BigInt(row.at(-1))+1n].reduce((a,b)=>a>b?a:b),high=(1n<<BigInt(case15.cut))-2n,required=BigInt(case15.lower);
   const next=[];
   for(const q of m.candidates(row,low,high)){
     if(m.bound(row,q).upper<required)break;
     const extended=[...row,String(q)];if(uncorrected(extended)){rejected.push([case15.i,String(q)]);continue;}
     next.push(String(q));known16.push(extended);
   }
   late.push({i:case15.i,candidates:next});
   if(case15.cut>54)unassigned.push(case15);
 }
 function force(row,lower,newTip){
   let power=56,upper=0n;
   for(;power<=85;power++){
     const t=(1n<<BigInt(power))-1n;upper=m.bound(row,t).upper;
     if(newTip)upper+=(scale*(2n*t-1n)+t*(t-1n)-1n)/(t*(t-1n));
     if(upper<lower)break;
   }
   return {power,lower:String(lower),upper:String(upper)};
 }
 const ordinary=[];let unresolved=0;
 for(const [i,row] of known16.entries()){
   let lower;try{lower=lowerForPrefix(row,5)}catch{unresolved++;continue}
   ordinary.push({i,...force(row,lower,false)});
 }
 const unknown=unassigned.map(c=>{
   const lower=lowerForPrefix([...c.row,String(minUnknown)],5);
   return {i:c.i,...force(c.row,lower,true)};
 });
 return {known16,late,rejected,ordinary,unresolved,unknown};
}

const f17=extended.boundedExtension(seed.kept,17,2**50-1);
const c=read("rank-five-sixteen-low.json").rankFiveSixteenCuts;
const result=structural17(f17,c,makeWideTail,lowerForPrefix);
const actual={retained16:result.known16.length,late:result.late,rejected:result.rejected,
 ordinary:result.ordinary,unknown:result.unknown,unresolved:result.unresolved};
assert.deepEqual(JSON.parse(JSON.stringify(actual)),read("rank-five-seventeen-low.json"));
assert.equal(result.unresolved,0);
assert.ok(result.ordinary.every(x=>x.power<=59));
assert.ok(result.unknown.every(x=>x.power<=58));
console.log("Every rank-five support needs seventeen further simple primes below 2^59.");
