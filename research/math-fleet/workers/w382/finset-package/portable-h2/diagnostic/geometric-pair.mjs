/** Compare the two target capacities through the pinned seven-level physical fallback. */
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {generateRank} from "../reproduce.mjs";
import {incremental} from "./incremental.mjs";
import {parityBits} from "./physical-capacities.mjs";
const revision="00c0888b5980a60f19397b17b84d2e3edb653850";
const path="research/math-fleet/workers/w382/native/portable21/row-search/verify.mjs";
const source=process.env.H2_ROW_SOURCE?readFileSync(process.env.H2_ROW_SOURCE):execFileSync("git",["show",revision+":"+path]);
if(createHash("sha256").update(source).digest("hex")!=="630a18a688c46aad5c9129b15fa05eddf0caa6971b34d7defd8b8996248b85fe")throw Error("Wrong physical cutoff source");
const {referenceTables,capacities20,cap23}=await import("data:text/javascript;base64,"+source.toString("base64"));
const [mode="original",implementation="materialized",tightening="none"]=process.argv.slice(2);
if(!["original","both","all"].includes(mode)||!["materialized","direct"].includes(implementation)||!["none","span","extrema"].includes(tightening))throw Error("Unknown mode");
function population32(n){n-=(n>>>1)&0x55555555;n=(n&0x33333333)+((n>>>2)&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
const extrema=[6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799];
const spans=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];
function span(w){return spans[w?Math.clz32(w&-w)-Math.clz32(w)+1:0];}
function lowerExtrema(w,old){let l=old;for(const mask of extrema)l=Math.max(l,population32(w&mask));return l;}
function geometricPair(upper,lower,expected,options={}){
 const stats={pairs:0,earlyUpper:0,earlyLower:0,queries:0,calls:0,baseTrue:0,baseFalse:0,physicalSplits:0,positive:0,negative:0,maxDepth:0,mismatches:0};
 function accepts(w,t,fuel){
   stats.calls++;stats.maxDepth=Math.max(stats.maxDepth,7-fuel);
   if(upper(w)<=t){stats.baseTrue++;return true;}
   if(lower(w)>t||fuel===0){stats.baseFalse++;return false;}
   for(let d=7;d>0;d--){const row=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(!row)continue;
     const p=1<<(31-Math.clz32(row));stats.physicalSplits++;
     for(let j=0;j<4;j++)if(!accepts(w^(p<<(j*d)),t,fuel-1))return false;
     return true;
   }
   return false;
 }
 function query(w,t){stats.queries++;const yes=accepts(w,t,7);if(yes)stats.positive++;else stats.negative++;
   if(yes!==(expected[w]<=t))throw Error("Geometric capacity disagreement "+[w,t]);
   return yes;
 }
 function bounded(a,b){
   let la=lower(a),lb=lower(b),ua=upper(a),ub=upper(b);
   if(ua+ub<=18){stats.earlyUpper++;return true;}
   if(la+lb>18){stats.earlyLower++;return false;}
   while(ua+ub>18 && la+lb<=18){
     if(ua-la>=ub-lb){const t=Math.max(la,Math.min(ua-1,18-Math.floor((lb+ub)/2)));
       if(query(a,t))ua=t;else la=t+1;
     }else{const t=Math.max(lb,Math.min(ub-1,18-Math.floor((la+ua)/2)));
       if(query(b,t))ub=t;else lb=t+1;
     }
   }
   return ua+ub<=18;
 }
 function classify(a,b){stats.pairs++;const yes=bounded(a,b);if(yes!==(expected[a]+expected[b]<=18))throw Error("Pair capacity disagreement");return yes;}
 return {stats,classify};
}
function windowBounds(short){let upperCalls=0,lowerCalls=0;
 function upper(m){upperCalls++;let max=23;for(let k=3;k<=20;k++)max=Math.min(max,short[m&((1<<k)-1)]+short[m>>>k]);
   return Math.min(max,short[m&1]+short[(m>>>1)&1048575]+short[m>>>21],short[m&3]+short[(m>>>2)&1048575]+short[m>>>22],short[m&3]+short[(m>>>2)&524287]+short[m>>>21]);}
 function lower(m){lowerCalls++;return Math.max(short[m&1048575],short[(m>>>1)&1048575],short[(m>>>2)&1048575],short[m>>>3]);}
 return {upper,lower,usage:()=>({upperCalls,lowerCalls,capacity20Reads:45*upperCalls+4*lowerCalls})};
}
let exact,upper,lower,usage=()=>({});
if(implementation==="materialized"){
  const tables=referenceTables();exact=tables.exact;
  for(let w=0;w<exact.length;w++){
    if(tightening!=="none")tables.base[w]=Math.min(tables.base[w],span(w));
    if(tightening==="extrema")tables.lower[w]=lowerExtrema(w,tables.lower[w]);
  }
  upper=m=>tables.base[m];lower=m=>tables.lower[m];
}else{
  // The 23-site table is consulted only by the independent assertions in geometricPair.
  const raw=windowBounds(capacities20());exact=cap23();usage=raw.usage;
  upper=tightening==="none"?raw.upper:m=>Math.min(raw.upper(m),span(m));
  lower=tightening==="extrema"?m=>lowerExtrema(m,raw.lower(m)):raw.lower;
}
const checker=geometricPair(upper,lower,exact),words=[];
for(let k=14;k>=9;k--)generateRank(k,words);
const start=Date.now();
const right=incremental(words,12,(n,f)=>
  checker.classify(n,f) ||
  (mode!=="original"&&checker.classify(n+((f&1)<<22),f>>>1)) ||
  (mode==="all"&&checker.classify(parityBits(n)+(parityBits(f)<<11),parityBits(n>>>1)+(parityBits(f>>>1)<<11))));
if(right.fails)throw Error("Unclosed physical continuation");
console.log(JSON.stringify({revision,mode,implementation,tightening,right,geometry:checker.stats,...usage(),ms:Date.now()-start},null,2));
