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
function population32(n){n-=(n>>>1)&0x55555555;n=(n&0x33333333)+((n>>>2)&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function tightenBounds(upper,lower,bank){const span=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];for(let w=0;w<upper.length;w++){const width=w?Math.clz32(w&-w)-Math.clz32(w)+1:0;upper[w]=Math.min(upper[w],span[width]);if(bank)for(const u of bank)lower[w]=Math.max(lower[w],population32(w&u));}}
function geometricPair(upper,lower,expected,options={}){
 const stats={pairs:0,earlyUpper:0,earlyLower:0,queries:0,calls:0,baseTrue:0,baseFalse:0,physicalSplits:0,positive:0,negative:0,maxDepth:0,mismatches:0};
 function accepts(w,t,fuel){
   stats.calls++;stats.maxDepth=Math.max(stats.maxDepth,7-fuel);
   if(upper[w]<=t){stats.baseTrue++;return true;}
   if(lower[w]>t||fuel===0){stats.baseFalse++;return false;}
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
   let la=lower[a],lb=lower[b],ua=upper[a],ub=upper[b];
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
function extremalCaps(exact, upper, rank) {
 const present=new Uint8Array(1<<23),roots=[];
 for(let w=0;w<present.length;w++){if(population32(w)===rank&&exact[w]===rank){roots.push(w);present[w]=1;}}
 for(let bit=1;bit<present.length;bit*=2)for(let s=0;s<present.length;s+=2*bit)for(let i=s+bit;i<s+2*bit;i++)present[i]|=present[i-bit];
 let improved=0;for(let w=0;w<present.length;w++){if(!present[w]&&upper[w]>=rank){upper[w]=rank-1;improved++;}if(upper[w]<exact[w]||((exact[w]>=rank)!==Boolean(present[w])))throw Error("Bad extremal ceiling "+[rank,w]);}
 return {rank,roots:roots.length,width22:roots.filter(w=>w<2**22).length,improved};
}

const {exact,base:upper,lower}=referenceTables(),words=[];
for(let k=14;k>=9;k--)generateRank(k,words);
const extrema=[6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799];
tightenBounds(upper,lower,extrema);
const results=[];
for(let rank=14;rank>=12;rank--){
 const ceiling=extremalCaps(exact,upper,rank),checker=geometricPair(upper,lower,exact),t=Date.now();
 const right=incremental(words,12,checker.classify);
 if(right.fails||right.nodes!==6355845)throw Error("Wrong physical verification");
 results.push({ceiling,right,geometric:checker.stats,elapsed_ms:Date.now()-t});
}
console.log(JSON.stringify(results,null,2));
