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
const {referenceTables}=await import("data:text/javascript;base64,"+source.toString("base64"));
function population32(n){n-=(n>>>1)&0x55555555;n=(n&0x33333333)+((n>>>2)&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
const extrema=[6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799];
const spans=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];
function span(w){return spans[w?Math.clz32(w&-w)-Math.clz32(w)+1:0];}
function lowerExtrema(w,old){let l=old;for(const mask of extrema)l=Math.max(l,population32(w&mask));return l;}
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
 function query(w,t){stats.queries++;const before=stats.calls;const yes=accepts(w,t,7);if(options.weights)options.weights[w]+=stats.calls-before;if(yes)stats.positive++;else stats.negative++;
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
function limited(upper,lower,exact,fuel,gap){const stats={pairs:0,trivial:0,queries:0,calls:0,physicalSplits:0,accepted:0,missedTrue:0};function certify(w,t,d){stats.calls++;if(upper[w]<=t)return true;if(lower[w]>t||d===0)return false;for(let step=7;step>0;step--){const starts=w&(w>>>step)&(w>>>(2*step))&(w>>>(3*step));if(!starts)continue;const p=1<<(31-Math.clz32(starts));stats.physicalSplits++;for(let i=0;i<4;i++)if(!certify(w^(p<<(i*step)),t,d-1))return false;return true;}return false;}function test(w,t){if(upper[w]<=t)return true;if(lower[w]>t)return false;stats.queries++;return certify(w,t,fuel);}function classify(a,b){stats.pairs++;const A=upper[a],B=upper[b],need=A+B-18;if(need<=0){stats.trivial++;return true;}let yes=false;if(fuel&&need<=gap&&lower[a]+lower[b]<=18){for(let i=need;i>=0;i--){if(test(a,A-i)&&test(b,B-need+i)){yes=true;break;}}}if(yes){stats.accepted++;if(exact[a]+exact[b]>18)throw Error("Invalid positive");}else if(exact[a]+exact[b]<=18)stats.missedTrue++;return yes;}return {stats,classify};}
function originalPositive(base,lower,m,t,fuel,stats){stats.calls++;if(base[m]<=t)return true;if(!fuel||lower[m]>t)return false;for(let d=7;d>0;d--){const starts=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));if(!starts)continue;const point=1<<(31-Math.clz32(starts));stats.rows++;for(let j=0;j<4;j++)if(!originalPositive(base,lower,m^(point<<(j*d)),t,fuel-1,stats))return false;return true;}return false;}
const {exact,base:raw,lower:rawLower}=referenceTables(),upper=raw.slice(),lower=rawLower.slice();
for(let i=0;i<exact.length;i++){upper[i]=Math.min(upper[i],span(i));lower[i]=lowerExtrema(i,lower[i]);}
const words=[];for(let k=14;k>=9;k--)generateRank(k,words);
const mode=process.argv[2]??"limited";
if(mode==="limited"){
 const fuel=Number(process.argv[3]??3),gap=Number(process.argv[4]??1);
 const chk=limited(upper,lower,exact,fuel,gap),right=incremental(words,12,chk.classify);
 if(right.fails)throw Error("Unresolved board");
 console.log(JSON.stringify({mode,fuel,gap,right,geometry:chk.stats},null,2));
}else if(mode==="bank"){
 const count=Number(process.argv[3]??512),weights=new Uint32Array(exact.length);
 const first=geometricPair(upper,lower,exact,{weights});incremental(words,12,first.classify);
 const ids=[];for(let w=0;w<weights.length;w++)if(weights[w])ids.push(w);
 ids.sort((a,b)=>weights[b]-weights[a]||a-b);
 const certified={calls:0,rows:0},bank=[];
 for(const w of ids.slice(0,count)){
   if(!originalPositive(raw,rawLower,w,exact[w],7,certified))throw Error("Uncertified cache entry");
   upper[w]=lower[w]=exact[w];bank.push([w,exact[w],weights[w]]);
 }
 const final=geometricPair(upper,lower,exact),right=incremental(words,12,final.classify);
 if(right.fails)throw Error("Unresolved board");
 console.log(JSON.stringify({mode,count,certified,bank,right,geometry:final.stats},null,2));
}else throw Error("Use limited or bank");
