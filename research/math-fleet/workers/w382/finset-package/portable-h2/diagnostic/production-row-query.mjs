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
function productionOracle(short,topMode="extrema"){
 const span=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14],extrema=[6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799];
 const stats={topReads:0,recursiveReads:0,baseTests:0,baseSuccess:0,lowerTests:0,rows:0,calls:0,queries:0};
 function upper(w,size){let u=23;for(let k=3;k<=20;k++)u=Math.min(u,short[w&((1<<k)-1)]+short[w>>>k]);u=Math.min(u,short[w&1]+short[(w>>>1)&1048575]+short[w>>>21],short[w&3]+short[(w>>>2)&1048575]+short[w>>>22],short[w&3]+short[(w>>>2)&524287]+short[w>>>21]);stats.topReads+=45;return topMode==="none"?u:Math.min(u,size===22?13:14);}
 function lower(w){let l=Math.max(short[w&1048575],short[(w>>>1)&1048575],short[(w>>>2)&1048575],short[w>>>3]);stats.topReads+=4;if(topMode==="extrema")for(let q of extrema)l=Math.max(l,population32(w&q));return l;}
 function passes(m,t){
   stats.baseTests++;
   for(let k=3;k<=20;k++){stats.recursiveReads+=2;if(short[m&((1<<k)-1)]+short[m>>>k]<=t)return true;}
   stats.recursiveReads+=3;if(short[m&1]+short[(m>>>1)&1048575]+short[m>>>21]<=t)return true;
   stats.recursiveReads+=3;if(short[m&3]+short[(m>>>2)&1048575]+short[m>>>22]<=t)return true;
   stats.recursiveReads+=3;return short[m&3]+short[(m>>>2)&524287]+short[m>>>21]<=t||23<=t;
 }
 function reject(m,t){stats.lowerTests++;for(let j=0;j<4;j++){stats.recursiveReads++;if(t<short[(m>>>j)&1048575])return true;}return false;}
 function check(m,t,fuel){stats.calls++;if(passes(m,t)){stats.baseSuccess++;return true;}if(!fuel||reject(m,t))return false;for(let d=7;d>0;d--){const starts=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));if(!starts)continue;stats.rows++;const p=1<<(31-Math.clz32(starts));for(let j=0;j<4;j++)if(!check(m^(p<<(j*d)),t,fuel-1))return false;return true;}return false;}
 function query(w,t,fuel){stats.queries++;return check(w,t,fuel);}
 function pair(a,b,fuel,oneGap=false){let A=upper(a,22),B=upper(b,23);if(A+B<=18)return true;if(oneGap)return A+B===19&&((A>0&&query(a,A-1,fuel))||(B>0&&query(b,B-1,fuel)));let l=lower(a),r=lower(b);while(A+B>18&&l+r<=18){if(A-l>=B-r){const t=Math.max(l,Math.min(A-1,18-Math.floor((r+B)/2)));if(query(a,t,fuel))A=t;else l=t+1;}else{const t=Math.max(r,Math.min(B-1,18-Math.floor((l+A)/2)));if(query(b,t,fuel))B=t;else r=t+1;}}return A+B<=18;}
 return {pair,stats};
}
const fuel=Number(process.argv[2]??7),one=process.argv[3]==="one";
if(!Number.isInteger(fuel)||fuel<0||fuel>7)throw Error("Expected fuel between zero and seven");
const short=capacities20(),exact=cap23(),words=[];
for(let k=14;k>=9;k--)generateRank(k,words);
const checker=productionOracle(short,"extrema");
let missed=0;
const t=Date.now();
const right=incremental(words,12,(n,f)=>{
 const yes=checker.pair(n,f,fuel,one),physical=exact[n]+exact[f]<=18;
 if(yes&&!physical)throw Error("False geometric upper bound");
 if(!yes&&physical)missed++;
 return yes;
});
if(right.fails)throw Error("Unresolved physical board");
console.log(JSON.stringify({fuel,one,right,stats:checker.stats,missed,ms:Date.now()-t},null,2));
