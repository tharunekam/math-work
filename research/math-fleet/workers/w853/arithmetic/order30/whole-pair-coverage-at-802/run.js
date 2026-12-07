'use strict';
const countLow=function countLow(pairs,n=31,B=174){const full=2**(n-1)-1,cap=Math.floor(B/2),cache=new Map();function go(mask,left){if(mask===full)return 1n;const key=mask*(cap+1)+left;if(cache.has(key))return cache.get(key);let z=0n,count=0,step=0;for(let d=1;d<n;d++){const bit=1<<(d-1);if(!(mask&bit)){if(step>left)break;z+=go(mask|bit,left-step);count++;}step+=count;}cache.set(key,z);return z;}return pairs.map(prefix=>{let mask=0,left=cap;for(const d of prefix){if(d<1||d>=n||mask&(1<<(d-1)))throw Error('invalid prefix');for(let k=1;k<d;k++)if(!(mask&(1<<(k-1))))left-=d-k;mask|=1<<(d-1);}return{prefix,low:String(left<0?0n:go(mask,left))};});};

const manifest=require("./ranges.json"), expected=require("./low-energy-in-open-pairs.json");
const open=[], covered=[];
for(let a=1;a<30;a++)for(let b=1;b<30;b++)if(a!==b){
 const matches=manifest.filter(([a0,a1,b0,b1])=>a0<=a&&a<=a1&&b0<=b&&b<=b1);
 if(matches.length>1)throw Error("overlapping ranges");
 (matches.length?covered:open).push([a,b]);
}
if(covered.length!==802||open.length!==10)throw Error("pair count");
const rows=countLow(open,30,160);
if(JSON.stringify(rows)!==JSON.stringify(expected))throw Error("low energy counts");
const lowTotal=rows.reduce((a,r)=>a+BigInt(r.low),0n);
if(lowTotal!==17220406271654851n)throw Error("sum");
console.log(JSON.stringify({n:30,wholePairCertificates:covered.length,openPairs:open,lowEnergyInOpenPairs:String(lowTotal)}));
