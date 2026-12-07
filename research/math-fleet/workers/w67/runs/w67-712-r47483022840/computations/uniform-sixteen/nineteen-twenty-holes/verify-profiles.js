"use strict";
const fs=require("node:fs");
function propagate(maxH,base,special){
let table={10:base};for(let n=11;n<=17;n++){let a=[];for(let h=0;h<=maxH;h++){let dp=Array(3*h+1).fill(-1e5);dp[0]=0;for(let i=0;i<n;i++){let nx=dp.map(()=>-1e5);for(let d=0;d<=h;d++)for(let z=d;z<=3*h;z++)nx[z]=Math.max(nx[z],dp[z-d]+table[n-1][h-d]);dp=nx}a.push(Math.min(special(n,h),Math.floor(dp[3*h]/(n-3))))}table[n]=a;}return table;}
function project(h,a,b) {
 const threshold=4342, cap=272;let raw=0,first=0,second=0,examples=[],best=0,results=[];
 function test(p) {
   raw++;const firstCaps=p.map(r=>a[h-r]);if(firstCaps.reduce((s,x)=>s+x,0)<threshold)return;
   first++;let sums=0,previous=null,local=0,qs=[];
   for(let i=0;i<16;i++){
     if(previous!==p[i]){previous=p[i];const m=2*p[i],dp0=Array(m+1).fill(-1e7);dp0[0]=0;let dp=dp0;
       for(let j=0;j<16;j++)if(i!==j){
        const lo=Math.max(0,p[i]+p[j]-h),hi=Math.min(p[i],p[j]);let nx=Array(m+1).fill(-1e7);
        for(let c=lo;c<=hi;c++)for(let z=c;z<=m;z++)
          nx[z]=Math.max(nx[z],dp[z-c]+b[h-p[i]-p[j]+c]);
        dp=nx;
       }
       local=Math.min(firstCaps[i],Math.floor(dp[m]/12));
     }
     sums+=local;qs.push(local);
   }
   best=Math.max(best,sums);
   if(sums>=threshold){second++;results.push([p.slice(),qs]);if(examples.length<2)examples.push([p.slice(),qs]);}
 }
 function dfs(min,left,remain,def,p) {
  if(remain<left*min||def>10)return;
  if(left===0){if(remain===0)test(p);return;}
  for(let r=min;r<=Math.min(h,Math.floor(remain/left));r++){
   const d=cap-a[h-r];if(def+d*left>10)break;
   p.push(r);dfs(r,left-1,remain-r,def+d,p);p.pop();
  }
 }
 dfs(0,16,3*h,0,[]);return {raw,first,second,best,examples,results};
}
const reference=JSON.parse(fs.readFileSync("caps.json","utf8")), high=(n,h)=>{switch(n){case 11:return h<7?100:h<9?101:102;case 12:return h<10?133:h<12?134:136;case 13:return h<=12?171:h<15?172:h<=16?173:174;case 14:return h<=20?218:220;case 15:return h<=26?272:275;case 16:return 335;case 17:return 405;}};
const absolute={11:102,12:136,13:174,14:220,15:275,16:335,17:405};
const base=Array.from({length:36},(_,h)=>[67,69,71,72,74,74][h]??75);
const plain=propagate(35,base,(n,h)=>n===11?high(n,h):absolute[n]);
const all=propagate(35,base,high);
if(JSON.stringify(all)!==JSON.stringify(reference.unconditional_with_existing_censuses)
||JSON.stringify(plain)!==JSON.stringify(reference.unconditional_from_order_11))throw Error("cap table");
const a=all[15].map((v,h)=>h<=17?Math.min(v,271):v),b=all[14].map((v,h)=>h<=16?Math.min(v,217):v);
const totals=[];
for(let h of [19,20,21]) {
 const r=project(h,a,b);
 totals.push({holes:h,admissible_degree_profiles:r.first,remaining:r.second,maximum_sum_of_fifteen_point_deletions:r.best});
 if(h===21&&process.argv[2]==="--dump")fs.writeFileSync("remaining.json",JSON.stringify(r.results));
}
console.log(JSON.stringify(totals,null,2));

