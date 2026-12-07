"use strict";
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
function chargeCut(p,es) {
 const R=p.map((r,i)=>r===2&&es[i]===272), root=R.indexOf(true),nr=R.filter(Boolean).length;
 const holes=[];for(let a=0;a<16;a++)if(a!==root)for(let b=a+1;b<16;b++)if(b!==root)holes.push([a,b]);
 const patterns=[];
 for(let i=0;i<holes.length;i++)for(let j=i+1;j<holes.length;j++){
   const h=[holes[i],holes[j]],c=Array(16).fill(0);for(const [a,b]of h){c[a]++;c[b]++;}
   if(p.filter((r,k)=>k!==root&&21-2-r+c[k]>=17).length<9)continue;
   patterns.push(h);
 }
 if(!patterns.length)return {nr,patterns:0};
 const degrees=Array.from(new Set(p.filter((r,i)=>!R[i]))).sort((a,b)=>a-b);
 for(let mask=1;mask<(1<<degrees.length);mask++){
   const chosen=degrees.filter((_,i)=>mask&(1<<i)),T=p.map((r,i)=>!R[i]&&chosen.includes(r)),budget=p.reduce((s,r,i)=>s+(T[i]?r:0),0);
   let floor=99;
   for(const h of patterns){const score=h.reduce((s,[a,b])=>s+6*(Number(T[a])+Number(T[b]))/(1+Number(R[a])+Number(R[b])),0);floor=Math.min(floor,score);}
   if(nr*floor>6*budget)return {nr,patterns:patterns.length,T:chosen,sixTimesLower:nr*floor,sixTimesUpper:6*budget};
 }
 return {nr,patterns:patterns.length,failed:true};
}
const existing=(n,h)=>{switch(n){case 11:return h<7?100:h<9?101:102;case 12:return h<10?133:h<12?134:136;case 13:return h<=12?171:h<15?172:h<=16?173:174;case 14:return h<=20?218:220;case 15:return h<=26?272:275;case 16:return 335;case 17:return 405;}};
const high=(n,h)=>Math.min(existing(n,h),n===11&&h<=4?98:999,n===12?125+h:999);
const base=Array.from({length:36},(_,h)=>[67,69,71,72,74,74][h]??75);
const table=propagate(35,base,high);
const a=table[15].map((e,h)=>h<=17?Math.min(e,271):e);
const b=table[14].map((e,h)=>h<=16?Math.min(e,217):e);
const first=project(21,a,b);
if(first.first!==16422||first.second!==10||first.best!==4342)throw Error("profile count");
const final=first.results.map(([degrees,fifteenCaps])=>{
 if(fifteenCaps.reduce((a,b)=>a+b,0)!==4342)throw Error("slack");
 const terminal=chargeCut(degrees,fifteenCaps);if(terminal.failed)throw Error("surviving profile");
 return {degrees,fifteenCaps,terminal};
});
console.log(JSON.stringify({admissibleDegreeProfiles:first.first,pairwiseSurvivors:first.second,
   survivingTemplates:0,terminalCuts:final,unconditionalCaps:table},null,2));

