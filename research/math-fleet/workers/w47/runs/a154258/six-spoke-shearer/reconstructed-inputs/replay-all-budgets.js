"use strict";
const fs=require("node:fs"),path=require("node:path");
const {buildProblem,fullOrientationScenarios,allowedLosses}=require("./replay-orientations.js");
const {extendedData}=require("./replay-uniform-24-25.js");
const {verifyCurveChain}=require("./verify-226-prime.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function minimumAllBudgets(caseData) {
  const {grid,points,pair,higher,supports}=caseData, U=63;
  const disjoint=[],perfect=[],owner=new Int16Array(64).fill(-1);
  pair.forEach((s,i)=>{owner[s]=i});
  for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)if(!(pair[i]&pair[j])){
    const rest=U^pair[i]^pair[j];
    disjoint.push([i,j,rest]);
    if(owner[rest]>j)perfect.push([i,j,owner[rest]]);
  }
  const triples=higher.filter(s=>supports[s].length===3&&s<(U^s));
  const other=higher.filter(s=>supports[s].length>=4);
  const disIn=Array.from({length:64},(_,W)=>pair.map((s,i)=>[i,s]).filter(([i,s])=>(s&W)===s));
  const choices=pair.map(s=>points[s]);
  const varying=choices.map((a,i)=>a.length>1?i:-1).filter(i=>i>=0);
  const bit=new Int16Array(15).fill(-1);varying.forEach((i,k)=>{bit[i]=k});
  const count=1<<varying.length,ca=new Float64Array(15),cb=new Float64Array(15);
  const wa=new Float64Array(64),wb=new Float64Array(64);
  const ga=grid[0],gb=grid[1];
  const lows=Array(43).fill(Infinity),witnesses=Array(43).fill(-1);let clamps=0;
  const marginal=(s,v)=>v[0]*wa[s]+v[1]*wb[s];
  for(let idx=0;idx<count;idx++){
    let base=ga[U]+gb[U];
    for(let i=0;i<15;i++){
      const values=choices[i][bit[i]<0?0:(idx>>bit[i])&1],rem=U^pair[i];
      ca[i]=values[0];cb[i]=values[1];base-=ca[i]*ga[rem]+cb[i]*gb[rem];
    }
    for(const [i,j,rest] of disjoint)base+=ca[i]*ca[j]*ga[rest]+cb[i]*cb[j]*gb[rest];
    for(const [i,j,l] of perfect)base-=ca[i]*ca[j]*ca[l]+cb[i]*cb[j]*cb[l];
    for(const s of higher){
      const W=U^s;let a=ga[W],b=gb[W];
      for(const [i,t] of disIn[W]){a-=ca[i]*ga[W^t];b-=cb[i]*gb[W^t]}
      if(a<0||b<0)throw Error("negative complementary polynomial");
      wa[s]=a;wb[s]=b;
    }
    const gains=[];
    for(const s of triples){
      const t=U^s,first=points[s],second=points[t];
      const p0=first.map(v=>marginal(s,v)),p1=second.map(w=>marginal(t,w));
      const one=Math.max(...p0,...p1);
      let two=-Infinity;
      for(let i=0;i<first.length;i++)for(let j=0;j<second.length;j++) {
        const v=first[i],w=second[j],total=p0[i]+p1[j]-v[0]*w[0]-v[1]*w[1];
        if(total>two)two=total;
      }
      if(two>2*one)throw Error("invalid concavity bound");
      if(two<one)clamps++;
      gains.push(one,Math.max(0,two-one));
    }
    for(const s of other)gains.push(Math.max(...points[s].map(v=>marginal(s,v))));
    gains.sort((a,b)=>b-a);
    if(gains.length!==42)throw Error("Wrong funding count");
    for(let k=0;k<=42;k++){
      if(k)base-=gains[k-1];
      if(!Number.isSafeInteger(base))throw Error("unsafe integer");
      if(base<lows[k]){lows[k]=base;witnesses[k]=idx}
    }
  }
  return {N:ga[U]+gb[U],survivors:lows,endpoints:count,witnesses,clamps};
}
function auditAllBudgets(c) {
  const {grid,points,pair,higher,supports}=c,full=63;
  const vertices=pair.map(s=>points[s]);
  const sizes=[0,1].map(h=>Array.from({length:6},(_,i)=>grid[h][1<<i]));
  const edges=Array.from({length:64},(_,w)=>pair.map((s,i)=>({s,i})).filter(({s})=>(s&w)===s&&(s&(w&-w))));
  const variable=vertices.map((vs,i)=>vs.length>1?i:-1).filter(i=>i>=0).reverse();
  const slots=Array.from({length:15},(_,i)=>variable.indexOf(i));
  const order=new Map(higher.map(s=>[s,supports[s].length]));
  const groups=higher.filter(s=>order.get(s)!==3||s<(full^s));
  const count=2**variable.length;
  const k=42,lows=Array(k+1).fill(Infinity);
  for(let idx=0;idx<count;idx++){
    const ab=vertices.map((vs,i)=>vs[slots[i]===-1?0:1-((idx>>slots[i])&1)]);
    const Q=[new Float64Array(64),new Float64Array(64)];
    for(let h=0;h<2;h++){
      Q[h][0]=1;
      for(let W=1;W<64;W++){
        const v=W&-W,local=31-Math.clz32(v);
        let n=sizes[h][local]*Q[h][W^v];
        for(const {s,i} of edges[W])n-=ab[i][h]*Q[h][W^s];
        Q[h][W]=n;
      }
    }
    let dp=new Float64Array(k+1);
    for(const s of groups){
      const t=full^s;
      const weight=(a,w)=>a[0]*Q[0][w]+a[1]*Q[1][w];
      let one=Math.max(...points[s].map(v=>weight(v,t))),two=-Infinity;
      if(order.get(s)===3){
        one=Math.max(one,...points[t].map(v=>weight(v,s)));
        for(const a of points[s])for(const b of points[t])two=Math.max(two,weight(a,t)+weight(b,s)-a[0]*b[0]-a[1]*b[1]);
      }
      for(let budget=k;budget>0;budget--){
        dp[budget]=Math.max(dp[budget],dp[budget-1]+one,budget>=2?dp[budget-2]+two:-Infinity);
      }
    }
    for(let used=0;used<=k;used++){
      const value=Q[0][full]+Q[1][full]-dp[used];
      if(!Number.isSafeInteger(value))throw Error("Unsafe DP numerator");lows[used]=Math.min(lows[used],value);
    }
  }
  return {N:grid[0][full]+grid[1][full],survivors:lows,endpoints:count};
}
function loadCompletePairs(read){
 const pack=extendedData(read), z=read("318-digit-incidence.json"), c=read("318-digit-certificate.json"),info=read("318-digit-receipt.json");
 if(verifyCurveChain(c.links,c.leaf).root!==z.prime||info.new_cap!==info.quotient_factors.length||info.new_cap!==4)throw Error("318-digit certificate mismatch");
 const key=z.support.join(",");pack.data.R[key][1]=info.new_cap;pack.data.known[key].push(z);return pack;
}
function verifyBudgetRow(data,orientation,row){
 const {p,U,F,loss,k}=row,sc=fullOrientationScenarios(U,p,orientation);
 if(sc.rows.length!==row.orientations||sc.rows.some(z=>!allowedLosses(z,sc,F).includes(loss.join(","))))throw Error("Coverage mismatch");
 const phase=j=>buildProblem(data,p,U,F,loss,j),c=phase(p),shape=z=>JSON.stringify([Array.from(z.grid[0]),Array.from(z.grid[1]),z.points]);
 const base=shape(c);for(const j of (p?[2,4,5]:[3]))if(shape(phase(j))!==base)throw Error("Phase shapes differ");
 const a=minimumAllBudgets(c),b=auditAllBudgets(c);
 if(a.N!==row.N||a.endpoints!==row.endpoints||b.endpoints!==row.endpoints||JSON.stringify(a.survivors)!==JSON.stringify(row.survivors)||JSON.stringify(b.survivors)!==JSON.stringify(row.survivors))throw Error("Count mismatch "+U);
}
module.exports={loadCompletePairs,minimumAllBudgets,auditAllBudgets,verifyBudgetRow};
if(require.main===module){
 const {data,orientation}=loadCompletePairs(read);
 for(const row of read("all-budgets-census.json"))verifyBudgetRow(data,orientation,row);
 console.log("All 56 tuples and all 43 budget values matched by both algorithms.");
}
