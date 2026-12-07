"use strict";
function auditMinimum(c,k) {
  const {grid,points,pair,higher,supports}=c,full=63;
  const vertices=pair.map(s=>points[s]);
  const sizes=[0,1].map(h=>Array.from({length:6},(_,i)=>grid[h][1<<i]));
  const edges=Array.from({length:64},(_,w)=>pair.map((s,i)=>({s,i})).filter(({s})=>(s&w)===s&&(s&(w&-w))));
  const variable=vertices.map((vs,i)=>vs.length>1?i:-1).filter(i=>i>=0).reverse();
  const slots=Array.from({length:15},(_,i)=>variable.indexOf(i));
  const order=new Map(higher.map(s=>[s,supports[s].length]));
  const groups=higher.filter(s=>order.get(s)!==3||s<(full^s));
  const count=2**variable.length;
  let min=Infinity;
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
    const value=Q[0][full]+Q[1][full]-dp[k];
    if(!Number.isSafeInteger(value))throw Error("Unsafe DP numerator");
    min=Math.min(min,value);
  }
  return {N:grid[0][full]+grid[1][full],survive:min,endpoints:count};
}
module.exports = {auditMinimum};
