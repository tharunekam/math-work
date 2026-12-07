"use strict";

// Minimize a square assignment matrix and return its row and column potentials.
// All inputs are integers. The certificate verifier checks every edge independently.
function assign(matrix) {
  const n=matrix.length, u=Array(n+1).fill(0),v=Array(n+1).fill(0);
  const p=Array(n+1).fill(0),way=Array(n+1).fill(0);
  for(let i=1;i<=n;i++){
    p[0]=i;let j0=0;
    const best=Array(n+1).fill(Infinity),seen=Array(n+1).fill(false);
    do{
      seen[j0]=true;const row=p[j0];let delta=Infinity,j1=0;
      for(let j=1;j<=n;j++)if(!seen[j]){
        const reduced=matrix[row-1][j-1]-u[row]-v[j];
        if(reduced<best[j]){best[j]=reduced;way[j]=j0;}
        if(best[j]<delta){delta=best[j];j1=j;}
      }
      for(let j=0;j<=n;j++)if(seen[j]){u[p[j]]+=delta;v[j]-=delta;}else best[j]-=delta;
      j0=j1;
    }while(p[j0]!==0);
    do{const previous=way[j0];p[j0]=p[previous];j0=previous;}while(j0!==0);
  }
  const words=Array(n);
  for(let j=1;j<=n;j++)words[p[j]-1]=j-1;
  return {rows:u.slice(1),cols:v.slice(1),words};
}
function energyDual(prefix,n,cost,base,upper=175) {
  const rows=Array.from({length:n-1},(_,i)=>i+1).filter(d=>!prefix.includes(d)),fixed=prefix.reduce((x,d,i)=>x+cost[d][i+1],base),
        fixedEnergy=prefix.reduce((x,d,i)=>x+(d-i-1)**2,0);
  let best=null;
  function attempt(mu){
    const mat=rows.map(d=>rows.map((_,j)=>{const v=j+prefix.length+1;return cost[d][v]+mu*(d-v)**2;}));
    const q=assign(mat);let e=fixedEnergy,value=fixed;
    for(let i=0;i<rows.length;i++){
      const d=rows[i],v=q.words[i]+prefix.length+1;
      e+=(d-v)**2;value+=cost[d][v];
      for(let j=0;j<rows.length;j++)if(q.rows[i]+q.cols[j]>mat[i][j])throw Error("dual inequality");
      if(q.rows[i]+q.cols[q.words[i]]!==mat[i][q.words[i]])throw Error("matched slack");
    }
    value+=mu*(e-upper);
    if(!Number.isSafeInteger(value))throw Error("unsafe model score");
    if(!best||value>best.value)best={mu,value,rows:q.rows,cols:q.cols,energy:e};
    return e;
  }
  if(attempt(0)<=upper)return best;
  let lo=0,hi=1;
  while(hi<1048576&&attempt(hi)>upper){lo=hi;hi*=2;}
  attempt(hi);
  while(hi-lo>1){const m=Math.floor((hi+lo)/2);if(attempt(m)>upper)lo=m;else hi=m;}
  return best;
}
module.exports={assign,energyDual};
