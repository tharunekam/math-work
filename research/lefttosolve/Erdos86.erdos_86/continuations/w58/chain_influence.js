"use strict";

// Exact integer checks for direction-pair surplus and chain-restricted influence.
// Run with node chain_influence.js. Sensitivity is counted on undirected cube edges.
function checkCube(n) {
  const N=1<<n,all=Array.from({length:N},(_,i)=>i),axes=all.slice(0,n);
  let e=0;
  const bits=all.map(()=>Array(n));
  for(const i of axes)for(const x of all)if(!(x & (1<<i)))
    bits[x][i]=bits[x^(1<<i)][i]=1<<e++;
  const faces=[];
  for(const i of axes)for(const j of axes)if(i<j)for(const x of all)
    if(!(x & ((1<<i)|(1<<j))))faces.push(bits[x][i]|bits[x^(1<<j)][i]|bits[x][j]|bits[x^(1<<i)][j]);
  const size=mask=>axes.reduce((a,i)=>a+((mask>>i)&1),0);
  const tables=axes.map(i=>Array.from({length:1<<(N/2)},(_,g)=>{
    const f=all.map(x=>(g>>((x&((1<<i)-1))|((x>>(i+1))<<i)))&1);
    const infl=axes.map(j=>all.reduce((s,x)=>s+(f[x]^f[x^(1<<j)]),0));
    return {f,infl};
  }));
  let graphs=0,pairs=0,sets=0,perturbations=0,globalCuts=0;
  for(let G=0;G<(1<<e);G++) {
    if(faces.some(face=>(G&face)===face))continue;
    graphs++;
    const rows=axes.map(i=>{
      const f=all.map(x=>Number(!!(G&bits[x][i]))),mass=f.reduce((s,b)=>s+b,0);
      const infl=axes.map(j=>all.reduce((s,x)=>s+(f[x]^f[x^(1<<j)]),0));
      const alternatives=tables[i].map(g=>{
        const err=all.reduce((s,x)=>s+(g.f[x]^f[x]),0);
        for(const j of axes)if(i!==j){
          if(infl[j]>g.infl[j]+2*err)throw Error("row perturbation");
          perturbations++;
        }
        return {infl:g.infl,err};
      });
      return {mass,infl,alternatives};
    });
    for(const i of axes)for(const j of axes)if(i<j){
      if(2*(rows[i].mass+rows[j].mass-N)>rows[i].infl[j]+rows[j].infl[i])throw Error("pair");
      pairs++;
    }
    for(const T of all){
      const t=size(T); if(t<2)continue;
      const members=axes.filter(i=>T & (1<<i));
      const surplus=members.reduce((s,i)=>s+2*rows[i].mass-N,0);
      let influence=0,minCost=0;
      for(const i of members) {
        const cost=v=>members.reduce((s,j)=>s+(i===j?0:v[j]),0);
        influence+=cost(rows[i].infl);
        minCost+=Math.min(...rows[i].alternatives.map(g=>cost(g.infl)+2*(t-1)*g.err));
      }
      if((t-1)*surplus>influence)throw Error("restricted set");
      // Row choices are independent. Their minima test the simultaneous bound for every combination.
      if((t-1)*surplus>minCost || minCost!==influence)throw Error("approximate restricted set");
      sets++;globalCuts+=tables[0].length**t;
    }
  }
  return {dimension:n,graphs,pairs,direction_subsets:sets,
          row_perturbation_checks:perturbations,
          simultaneous_approximant_combinations_certified:globalCuts};
}

function checkChains(m) {
  if(m===0) {
    for(const bit of [0,1])if((bit^bit)!==0)throw Error("constant zero-dimensional row");
    return {variables:0,functions:2,orientations_per_function:1,
    oriented_chain_bounds:2,unate_functions:2,max_unate_sensitive_edges:0,
    sharp_unate_examples:2};
  }
  const N=1<<m,full=N-1,vs=Array.from({length:N},(_,x)=>x),axes=vs.slice(0,m);
  const level=vs.map(v=>axes.filter(i=>v&(1<<i)).length);
  const fact=[1];for(let k=1;k<=m;k++)fact.push(k*fact[k-1]);
  const denom=fact[m],k0=Math.floor((m-1)/2);
  const central=(m*fact[m-1])/(fact[k0]*fact[m-1-k0]);
  const capacities=Array.from({length:m},(_,k)=>m*fact[m-1]/(fact[k]*fact[m-k-1]));
  const ranked=Array.from({length:m},(_,k)=>k).sort((i,j)=>capacities[j]-capacities[i] || i-j);
  const caps=[0];
  for(const k of ranked)caps.push(caps[caps.length-1]+capacities[k]);
  const parents=vs.map(v=>axes.filter(i=>v & (1<<i)).map(i=>v^(1<<i)));
  let unate=0,sharp=0,maxUnate=0,orientations=0;
  const radiusCounts=Array(m+1).fill(0),maxCut=Array(m+1).fill(0);
  for(let table=0;table<(1<<N);table++) {
    const f=vs.map(x=>(table>>x)&1);
    let cut=0;
    for(const v of vs)for(const p of parents[v])cut+=f[v]^f[p];
    let best=m,monotoneOrientation=false;
    for(const origin of vs){
      // Reversing axes by origin turns an increasing chain into inclusion of the mask v.
      const dp=new Uint8Array(N);let chainSum=0,monotone=true;
      for(let v=1;v<N;v++)for(const p of parents[v]){
        const a=f[origin^p],b=f[origin^v],flip=a^b;
        dp[v]=Math.max(dp[v],dp[p]+flip);
        if(a>b)monotone=false;
        if(flip)chainSum+=fact[level[p]]*fact[m-level[p]-1];
      }
      const r=dp[full];
      if(chainSum>r*denom || cut>r*central || cut>caps[r])throw Error("increasing-chain inequality");
      orientations++;best=Math.min(best,r);monotoneOrientation ||= monotone;
    }
    if((best<=1)!==monotoneOrientation)throw Error("unate recognition");
    radiusCounts[best]++;maxCut[best]=Math.max(maxCut[best],cut);
    if(monotoneOrientation){
      unate++; if(cut>central)throw Error("unate inequality");
      maxUnate=Math.max(maxUnate,cut);if(cut===central)sharp++;
    }
  }
  for(let r=0;r<=m;r++) {
    const boundaries=new Set(ranked.slice(0,r));
    const state=[0];
    for(let k=0;k<m;k++)state.push(state[k]^Number(boundaries.has(k)));
    let hit=0;
    for(const v of vs)for(const p of parents[v])hit+=state[level[p]]^state[level[v]];
    if(hit!==caps[r] || maxCut[r]!==caps[r])throw Error("sharp rank-boundary witness");
  }
  return {variables:m,functions:1<<N,orientations_per_function:N,oriented_chain_bounds:orientations,
          unate_functions:unate,max_unate_sensitive_edges:maxUnate,sharp_unate_examples:sharp,
          functions_by_best_chain_bound:radiusCounts,max_sensitive_edges_by_best_chain_bound:maxCut};
}

const result={cubes:[2,3].map(checkCube),chains:[0,1,2,3,4].map(checkChains)};
console.log(JSON.stringify(result,null,2));
