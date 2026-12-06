"use strict";
// Requires band-jensen-bounds.js (W853 blob 6d25bac65cb21617cda459cf3a532f3326a1b192).
const {logBounds} = require("./band-jensen-bounds.js");

function work(n) {
  const rows = Array.from({length:n}, (_,i) => i), all = (1 << n)-1;
  const index = new Uint8Array(all+1), size = new Uint8Array(all+1);
  const masks = Array.from({length:n+1}, () => []);
  for (let i=0; i<n; ++i) index[1<<i] = i;
  for (let m=0; m<=all; ++m) {
    if (m) size[m] = size[m&(m-1)]+1;
    masks[size[m]].push(m);
  }
  function minors(rr,f) {
    const v=Array(all+1); v[0]=1n;
    for (let k=0; k<rr.length; ++k) {
      const row = rows.map(j => BigInt(f[Math.abs(rr[k]-j)]));
      for (const m of masks[k+1]) {
        let sum=0n;
        for (let t=m; t; t&=t-1) {
          const bit=t&-t; sum+=v[m^bit]*row[index[bit]];
        }
        v[m]=sum;
      }
    }
    return v;
  }
  function data(rr) {
    const columns = masks[rr.length];
    const d = minors(rr,rows);
    const outside = minors(rows.filter(i=>!rr.includes(i)),rows);
    const w = columns.map(m => d[m]*outside[all^m]);
    return {rr,columns,d,w};
  }
  return {rows,all,minors,data};
}

function floor(a,b) { return a>=0n ? a/b : -((-a+b-1n)/b); }

// Two explicit rational lower bounds on log(a/d). The second dominates the
// first for all positive a/d. Returns integer lower bounds scaled by 2^72.
function halfScore(w,parts,f) {
  const out=[0n,0n],scale=1n<<72n;
  for (const {rr,columns,d,w:weights} of parts) {
    const a=w.minors(rr,f);
    for (let k=0; k<columns.length; ++k) {
      const m=columns[k],t=a[m]+d[m],u=a[m]-d[m],weight=weights[k];
      if (!weight || !u) continue;
      const den=u>=0n ? t : 3n*t*(t*t-u*u);
      const num=u>=0n ? 2n*u : 2n*u*(3n*(t*t-u*u)+u*u);
      out[0]+=floor(scale*weight*u,a[m]);
      out[1]+=floor(scale*weight*num,den);
    }
  }
  return out;
}

function* permutations(a) {
  if (!a.length) { yield []; return; }
  for (let i=0;i<a.length;++i)
    for (const rest of permutations(a.filter((_,j)=>i!==j))) yield [a[i],...rest];
}

function halves(n) {
  const w=work(n), a=w.rows, mid=n>>1, h=n<=14?5:4;
  const parts=[w.data(a.slice(0,mid)),w.data(a.slice(mid))];
  const result={n,swapTrials:0,swapHarmonic:0,swapAtanh:0,lowBlock:h,
    permutationTrials:0,permutationHarmonic:0,permutationAtanh:0};
  for (let d=1;2*d+1<n;++d) for(let e=d+1;e+d<n;++e) {
    const f=a.slice(); f[d]=e; f[e]=d;
    const [x,y]=halfScore(w,parts,f);
    ++result.swapTrials; result.swapHarmonic+=Number(x>0n); result.swapAtanh+=Number(y>0n);
  }
  for(const r of permutations(a.slice(1,h+1))) {
    const f=[0,...r,...a.slice(h+1)]; if(f.every((x,i)=>i===x)) continue;
    const [x,y]=halfScore(w,parts,f);
    ++result.permutationTrials; result.permutationHarmonic+=Number(x>0n); result.permutationAtanh+=Number(y>0n);
  }
  return result;
}

function bestPairs(n) {
  const w=work(n),a=w.rows, scale = 1n<<80n;
  const swaps=[[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]], cache=new Map();
  const profiles=swaps.map(([d,e])=>{const f=a.slice();f[d]=e;f[e]=d;return f;});
  const weights=swaps.map(()=>new Map());
  function ratio(x,y) {
    if (x===y) return [0n,0n];
    let p=x,q=y; while(q) { const r=p%q; p=q; q=r; }
    x/=p;y/=p;const key=x+"/"+y;
    if (!cache.has(key)) cache.set(key,logBounds(x,y));
    return cache.get(key);
  }
  const blocks=[...a.map(i=>[i]),...a.flatMap(i=>a.slice(i+1).map(j=>[i,j]))];
  let natural=0n;
  for(const rr of blocks) {
    const {columns,d,w:weight}=w.data(rr);
    natural=weight.reduce((v,y)=>v+y,0n);
    const mask=rr.reduce((s,i)=>s|(1<<i),0);
    for(let z=0;z<swaps.length;++z) {
      const v=w.minors(rr,profiles[z]); let lo=0n,hi=0n;
      for(let k=0;k<columns.length;++k) {
        if (!weight[k]) continue;
        const m=columns[k],[lower,upper]=ratio(v[m],d[m]);
        lo+=weight[k]*lower;hi+=weight[k]*upper;
      }
      weights[z].set(mask,[lo,hi]);
    }
  }
  const results=weights.map((weights,z)=>{
    const low=Array(w.all+1),high=Array(w.all+1);low[0]=high[0]=0n;
    for(let m=1;m<=w.all;++m) {
      const bit=m&-m,rest=m^bit,[firstLo,firstHi]=weights.get(bit);
      let lo=firstLo+low[rest],hi=firstHi+high[rest];
      for(let t=rest;t;t&=t-1) {
        const q=t&-t,[l,u]=weights.get(bit|q);
        const v=l+low[rest^q],h=u+high[rest^q];if(v>lo)lo=v;if(h>hi)hi=h;
      }
      low[m]=lo;high[m]=hi;
    }
    // Round outward to millionths to avoid reporting floating-point decimals.
    return {swap:swaps[z],scaledLower:String(floor(1000000n*low[w.all],natural*scale)),
      scaledUpper:String(-floor(-1000000n*high[w.all],natural*scale))};
  });
  return {n,units:"millionths of expected log likelihood",results};
}
module.exports={halves,bestPairs};
if(require.main===module) {
  const full={halves:[11,12,13,14,15,16,17].map(halves),
    optimalSingletonPairPartitions:[8,11,14,16,17].map(bestPairs)};
  console.log(JSON.stringify(full,null,2));
}
