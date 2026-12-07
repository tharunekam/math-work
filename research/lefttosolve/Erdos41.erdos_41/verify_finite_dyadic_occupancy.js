'use strict';
// Run with node verify_finite_dyadic_occupancy.js
function demand(ok,message) { if (!ok) throw Error(message); }
function ordinaryB3(sites) {
  const sums=new Set();
  for(let i=0;i<sites.length;i++) for(let j=0;j<=i;j++) for(let k=0;k<=j;k++){
    const t=sites[i]+sites[j]+sites[k];
    if(sums.has(t)) return false;
    sums.add(t);
  }
  return true;
}
// Exhaust finite predecessor-gap patterns, including windows that start or end in a long gap.
let predecessorTests=0;
for(let length=1;length<=11;length++) for(let mask=0;mask<2**length;mask++){
  const G=Array.from({length},(_,i)=>i).filter(i=>mask&(1<<i));
  for(let lag=1;lag<=5;lag++) for(let gap=1;gap<=7;gap++){
    const misses=G.filter(j=>!G.some(k=>j-lag-gap<=k && k<=j-lag)).length;
    demand(misses*gap<=lag*(gap+length),'predecessor failure bound');
    predecessorTests++;
  }
}
const parent=[0];
for(let n=1;parent.length<17;n++) if(ordinaryB3([...parent,n])) parent.push(n);
let shells=0, overlapTests=0, martingaleTests=0, capacityTests=0;
for(let run=0;run<12;run++){
  const A=parent.filter((v,i)=>(run+i*7)%17>=run%5).map(v=>(1+run%3)*v+run);
  const proper=[];
  for(const y of A) for(const z of A) for(const a of A)
    if(y!==z && Math.floor(Math.log2(y))===Math.floor(Math.log2(z)) &&
        a<2**Math.floor(Math.log2(y))) proper.push([a,y,z]);
  for(let b=0;b<=9;b++){
    const H=2**b;
    const eligible=proper.filter(([a,y,z])=>y>=H && Math.abs(a+y-z)<=2*H);
    demand(new Set(eligible.map(([a,y,z])=>a+y-z)).size===eligible.length,'ordered proper injection');
    demand(eligible.length<=4*H+1,'absolute output capacity');
    capacityTests++;
  }
  for(const j of [3,6,9]){
    const R=2**j, N=2**(j/3), K=Math.min(j,4), siteUnit=2**K;
    const bins=Array(2**K).fill(0);
    const B=[];
    for(const a of A.filter(n=>R<=n && n<2*R)){
      const ix=Math.floor((a-R)*siteUnit/R),w=Math.min(siteUnit,N-bins[ix]);
      bins[ix]+=w;
      if(w) B.push({a,w});
    }
    if(!B.length) continue;
    shells++;
    const profiles=[];
    for(let p=0;p<=K;p++){
      const num=2**p, res=R/num, weights=Array(num).fill(0);
      for(const {a,w} of B) weights[Math.floor((a-R)/res)]+=w;
      const f=Array.from({length:R},(_,i)=>num*weights[Math.floor(i/res)]);
      demand(f.every(n=>n<=N*siteUnit),'capped density exceeds one');
      profiles.push(f);
      for(const a of A.filter(n=>n<R)){
        const overlap=f.reduce((s,n,i)=>s+n*(f[i+a]||0),0);
        let count=0;
        for(const y of B) for(const z of B) if(Math.abs(a+y.a-z.a)<=2*res) count+=y.w*z.w;
        demand(overlap<=R*num*count,'mass overlap failed to give numeric near pairs');
        overlapTests++;
      }
    }
    const norm=f=>f.reduce((s,x)=>s+x*x,0);
    for(let p=0;p<=K;p++) for(let k=0;k<=p;k++){
      const diff=profiles[p].map((n,i)=>n-profiles[k][i]);
      demand(norm(diff)===norm(profiles[p])-norm(profiles[k]),'dyadic martingale identity');
      martingaleTests++;
    }
  }
}
console.log(JSON.stringify({predecessorTests,shells,overlapTests,martingaleTests,capacityTests}));