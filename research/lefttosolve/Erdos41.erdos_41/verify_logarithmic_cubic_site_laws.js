"use strict";
// Node 18+. Exact rational finite site/cutoff moment identities. Perfect-cube
// sites make all values of x^(1/3) at the integration endpoints integral.
function demand(x,m){if(!x)throw Error(m);}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;}
function frac(a,b=1n){const d=gcd(a,b);return [a/d,b/d];}
function add(a,b){return frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);}
function sub(a,b){return frac(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);}
function same(a,b){return a[0]===b[0]&&a[1]===b[1];}
function countChecks(){
  let rows=0,windows=0,comparisons=0,jumpChecks=0,strictErrors=0;
  for(let mask=0;mask<128;++mask){
    const roots=Array.from({length:7},(_,k)=>k+2).filter((_,i)=>mask&(1<<i));++rows;
    for(let lo=1;lo<=8;++lo)for(let hi=lo+1;hi<=9;++hi){
      ++windows;const inWindow=roots.filter(a=>lo<a&&a<=hi);
      for(let k=1;k<=4;++k){
        const K=BigInt(k);let integral=frac(0n),jumps=frac(0n),rank=frac(0n);
        let n=roots.filter(a=>a<=lo).length,prev=lo;
        const initial=frac(BigInt(n)**K,K*BigInt(lo)**K);
        for(const a of inWindow){
          const N=BigInt(n);
          integral=add(integral,sub(frac(N**K,K*BigInt(prev)**K),frac(N**K,K*BigInt(a)**K)));
          jumps=add(jumps,frac((N+1n)**K-N**K,K*BigInt(a)**K));
          rank=add(rank,frac((N+1n)**(K-1n),BigInt(a)**K));++n;prev=a;++jumpChecks;
        }
        const N=BigInt(n),final=frac(N**K,K*BigInt(hi)**K);
        integral=add(integral,sub(frac(N**K,K*BigInt(prev)**K),final));
        demand(same(jumps,add(integral,sub(final,initial))),"exact flux identity");
        const diff=sub(rank,jumps);
        demand(diff[0]>=0n&&(k!==1||diff[0]===0n),"rank jump approximation");
        if(diff[0]>0n)++strictErrors;++comparisons;
      }
    }
  }
  return {rows,windows,exactFluxIdentities:comparisons,jumpTerms:jumpChecks,strictHigherOrderErrors:strictErrors};
}
function cells(){
  // Finite piecewise-constant positive cumulative mass. Levels R(x)=n/x^(1/3)
  // decrease smoothly between jumps; endpoint assignments have zero length.
  let cutIntervals=0,occupied=0,empty=0;
  for(let m=1;m<=20;++m)for(let l=1;l<=m;++l)for(let u=l+1;u<=m+2;++u){
    const lower=Math.max(1,(m/u)**3),upper=Math.min(125,(m/l)**3);
    if(upper>lower){
      const length=Math.log(upper/lower),expect=3*Math.log((m/lower**(1/3))/(m/upper**(1/3)));
      demand(Math.abs(length-expect)<2e-12,"fixed-rank logarithmic level occupancy");++occupied;
    }else ++empty;++cutIntervals;
  }
  return {cutIntervals,occupied,empty};
}
function crossing(){
  let paths=0,levelBins=0,subintervals=0;
  for(let code=0;code<3**7;++code){
    const S=[0];let q=code;
    for(let j=0;j<7;++j){S.push(S.at(-1)+q%3);q=Math.floor(q/3);}
    for(let u=0;u<7;++u)for(let v=u+1;v<=7;++v){
      // Unit time steps, slope -1; S jumps at right endpoints.
      const occ=new Map();for(let t=u;t<v;++t){const a=S[t]-t-1;occ.set(a,1+(occ.get(a)||0));}
      const initial=S[u]-u,last=S[v]-v;
      for(let z=last;z<initial;++z){demand(occ.get(z)>=1,"descending occupation domination");++levelBins;}
      demand(v-u-Math.max(0,initial-last)<=S[v]-S[u],"excess time vs singular variation");++subintervals;
    }
    ++paths;
  }
  return {paths,subintervals,descendingLevelBins:levelBins};
}
function cantorIntervals(n){
  let starts=[0];for(let j=0;j<n;++j)starts=starts.flatMap(i=>[3*i,3*i+2]);
  return starts;
}
function cantordist(n,N){
  // Step singular CDF approximation putting each level-n mass at the right end.
  const denom=6**N, changes=new Map();let t=0,S=0;
  const points=cantorIntervals(n).map(i=>(i+1)*(denom/3**n));
  const add=(x,delta)=>changes.set(x,(changes.get(x)||0)+delta);
  for(const p of points.concat(denom)){
    if(p>t){add(S-p,1);add(S-t,-1);}S+=denom/2**n;t=p;
  }
  return changes;
}
function cantorTV(){
  let adjacent=0,comparisons=0,nonzero=0;
  for(let n=1;n<=11;++n)for(let d=1;d<=3;++d){
    const N=n+d,A=cantordist(n,N),B=cantordist(N,N),keys=[...new Set([...A.keys(),...B.keys()])].sort((a,b)=>a-b);
    let h=0,prev=keys[0],mass=0;for(const x of keys){mass+=Math.abs(h)*(x-prev);h+=(A.get(x)||0)-(B.get(x)||0);prev=x;}
    const bound=2*2**n*(6**N/3**n);
    demand(mass<=bound&&h===0,"uniform total-variation error over a Cantor cover");
    ++comparisons;if(d===1)++adjacent;if(mass>0)++nonzero;
  }
  return {comparisons,adjacent,nonzero};
}
function signedFlux(){
  let paths=0,segments=0,ascending=0,mixed=0;
  for(let code=0;code<5**6;++code){
    const S=[0];let q=code,plus=false,minus=false;
    for(let j=0;j<6;++j){const d=q%5-2;S.push(S.at(-1)+d);if(d>0)plus=true;if(d<0)minus=true;q=Math.floor(q/5);}
    for(let u=0;u<6;++u)for(let v=u+1;v<=6;++v){
      const counts=new Map();let variation=0;
      for(let t=u;t<v;++t){const z=S[t]-t-1;counts.set(z,1+(counts.get(z)||0));variation+=Math.abs(S[t+1]-S[t]);}
      const a=S[u]-u,b=S[v]-v,sign=Math.sign(a-b);
      for(let z=Math.min(a,b);z<Math.max(a,b);++z)counts.set(z,(counts.get(z)||0)-sign);
      const error=[...counts.values()].reduce((sum,n)=>sum+Math.abs(n),0);
      demand(error<=variation,"signed endpoint measure versus total variation");++segments;if(b>a)++ascending;
    }
    if(plus&&minus)++mixed;++paths;
  }
  return {paths,segments,ascending,mixed};
}
function run(){return {...countChecks(),finiteLevelIntervals:cells(),downwardCrossings:crossing(),cantorTV:cantorTV(),signedFlux:signedFlux()};}
console.log(JSON.stringify(run(),null,2));
