'use strict';
// Enumerate full CRT laws by exact integer multiplicities on finite site masks.
// Independently enumerate the one-hit event by class assignments on individual sites.
function primes(n) {
  const ans=[];
  for(let p=2;p<=n;p++) if(ans.every(q=>p%q)) ans.push(p);
  return ans;
}
function size(mask) {let n=0;for(;mask;mask&=mask-1)n++;return n;}
function exactLaw(H,labels,initial) {
  let law=new Map([[initial,1n]]);
  for(const p of labels) {
    const forbidden=Array(p).fill(0);
    for(let n=0;n<H;n++) forbidden[n%p]|=1<<n;
    const counts=new Map();
    for(const m of forbidden) counts.set(m,(counts.get(m)||0n)+1n);
    const next=new Map();
    for(const [S,w] of law) for(const [R,k] of counts) {
      const D=S&~R;
      next.set(D,(next.get(D)||0n)+w*k);
    }
    law=next;
  }
  return law;
}

function entropy(law) {
  const total=[...law.values()].reduce((x,y)=>x+y,0n);
  let H=0;for(const value of law.values()){const p=Number(value)/Number(total);if(p>0)H-=p*Math.log(p);}
  return H;
}
function h(p) { return p===0||p===1 ? 0 : -p*Math.log(p)-(1-p)*Math.log1p(-p); }
function check(H,z) {
  const labels=primes(z),old=labels.filter(q=>q<=H),later=labels.filter(q=>q>H);
  const universe=(1<<H)-1,initial=exactLaw(H,old,universe),actual=exactLaw(H,labels,universe);
  const comp=new Map(),coarse=[...initial.values()].reduce((a,b)=>a+b,0n);
  const den=later.reduce((x,q)=>x*BigInt(q),1n);
  let trueConditional=0,conditionalKL=0,marginalSum=0;
  const theta=later.reduce((x,q)=>x*(1-1/q),1);
  for(const [T,count] of initial){
    const conditional=exactLaw(H,later,T),prob=Number(count)/Number(coarse),t=size(T);
    trueConditional+=prob*entropy(conditional);marginalSum+=prob*t*h(theta);
    let singleTotal=0n;
    for(const [D,n] of conditional) {
      comp.set(D,(comp.get(D)||0n)+count*n);
      singleTotal+=n*BigInt(size(D));
      const ref=theta**size(D)*(1-theta)**(t-size(D)),p=Number(n)/Number(den);
      if(p>0)conditionalKL+=prob*p*Math.log(p/ref);
    }
    const kept=later.reduce((x,q)=>x*(BigInt(q)-1n),1n);
    if(singleTotal!==BigInt(t)*kept)throw Error('conditional marginal');
  }
  if(actual.size!==comp.size||[...actual].some(([D,n])=>comp.get(D)!==n))throw Error('joint mixture');
  const Hx=entropy(actual),Hs=entropy(initial),tol=1e-9;
  if(Math.abs((marginalSum-trueConditional)-conditionalKL)>tol||conditionalKL< -tol||
     Hx<trueConditional-tol||Hx>trueConditional+Hs+tol)throw Error('entropy mismatch');
  const rootSum=[...actual.values()].reduce((x,n)=>x+Math.sqrt(Number(n)/Number(coarse*den)),0);
  return {H,z,oldPatterns:initial.size,finalPatterns:actual.size,theta,oldEntropy:Hs,finalEntropy:Hx,
    conditionalEntropy:trueConditional,independentMarginalEntropy:marginalSum,conditionalKL,renyiHalf:2*Math.log(rootSum)};
}
function run(){const cases=[];for(let H=3;H<=14;H++)for(const z of [H,H*2,H*3,H*H])cases.push(check(H,z));return cases;}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
