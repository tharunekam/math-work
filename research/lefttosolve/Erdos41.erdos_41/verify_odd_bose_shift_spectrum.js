'use strict';
// Run with node verify_odd_bose_shift_spectrum.js.
function makeField(q) {
  let coef;
  outer: for(let c=0;c<q;c++) for(let b=0;b<q;b++) for(let a=1;a<q;a++) {
    let root=false;
    for(let x=0;x<q;x++) if((x*x*x-c*x*x-b*x-a)%q===0) {root=true;break;}
    if(!root) {coef=[a,b,c];break outer;}
  }
  function mul(x,y) {
    const x0=x%q,x1=Math.floor(x/q)%q,x2=Math.floor(x/q/q);
    const y0=y%q,y1=Math.floor(y/q)%q,y2=Math.floor(y/q/q);
    const v=[x0*y0,x0*y1+x1*y0,x0*y2+x1*y1+x2*y0,x1*y2+x2*y1,x2*y2];
    for(let k=4;k>=3;k--) for(let j=0;j<3;j++) v[k-3+j]+=v[k]*coef[j];
    return v[0]%q+q*(v[1]%q)+q*q*(v[2]%q);
  }
  function pow(x,n) {
    let z=1;
    while(n>0) {if(n%2===1) z=mul(z,x);x=mul(x,x);n=Math.floor(n/2);}
    return z;
  }
  const N=q**3-1, factors=[];
  let rest=N;
  for(let p=2;p*p<=rest;p++) if(rest%p===0) {
    factors.push(p); while(rest%p===0) rest/=p;
  }
  if(rest>1) factors.push(rest);
  let g=2;
  while(factors.some(p=>pow(g,N/p)===1)) g++;
  const log=new Int32Array(N+1), exp=new Int32Array(N);
  let h=1;
  for(let j=0;j<N;j++) {log[h]=j;exp[j]=h;h=mul(h,g);}
  if(h!==1) throw Error('incomplete generator cycle');
  return {N,log,exp};
}
let shifts=0,ordinary=0,doubleChecks=0,pairComparisons=0;
const sample=[];
for(const q of [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]) {
  const {N,log,exp}=makeField(q);
  const e=Array.from({length:q},(_,x)=>log[q+x]);
  const old=new Uint8Array(N),double=new Int16Array(N),counts=new Int32Array(N), pairs=[];
  for(const x of e) for(const y of e) {
    const d=(x-y+N)%N; old[d]=1; double[(2*d)%N]++;
  }
  for(let i=0;i<q;i++) for(let j=i;j<q;j++) pairs.push((e[i]+e[j])%N);
  if(new Set(pairs).size!==pairs.length) throw Error('B2');
  for(const x of pairs) for(const y of pairs) counts[(x-y+N)%N]++;
  pairComparisons+=pairs.length*pairs.length;
  let min=q,max=0;
  for(let h=1;h<N;h++) {
    if(double[h]>1) throw Error('nonidentity double-to-double');
    doubleChecks++;
    if(exp[h]<q) {if(counts[h]!==0) throw Error('scalar');}
    else if(old[h]) {if(counts[h]!==q) throw Error('single gap');}
    else {
      if(Math.abs(4*counts[h]-q)>3*Math.sqrt(q)+10) throw Error('quartic character bound');
      if(2*counts[h]>q+2) throw Error('orientation ceiling');
      ordinary++;min=Math.min(min,counts[h]);max=Math.max(max,counts[h]);
    }
    shifts++;
  }
  sample.push([q,min,max]);
}
console.log(JSON.stringify({shifts,ordinary,doubleChecks,pairComparisons,sample}));
