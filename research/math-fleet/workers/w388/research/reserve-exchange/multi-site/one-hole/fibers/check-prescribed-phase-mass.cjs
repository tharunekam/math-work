'use strict';
// Enumerate full CRT laws by exact integer multiplicities on finite site masks.
// Independently evaluate the disjoint one-hit event by a coefficient recurrence.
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
function oneHitCount(T,B,rows) {
  const e=Array(B+1).fill(0n);e[0]=1n;
  for(const p of rows) for(let j=B;j>=0;j--) e[j]=BigInt(p-T)*e[j]+(j?e[j-1]:0n);
  let f=1n;for(let i=2;i<=B;i++)f*=BigInt(i);
  return f*e[B];
}
function run() {
  const r=[];
  for(let H=2;H<=14;H++){
    const p=primes(H*H),old=p.filter(q=>q<=H),later=p.filter(q=>q>H);
    const base=(1<<H)-1,oldLaw=exactLaw(H,old,base),law=exactLaw(H,p,base);
    let admissible=0,conditionalPairs=0;
    const lower=new Map();
    for(const [stock,count] of oldLaw) {
      const t=size(stock);
      for(let d=stock;;d=(d-1)&stock) {
        const m=oneHitCount(t,t-size(d),later);
        lower.set(d,(lower.get(d)||0n)+count*m);
        conditionalPairs++;
        if(!d)break;
      }
    }
    for(let d=0;d<=base;d++){
      const good=old.every(q=>{const residues=new Set();for(let i=0;i<H;i++)if(d>>i&1)residues.add(i%q);return residues.size<q;});
      if(good!==law.has(d)||(good&&(lower.get(d)<=0n||lower.get(d)>law.get(d))))throw Error('law mismatch at '+[H,d]);
      if(good)admissible++;
    }
    const total=p.reduce((x,q)=>x*BigInt(q),1n);
    if([...law.values()].reduce((a,b)=>a+b,0n)!==total)throw Error('normalization');
    const min=[...law.values()].reduce((a,b)=>a<b?a:b);
    r.push({H,cutoff:H*H,admissible,oldStocks:oldLaw.size,conditionalPairs,minimumExactPhaseCount:String(min),period:String(total)});
  }
  return r;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
