"use strict";
function wheel(primes){
  const P=primes.reduce((s,p)=>s*p,1), u=new Uint8Array(P);u.fill(1);
  for(const p of primes)for(let i=0;i<P;i+=p)u[i]=0;
  return u;
}
function survivors(bits,H){
  const d=[];for(let i=0;i<H;i++)if((bits>>BigInt(i))&1n)d.push(i);return d;
}
function atomCheck(primes,word,H,population,P){
  const D=survivors(word,H), X=primes.at(-1);
  const holes=primes.map(p=>p-new Set(D.map(n=>n%p)).size);
  const compatible=holes.reduce((a,b)=>a*b,1);
  if(population>compatible)throw Error("incidence bound fails");
  const f=holes.reduce((a,b,i)=>a+b/primes[i],0);
  if(D.length*f>H+X*X+1e-9)throw Error("large sieve bound fails");
  return {word:word.toString(16),T:D.length,holes,population,compatible,H,period:P};
}
function restrictedCensus(primes) {
  const u=wheel(primes),P=u.length,amount=primes.length,cutoff=Math.ceil(P*Math.exp(-amount));
  if(cutoff<=1)return {X:primes.at(-1),P,unbounded:true};
  let src=Int32Array.from({length:P},(_,i)=>i),dst=new Int32Array(P);
  let groups=[{l:0,r:P,w:0n}],H=0,witness;
  for(;;){
    let arg=groups[0];
    for(const v of groups)if(v.r-v.l>arg.r-arg.l)arg=v;
    witness=atomCheck(primes,arg.w,H,arg.r-arg.l,P);
    const next=[];let at=0;const bit=1n<<BigInt(H);
    let largest=0;
    for(const g of groups){
      let nz=0;
      for(let k=g.l;k<g.r;k++)nz+=u[(src[k]+H)%P];
      const zeros=g.r-g.l-nz;largest=Math.max(largest,nz,zeros);
      const l=at,r=l+(zeros>=cutoff?zeros:0);let zi=l,oi=r;
      if(zeros>=cutoff)next.push({l,r,w:g.w});
      if(nz>=cutoff)next.push({l:r,r:r+nz,w:g.w+bit});
      if(zeros>=cutoff||nz>=cutoff)for(let k=g.l;k<g.r;k++){
        const i=src[k];
        if(u[(i+H)%P]){if(nz>=cutoff)dst[oi++]=i;}
        else if(zeros>=cutoff)dst[zi++]=i;
      }
      at=r+(nz>=cutoff?nz:0);
    }
    if(!next.length)return {X:primes.at(-1),P,budget:amount,minimumPhaseCount:cutoff,C:H,
      retainedAtC:groups.length,maxChildOfRetainedAtNext:largest,witness};
    [src,dst]=[dst,src];groups=next;H++;
  }
}
const primes=[],rows=[];
for(const x of [2,3,5,7,11,13,17,19]){primes.push(x);rows.push(restrictedCensus(primes));}
console.log(JSON.stringify({rows},null,2));
