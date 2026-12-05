// Exact arithmetic sanity checks for ResidueModulusSummability.md.
// No B3 hypothesis is required for the finite coset Gram estimates.
const moduli=[60,120,360,420,840,1260,2520];
let cases=0, checks=0, s=194313;
function rnd(n){s=(Math.imul(s,1664525)+1013904223)>>>0;return s%n}
function primePower(q){let p=2;while(q%p!==0)p++;while(q%p===0)q/=p;return q===1}
for(const L of moduli){
  const qs=Array.from({length:L},(_,i)=>i+1).filter(q=>L%q===0&&q>1);
  const pp=qs.filter(primePower);
  for(let trial=0;trial<40;trial++){
    const w=Array(L).fill(0n);
    for(let i=0;i<1+rnd(80);i++)w[rnd(L)]+=BigInt(1+rnd(12));
    const m=w.reduce((a,b)=>a+b,0n);
    const g=Array(L).fill(0n),nz=w.map((x,i)=>[x,i]).filter(x=>x[0]);
    for(const [a,i] of nz)for(const [b,j] of nz)g[(i-j+L)%L]+=a*b;
    const den=m*m;
    // E-1 = en / den^2.
    const en=BigInt(L)*g.reduce((a,b)=>a+b*b,0n)-den*den;
    let all=0n,prime=0n,lac=0n;
    const lacq=[];
    for(const q of qs){
      const Q=BigInt(q),v=Array(q).fill(0n);
      for(let i=0;i<L;i++)v[i%q]+=g[i];
      const max=v.reduce((a,b)=>a>b?a:b,0n);
      if(max!==v[0])throw Error("autocorrelation maximum");
      const t=rnd(q);
      const delta=Q*v[t]-den;
      // z / (L*den) is the centered coset mass.
      const z=delta*(BigInt(L)/Q);
      all+=z*z;
      if(pp.includes(q))prime+=Q*z*z;
      if(!lacq.length||q>=4*lacq.at(-1)){lacq.push(q);lac+=Q*z*z}
      checks++;
    }
    const L2=BigInt(L)**2n;
    if(all>6n*en*L2||prime>6n*en*L2||lac>3n*en*L2)
      throw Error("coset Gram bound");
    cases++;
  }
}
console.log(JSON.stringify({cases,checks,moduli}));
