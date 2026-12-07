"use strict";
function run() {
  function ensure(ok,label){if(!ok)throw new Error(label);}
  const out={positive_labels:0,power_envelope_labels:0,
    maximal_prime_deletions:0,longest_deletion_chain:0,
    terminal_pair_tests:0,eligible_unordered_shorts:0,nonadjacent_shorts:0,
    diagonal_terminal_window:0,designed_nonadjacent_window:0,
    computed_elementary_symmetric_inequalities:0,growth_bins:0,growth_step_envelopes:0};
  const primes=[3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n];
  function checkLabel(factors,a,b,designed=false) {
    const n=factors.reduce((t,p)=>t*p,1n),phi=factors.reduce((t,p)=>t*(p-1n),1n);
    const defect=b*phi-a*n;
    if(defect<=0n || !factors.length)return;
    out.positive_labels++;
    const TN=b*n,TD=defect,P=factors.at(-1);
    if(P*TD**4n<=TN**4n){
      out.power_envelope_labels++;
      let m=n,f=phi,prevD=defect,i=factors.length-1,k=0,removed=1n;
      const steps=[];
      while(i>=0){
        const p=factors[i];
        if(p*prevD<=b*m)break;
        const c=m/p,cf=f/(p-1n),cd=b*cf-a*c;
        ensure(cd>0n && b*c*prevD<b*m*cd,"time decreases");
        ensure(3n*c*prevD>=m*cd,"time ratio >=1/3");
        ensure(3n*prevD>=p*cd,"defect ratio >=p/3");
        steps.push([p,m,prevD,c,cd]);
        k++;out.maximal_prime_deletions++;removed*=p;
        ensure(3n**BigInt(k)*c*defect>=n*cd,"cumulative time");
        ensure(3n**BigInt(k)*defect>=removed*cd,"cumulative defect");
        m=c;f=cf;prevD=cd;i--;
      }
      out.longest_deletion_chain=Math.max(out.longest_deletion_chain,k);
      const fn=n*prevD,fd=m*defect;
      let G=1n;while(2n*G*fd<=fn)G*=2n;
      ensure(fn>=G*fd && fn<2n*G*fd,"growth dyad");
      ensure(fn*fn>=G*fd*fn,"F <= F^2/G");
      out.growth_bins++;
      for(const [p,child,childD,core,coreD] of steps){
        ensure(child*coreD<=4n*core*childD,"individual factor four");
        // The factors child/core in time and (p+2Gt)/(p-1).
        ensure(child*coreD*(p-1n)*prevD<=core*childD*(p*prevD+2n*G*b*m),
          "individual reciprocal-product weight");
        out.growth_step_envelopes++;
      }
    }
    for(let i=0;i<factors.length;i++)for(let j=i+1;j<factors.length;j++) {
      const r=factors[i],p=factors[j];
      const B=n/(r*p),F=phi/((r-1n)*(p-1n)),D=b*F-a*B,Q=b*F;
      const U=r*D-Q,E=D*r*p-Q*(r+p-1n);
      ensure(D>0n && U>0n && E===defect,"true unordered pair defect");
      // Q_m=b phi/defect. The following identities use v=E/U and q=Q/D.
      ensure(E*(p*defect+a*n)===U*p*(p-1n)*defect,"v from terminal time");
      ensure(Q*((r+p-1n)*b*phi+(r-1n)*(p-1n)*defect)===D*r*p*b*phi,
        "q from terminal time");
      out.terminal_pair_tests++;
      if(E>U)continue;
      ensure(U<Q,"first offset below q");
      out.eligible_unordered_shorts++;
      if(j!==factors.length-1 || i!==factors.length-2)out.nonadjacent_shorts++;
      const close=(p-r)**2n<=p && 2n*r>=p;
      const timeWindow=a*n>=p*p*defect && 2n*b*n<=p**3n*defect;
      if(close && timeWindow) {
        out.diagonal_terminal_window++;
        if(designed && i===0 && j===1)out.designed_nonadjacent_window++;
      }
    }
  }
  for(let mask=1;mask<1<<primes.length;mask++){
    const set=primes.filter((_,i)=>(mask>>i)&1);
    for(const [a,b] of [[1n,2n],[2n,3n],[3n,4n],[4n,5n]])checkLabel(set,a,b);
  }
  for(const P of [137n,9973n]){
    const f=[101n,103n,P],n=f.reduce((a,b)=>a*b),phi=f.reduce((a,p)=>a*(p-1n),1n);
    const ts=103n**2n*4n; // x=phi/n - 1/ts.
    checkLabel(f,phi*ts-n,n*ts,true);
  }
  // Compare k! times the distinct-product reciprocal sum with the full
  // k-th power after clearing by the product of all finite primes.
  const common=primes.reduce((a,p)=>a*p,1n), w=primes.map(p=>common/p);
  let e=[1n],total=0n,factorial=1n;
  for(const t of w){e.push(0n);for(let k=e.length-1;k>=1;k--)e[k]+=e[k-1]*t;total+=t;}
  for(let k=1;k<e.length;k++) {
    factorial*=BigInt(k);
    ensure(factorial*e[k]<=total**BigInt(k),"factorial symmetric sum");
    out.computed_elementary_symmetric_inequalities++;
  }
  ensure(out.longest_deletion_chain>=5 && out.designed_nonadjacent_window===2,
    "long-chain and marked-bin controls");
  const pool=[2n,3n,5n,7n,11n,13n,17n],L=pool.reduce((a,p)=>a*p,1n);
  const phiL=pool.reduce((a,p)=>a*(p-1n),1n);let prob=0n,tilted=0n,atoms=0;
  for(let mask=0;mask<1<<pool.length;mask++){
    const m=pool.filter((_,i)=>(mask>>i)&1).reduce((a,p)=>a*p,1n);
    const f=pool.filter((_,i)=>(mask>>i)&1).reduce((a,p)=>a*(p-1n),1n);
    const complement=pool.filter((_,i)=>!((mask>>i)&1)).reduce((a,p)=>a*(p-1n),1n);
    ensure(f*complement===phiL,"R times prefix atom / Mertens atom = 1/m");
    prob+=complement;tilted+=m*complement;atoms++;
  }
  ensure(prob===L && tilted===pool.reduce((a,p)=>a*(2n*p-1n),1n),
    "finite ordinary prefix measure and exponential tilt");
  out.ordinary_prefix_atoms=atoms;
  return out;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
