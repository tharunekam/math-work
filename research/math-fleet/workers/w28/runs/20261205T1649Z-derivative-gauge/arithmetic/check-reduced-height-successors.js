'use strict';
function run(){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const ensure=(ok,s)=>{if(!ok)throw Error(s);};
  const isPrime=(v)=>{for(let d=2;d*d<=v;d++)if(v%d===0)return false;return v>=2;};
  const ps=[];for(let k=2;k<307;k++)if(isPrime(k))ps.push(BigInt(k));
  const stats={rationalCentresAndParents:0,genuineTwoPrimeEdges:0,
    rationalGenericThresholds:0,cancelledBoundedRows:0,grandparentGcdAboveOne:0,
    fullDefectDivisibilityChecks:0,provenMissingGenericPairs:0,
    subunitFirstCancelled:0,nontrivialK:0,growingKDyads:0};
  for(const B of [1n,2n,3n,5n,6n,10n,15n,21n,30n,42n,66n,70n,105n,165n,210n,330n,435n,2310n]){
    const fac=ps.filter(t=>B%t===0n);const ph=fac.reduce((v,p)=>v*(p-1n),1n),top=fac.at(-1)||1n;
    const gB=gcd(B,ph),dB=B/gB;
    let centres=[[1n,4n],[1n,3n],[2n,5n],[3n,7n],[7n,18n],[5n,12n],[11n,28n]];
    for(const [qn,qd]of [[17n,2n],[41n,3n],[83n,2n],[301n,7n]])centres.push([ph*(qn-qd),B*qn]);
    for(const [ri,pi,m] of [[5n,101n,100000n],[11n,23n,2n],[23n,47n,1000000n],[17n,29n,100000n],[13n,53n,6n]]){
      const qn=ri*pi*m-1n,qd=(ri+pi-1n)*m;centres.push([ph*(qn-qd),B*qn]);
    }
    for(let [a,b]of centres){
      let h=gcd(a,b);a/=h;b/=h;
      const eb=b*ph-a*B;if(eb<=0n)continue;
      let qn=b*ph,qd=eb;h=gcd(qn,qd);qn/=h;qd/=h;
      if(qn<4n*qd)continue;
      stats.rationalCentresAndParents++;
      for(const K of [1n,2n,4n]){
        if(K*K*qd>qn)continue;
        const dyads=new Map();
        for(const r of ps){
          const un=r*qd-qn;if(r<=top||un<=0n)continue;
          for(const p of ps){
            if(p<=r)continue;
            const n=r*p*qd-qn*(r+p-1n);
            const g=gcd(r*p,r+p-1n);
            if(n<=0n)continue;
            stats.genuineTwoPrimeEdges++;
            const terminal=b*ph*(r-1n)*(p-1n)-a*B*r*p;
            ensure(terminal>0n && terminal*qd===eb*n,'exact rational terminal defect');
            ensure(terminal%gB===0n,'preserves grandparent gcd');
            const m=B*r*p,phm=ph*(r-1n)*(p-1n),dm=m/gcd(m,phm); ensure((dB*r*p)%dm===0n,'terminal denominator divides unreduced extension'); if(g===r){ensure((dB*p)%dm===0n,'cancelled terminal denominator divides earlier denominator times new prime');ensure(terminal%(r*gB)===0n,'independent r and grandparent gcd');stats.fullDefectDivisibilityChecks++;if(gB>1n)stats.grandparentGcdAboveOne++;}
            if(g===1n&&n*r*r<=K*un){
              ensure(4n*K*b*dB*qd*qd>=qn*qn,'generic reduced quadratic necessary threshold');stats.rationalGenericThresholds++;
            }
            if(g===1n && 4n*K*b*dB*qd*qd<qn*qn){
              ensure(n*r*r>K*un,'generic exclusion below quadratic bound');stats.provenMissingGenericPairs++;
            }
            if(g!==r||n>K*un)continue;
            stats.cancelledBoundedRows++;if(K>1n)stats.nontrivialK++;
            if(un<qd){stats.subunitFirstCancelled++;continue;}
            const t=(r+p-1n)/r,an=r*qd,ad=n;
            ensure(t*ad<=2n*K*an,'uniform approximation constant');
            let tn=1n,td=1n,j=0;while(tn*ad>an*td){td*=2n;j--;}while(2n*tn*ad<=an*td){tn*=2n;j++;}
            dyads.set(j,(dyads.get(j)||0)+1);
          }
        }
        for(const n of dyads.values()){ensure(n<=32*Number(K)+8,'linear-in-K dyadic packing');stats.growingKDyads++;}
      }
    }
  }
  for(const [k,v]of Object.entries(stats))ensure(v>0,'positive control '+k);
  return stats;
}
function checkRealResidues() {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const isqrt=v=>{let z=0n,step=1n;while(step*step<=v)step*=2n;for(;step;step/=2n)if((z+step)*(z+step)<=v)z+=step;return z;};
  const must=(p,s)=>{if(!p)throw Error(s);};
  const labels=[{m:1n,f:1n,k:0}],out={rationalOrdinates:0,positiveIrrationalTerminals:0,smallestDenominatorsTested:0,nonselfGapChecks:0,selfApproximants:0,powerOfTwoLatticeChecks:0,crossDeterminants:0,integerLatticeConvention:0};
  for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n]){const n=labels.length;for(let i=0;i<n;i++){const v=labels[i];labels.push({m:v.m*p,f:v.f*(p-1n),k:v.k+1});}}
  const recent=[];
  for(const v of labels){
    const g=gcd(v.m,v.f),c=v.f/g,d=v.m/g,M=1n<<BigInt(Math.max(0,v.k-2));
    must(c%M===0n,'guaranteed parity modulus');out.rationalOrdinates++;
    if(d>1000n||(c+d)**2n<=2n*d*d)continue;out.positiveIrrationalTerminals++;
    // x=sqrt(2)-1. Determine the first strict multiple of M above x*d.
    const root=isqrt(2n*d*d),fl=(root-d)/M,first=M*(fl+1n);
    must(first<=c && (first+d)**2n>2n*d*d && (first-M+d)**2n<=2n*d*d,'true one-sided numerator lattice');out.powerOfTwoLatticeChecks++;
    // At an exact rational lattice point use the next strict multiple.
    const latticePoint=(c/M)*M;must(latticePoint+M>latticePoint,'strict endpoint');out.integerLatticeConvention++;
    let chosen=null;
    for(let b=1n;b<=2n*d&&!chosen;b++){
      const a0=isqrt(2n*b*b)-b;
      for(let a of [a0,a0+1n]){
        const mid=2n*d*(a+b),goal=2n*(2n*d*b)**2n;
        if((mid-1n)**2n<=goal && goal<=(mid+1n)**2n){chosen=[a,b];break;}
      }
    }
    must(chosen!==null,'Dirichlet denominator bound at 2d');out.smallestDenominatorsTested++;
    const [a,b]=chosen;
    if(a*d===b*c){const mid=2n*d*(c+d);must((mid-1n)**2n<=2n*(2n*d*d)**2n,'self convergent size');out.selfApproximants++;}
    else{must((2n*b*(c+d)-1n)**2n>=2n*(2n*b*d)**2n,'nonself one-sided gap');out.nonselfGapChecks++;}
    for(const z of recent){const det=c*z.d-z.c*d;if(det){const mm=z.M<M?z.M:M;must(det%mm===0n,'determinant parity');out.crossDeterminants++;}}
    recent.push({c,d,M});
  }
  for(const [k,v]of Object.entries(out))must(v>0,'real positive control '+k);
  return out;
}
console.log(JSON.stringify({rational:run(),irrational:checkRealResidues()},null,2));
