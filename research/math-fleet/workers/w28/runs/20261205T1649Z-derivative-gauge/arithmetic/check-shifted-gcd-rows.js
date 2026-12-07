'use strict';
function check(){
  const assert=(v,s)=>{if(!v)throw Error(s);};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const isPrime=(v)=>{for(let d=2;d*d<=v;d++)if(v%d===0)return false;return v>=2;};
  const ps=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
  const vals=[];for(let i=2;i<=1201;i++)if(isPrime(i))vals.push(BigInt(i));
  const stats={genuineEdges:0,nontrivialGcd:0,atLeastTwoShared:0,atLeastThreeShared:0,
    progressionFirstGaps:0,compositeProgressionChecks:0,factorialRowIdentities:0,
    integralFactorialLowerChecks:0};
  const patterns=[0x1f,0x3f,0x6b,0xeb,0x39f,0x7ff,0xfff,0xdef,0x6ce,0xc62];
  for(const mask of patterns){
    const factors=ps.filter((_,j)=>mask&(1<<j));
    let A=factors.reduce((n,p)=>n*p,1n),F=factors.reduce((n,p)=>n*(p-1n),1n);
    const all=[{d:1n,poly:1n,count:0}];
    const w=(p)=>BigInt(p.toString(2).length); // positive exact surrogate ≤6
    for(const r of factors){const take=all.length;for(let i=0;i<take;i++)all.push({d:all[i].d*r,poly:all[i].poly*w(r),count:all[i].count+1});}
    for(const [Qn,Qd]of [[101n,2n],[501n,4n],[901n,3n],[1501n,3n]]){
      // x=(F/A)(1-1/Q) gives the exact stated positive parent offset.
      const edges=vals.filter(p=>p>factors.at(-1)&&p*Qd>Qn&&
        (p*Qd-Qn)*F<=(Qn-Qd)*A).map(p=>({p,
        wt:(1000000n*Qd)/(p*Qd-Qn),delta:p*Qd-Qn}));
      stats.genuineEdges+=edges.length;
      for(const e of edges){
        const shared=factors.filter(r=>(e.p-1n)%r===0n);
        const prod=shared.reduce((n,r)=>n*r,1n);assert(prod===gcd(A,e.p-1n),'squarefree gcd factorization');
        if(prod>1n)stats.nontrivialGcd++;if(shared.length>=2)stats.atLeastTwoShared++;if(shared.length>=3)stats.atLeastThreeShared++;
        const ws=shared.reduce((n,r)=>n+w(r),0n);
        for(let k=1;k<=Math.min(shared.length,4);k++){
          if(ws<6n*BigInt(k))continue;
          let fact=1n,lower=1n;for(let j=0;j<k;j++){fact*=BigInt(j+1);lower*=ws-6n*BigInt(j);}
          const elementary=all.filter(z=>z.count===k&&prod%z.d===0n).reduce((n,z)=>n+z.poly,0n);
          assert(fact*elementary>=lower,'factorial restoration lower bound');stats.integralFactorialLowerChecks++;
        }
      }
      for(let k=1;k<=4;k++){
        let before=0n,after=0n;
        for(const e of edges){let elem=[1n,0n,0n,0n,0n];for(const r of factors)if((e.p-1n)%r===0n)for(let j=k;j>0;j--)elem[j]+=w(r)*elem[j-1];before+=e.wt*elem[k];}
        for(const z of all.filter(s=>s.count===k)){
          const hits=edges.filter(e=>(e.p-1n)%z.d===0n);after+=z.poly*hits.reduce((n,e)=>n+e.wt,0n);
          if(k>=2&&hits.length)stats.compositeProgressionChecks++;
          for(let j=1;j<hits.length;j++){assert(hits[j].delta-hits[j-1].delta>=z.d*Qd,'modulus spacing in offset');stats.progressionFirstGaps++;}
        }
        assert(before===after,'weighted tuple sum before/after progression grouping');stats.factorialRowIdentities++;
      }
    }
  }
  for(const [k,v]of Object.entries(stats))assert(v>0,'positive control '+k);
  return stats;
}
console.log(JSON.stringify(check(),null,2));
