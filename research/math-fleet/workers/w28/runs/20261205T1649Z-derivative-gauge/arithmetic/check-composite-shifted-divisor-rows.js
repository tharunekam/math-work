'use strict';
function audit(){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const ok=(v,s)=>{if(!v)throw Error(s);};
  const isPrime=v=>{for(let f=2;f*f<=v;f++)if(v%f===0)return false;return v>=2;};
  const data=[];const sites=Array.from({length:5000},(_,i)=>i).filter(isPrime);
  for(let p=3;p<5000;p+=2)if(isPrime(p)){
    const n=BigInt(p),div=[{d:1n,f:1n,rank:0,low:0n,high:0n}];
    for(const l of sites)if(l<p&&(p-1)%l===0){
      const q=BigInt(l),len=div.length;
      for(let i=0;i<len;i++){const z=div[i];div.push({d:z.d*q,f:z.f*(q-1n),rank:z.rank+1,low:z.low||q,high:q});}
    }
    for(const z of div.slice(1))data.push({...z,p:n,t:1n+(n-1n)*(z.d-z.f)/z.d});
  }
  const cnt={squarefreeBlocks:0,compositeBlocks:0,primeNumerators:0,
    positiveGroupInsertions:0,positiveCompositeInsertions:0,subunitCompositeFinal:0,
    dyadsWithMultipleFractions:0,properDivisorWins:0,multiplePrimeBestScores:0,
    groupedDefectIdentities:0,nestedPrimeOrderViolated:0};
  const seen=new Set();
  for(const {d,f,rank,p,t}of data){cnt.squarefreeBlocks++;if(rank>1)cnt.compositeBlocks++;
    ok(t*d===p*(d-f)+f && t>0n && t<p && gcd(t,p)===1n,'reduced prime numerator');cnt.primeNumerators++;
    const key=p+'/'+t;ok(!seen.has(key),'Euler fractional block injectivity');seen.add(key);
  }
  const qs=[];for(let j=11;j<=1200;j+=1)qs.push([BigInt(j),10n]);
  for(const z of data.filter((z,i)=>z.rank>=2&&i%13===0))qs.push([z.p*100n-1n,z.t*100n]);
  for(const [qn,qd] of qs){
    const bins=new Map();for(const {d,f,rank,low,p,t}of data){
      const den=d-f,un=d*qd-den*qn,h=p*qd-qn*t;
      if(un<=0n||h<=0n)continue;
      const vn=d*h,vd=un,yn=d,yd=den;
      const Pn=p*vd-vn,Pd=vd;
      ok(Pn*un===qn*f*vd,'positive intermediate Euler pole');
      ok(qn*(Pn*yd+Pd*(yn-yd))===qd*yn*Pn,'deleted effective value');
      ok(d*Pn*qd===qn*(d*Pd+den*(Pn-Pd)),'same rational recurrence');
      ok((p-1n)%d===0n,'genuine composite congruence');
      cnt.positiveGroupInsertions++;if(rank>1){cnt.positiveCompositeInsertions++;if(vn<vd)cnt.subunitCompositeFinal++;}
      // B is any disjoint support with all primes <p; d may contain a smaller factor than max B.
      if(rank>1&&p>23n&&d%23n!==0n&&low<23n)cnt.nestedPrimeOrderViolated++;
      // c=e_(Bdp)/e_B=d(p-q t); a'=1/(p-q t); exact euler calculation with B=1, x=1-1/q.
      ok((f*(p-1n)*qn-(qn-qd)*d*p)===d*h,'complete grouped defect');cnt.groupedDefectIdentities++;
      const K=24n;if(vn>K*vd||yn<K*yd)continue;
      ok(t*h<=2n*K*qd,'uniform reciprocal approximation');let Tn=1n,Td=1n,j=0;
      while(Tn*h>qd*Td){Td*=2n;j--;}while(2n*Tn*h<=qd*Td){Tn*=2n;j++;}
      bins.set(j,(bins.get(j)||0)+1);
    }
    for(const n of bins.values()){ok(n<=32*24+8,'uniform dyadic Farey packing');if(n>1)cnt.dyadsWithMultipleFractions++;}
  }
  for(const {d,p,rank}of data)if(rank>=2){
    const choices=data.filter(z=>z.p===p&&d%z.d===0n);let best=choices[0];
    for(const z of choices)if(z.d*z.d*(best.d-best.f)>best.d*best.d*(z.d-z.f))best=z;
    if(best.d!==d)cnt.properDivisorWins++;if(best.rank>=2)cnt.multiplePrimeBestScores++;
  }
  for(const [k,v]of Object.entries(cnt))ok(v>0,'positive control '+k);return cnt;
}
console.log(JSON.stringify(audit(),null,2));
