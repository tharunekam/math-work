'use strict';
function check(){
  const ps=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n];
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const ensure=(ok,s)=>{if(!ok)throw Error(s);};
  const labels=[{D:1n,f:1n,top:1n,mask:0}];
  for(const p of ps){const lim=labels.length;for(let i=0;i<lim;i++){const z=labels[i];labels.push({D:z.D*p,f:z.f*(p-1n),top:p,mask:i|lim});}}
  const counts={powerEligibleLabels:0,nonemptyStrips:0,multipleStrips:0,exactScaleRatios:0,rootRestorations:0,shiftedFactorEdges:0,sharedNotLargest:0,coreNeedsPowerEnlargement:0,positiveProductTests:0,subunitProductTests:0,checkedPrimeCancellationRuns:0};
  for(const [a,b]of [[3n,4n],[2n,3n],[5n,8n],[11n,29n],[3n,10n]]){
    for(const original of labels){
      const Tn=b*original.D,Td=b*original.f-a*original.D;
      if(Td<=0n||original.top*Td**3n>Tn**3n)continue;
      counts.powerEligibleLabels++;let now=original,removed=[],bottom=0n;
      while(now.mask && now.top*(b*now.f-a*now.D)>b*now.D){
        const mi=ps.indexOf(now.top),next=labels[now.mask^(1<<mi)],nd=b*now.f-a*now.D,dd=b*next.f-a*next.D;
        ensure(dd>0n && now.D*dd>=next.D*nd && now.D*dd<=3n*next.D*nd,'exact monotone deletion bound');counts.exactScaleRatios++;
        removed.push(now.top);now=next;
      }
      const Fn=b*now.D,Fd=b*now.f-a*now.D;bottom=removed.reduce((n,r)=>n*r,1n);
      ensure(bottom*now.D===original.D&&now.top*Fd<=Fn,'root plus restored unordered set');counts.rootRestorations++;
      ensure(Tn*Fd<=3n**BigInt(removed.length)*Fn*Td,'iterated scale bound');
      for(const r of removed)ensure(r*Fd>=Fn && r*Fd**3n<=(3n**BigInt(removed.length)*Fn)**3n,'permitted reciprocal-product support');
      if(removed.length)counts.nonemptyStrips++;if(removed.length>=2)counts.multipleStrips++;
    }
  }
  function prime(k){for(let d=2;d*d<=k;d++)if(k%d===0)return false;return k>=2;}
  const pp=[];for(let p=3;p<=307;p++)if(prime(p))pp.push(BigInt(p));
  for(const A of labels.filter(v=>v.mask<1024 && v.mask)){
    for(const p of pp){
      if(p<=A.top)continue;
      const shared=ps.filter(l=>A.D%l===0n&&(p-1n)%l===0n);
      if(!shared.length)continue;
      const l=shared.at(-1),D=labels[A.mask^(1<<ps.indexOf(l))];
      for(const [vn,vd]of [[1n,4n],[1n,2n],[1n,1n],[3n,1n]]){
        // Choose x=R_A(1-1/P) so P=p-v exactly.
        const Pn=p*vd-vn,Pd=vd;if(Pn<=Pd)continue;
        const a=A.f*(Pn-Pd),b=A.D*Pn,den=b*D.f-a*D.D,qn=b*D.f;
        ensure(qn*(Pn+(l-1n)*Pd)===den*l*Pn,'formal deleted core Q at the real centre');
        const un=l*den-qn;ensure(un>0n && un*(Pn+(l-1n)*Pd)===den*l*(l-1n)*Pd,'formal first positive offset');
        ensure(p%l===1n&&D.D*l===A.D&&gcd(D.D,l)===1n,'true shared congruence');counts.shiftedFactorEdges++;
        if(l<A.top)counts.sharedNotLargest++;
        if(D.top*(b*D.f-a*D.D)>b*D.D)counts.coreNeedsPowerEnlargement++;
        if(vn*l*l>=vd*p){counts.positiveProductTests++;if(vn<vd)counts.subunitProductTests++;}
      }
    }
  }
  for(const chain of [[3n,7n,29n],[5n,11n,23n,47n],[11n,23n,47n,283n]]){
    for(const seed of [{d:1n,f:1n},{d:2n,f:1n}]){
      let n=seed.d,f=seed.f,earlier=0n;
      for(const p of chain){
        if(earlier)ensure((p-1n)%earlier===0n,'each preceding factor cancels');
        n*=p;f*=p-1n;const denom=n/gcd(n,f);ensure(denom%p===0n&&seed.d%(denom/p)===0n,'residual denominator divides seed');
        counts.checkedPrimeCancellationRuns++;earlier=p;
      }
    }
  }
  for(const [k,v]of Object.entries(counts))ensure(v>0,'positive check '+k);return counts;
}
console.log(JSON.stringify(check(),null,2));
