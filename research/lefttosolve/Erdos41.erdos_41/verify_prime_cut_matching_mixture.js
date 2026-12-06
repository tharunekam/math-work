"use strict";
function regression(){
  let seed=93284712, rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
  function b3(a){const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let x=a[i]+a[j]+a[k];if(s.has(x))return false;s.add(x)}return true}
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const rows=[[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]];
  for(let r=0;r<40;r++){let a=[0];while(a.length<12){let x=a[a.length-1]+1+rnd(80);while(!b3([...a,x]))x++;a.push(x)}rows.push(a)}
  let cases=0, labels=0, divisors=0, mixtures=0, nontrivial=0, exactMatching=0, commonChecks=0;
  // Component masses are integral, each factor has total 12, and weights are 1/R.
  function factor(xs){const d=new Map();for(let i=0;i<12;i++){const x=xs[rnd(xs.length)];d.set(x,(d.get(x)||0)+1)}return d}
  for(const a of rows){
    check(b3(a),"row");
    for(let trial=0;trial<70;trial++){
      let Q=2+rnd(Math.max(2,Math.floor(a.at(-1)/5))),P=a.filter(x=>x<=2*Q),F=a.filter(x=>x>2*Q && rnd(5)!==0);
      const S=[];for(let q=Q;q<=2*Q;q++)if(prime(q))S.push(q);
      if(!P.length||!F.length||!S.length)continue;
      const m=F.length,p=P.length,N=a.at(-1);let e=0,power=1;while(power<=N/Q){power*=Q;e++}
      // Avoid floating point at an integer power boundary.
      while(power*Q<=N){power*=Q;e++}
      let L=0,lab=new Set(),bad0=new Set(),T=new Map(S.map(q=>[q,0])),bad=new Map(S.map(q=>[q,new Set()]));
      for(const x of F)for(const y of F)if(x!==y){
        if(Math.abs(x-y)<2*Q){L++;bad0.add(x);for(const z of P){const v=z+x-y;check(!lab.has(v)&&v>=-2*Q&&v<=4*Q,"signed label");lab.add(v);labels++}}
        let c=0;for(const q of S)if((x-y)%q===0){c++;T.set(q,T.get(q)+1);bad.get(q).add(x)}
        check(c<=e,"divisors");divisors++;
      }
      check(p*L<=6*Q+1,"capacity");check([...T.values()].reduce((x,y)=>x+y,0)<=e*m*(m-1),"total");
      const good=S.filter(q=>T.get(q)*S.length<=2*e*m*(m-1));check(good.length*2>=S.length,"good half");cases++;
      for(let z=0;z<12;z++){
        const R=1+rnd(Math.max(1,m)),U=[...new Set(Array.from({length:R},()=>good[rnd(good.length)]))];
        const cut=Array.from({length:R},(_,i)=>i<U.length?U[i]:U[rnd(U.length)]);
        let Bset=new Set(bad0);for(const q of U)for(const x of bad.get(q))Bset.add(x);
        let E=F.filter(x=>!Bset.has(x)),B=Bset.size,Bupper=Math.min(m,L+U.reduce((t,q)=>t+T.get(q),0));check(B<=Bupper,"deletion");
        for(const q of U){check(new Set(E.map(x=>Math.floor(x/q))).size===E.length,"quotient matching");check(new Set(E.map(x=>x%q)).size===E.length,"residue matching");commonChecks+=2}
        let mass=new Map(F.map(x=>[x,0]));
        for(const q of cut){let u=factor([...new Set(F.map(x=>Math.floor(x/q))),Math.floor(N/q)+1]),v=factor([...new Set(F.map(x=>x%q))]);for(const x of F)mass.set(x,mass.get(x)+(u.get(Math.floor(x/q))||0)*(v.get(x%q)||0))}
        const d=BigInt(144*R*m);let n=0n;
        for(const x of F){const a=BigInt(144*R),b=BigInt(m*mass.get(x));n+=a<b?a:b}
        let rem=n-BigInt(B*144*R);if(rem>0n)check(rem*rem*BigInt(m)<=BigInt(R)*d*d,"overlap");
        let r2=n-BigInt(Bupper*144*R);if(r2>0n)check(r2*r2*BigInt(m)<=BigInt(R)*d*d,"finite bound");
        if(Bupper<m && (m-Bupper)*(m-Bupper)>R*m)nontrivial++;
        mixtures++;
      }
    }
  }
  for(const m of [16,36,64,100,144])for(let R=1;R<=m;R++)if(m%R===0&&Number.isInteger(Math.sqrt(m/R))){
    const k=Math.sqrt(m/R),q=m+1, F=Array.from({length:m},(_,i)=>i*(q+1));
    let hit=0;for(const x of F){const i=Math.floor(x/q);if(i<R*k){const g=Math.floor(i/k);check(g<R&&x%q===i,"sharp model");hit++}}
    check(hit*hit===R*m&&R*k*k===m,"sharp equality");exactMatching++;
  }
  return {rows:rows.length,cases,labels,divisors,mixtures,nontrivial,commonChecks,exactMatching}
}
console.log(JSON.stringify(regression(),null,2));
