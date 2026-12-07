"use strict";
function audit(){
  let rng=20261207; function rand(n){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%n;}
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
  function bgcd(a,b){while(b){[a,b]=[b,a%b]}return a}
  function tau(n){let s=0;for(let d=1;d<=n;d++)if(n%d===0)s++;return s}
  let cases=0,pairChecks=0,sitePairs=0,energyChecks=0,zeroHeavy=0,positiveHeavy=0,sharedPrimeAll=0;
  for(let trial=0;trial<1200;trial++){
    const X=20+rand(161), L=4+2*rand(8), g=1+rand(5);
    const avail=Array.from({length:X-Math.floor(X/2)},(_,i)=>Math.floor(X/2)+1+i).filter(d=>trial%3===0?d%g===0:true);
    for(let i=avail.length-1;i>0;i--){let j=rand(i+1);[avail[i],avail[j]]=[avail[j],avail[i]]}
    const D=avail.slice(0,Math.min(avail.length,2+rand(22))), r=D.length;
    if(r<2)continue;
    const rows=D.map(d=>{const a=rand(X*L);return Array.from({length:L},(_,j)=>a+j*d)});
    const counts=new Map();
    for(const row of rows)for(const u of row)for(const v of row)if(u!==v){const key=u+","+v;counts.set(key,(counts.get(key)||0)+1);}
    const moment=[...counts.values()].reduce((a,b)=>a+b*b,0);sitePairs+=counts.size;
    const gcds=D.map(e=>D.map(f=>gcd(e,f)));
    const sumSq=gcds.reduce((s,a,i)=>s+a.reduce((t,v,j)=>t+(i!==j?v*v:0),0),0);
    if(X*X*moment>r*L*L*X*X+128*L*L*sumSq)throw Error("actual fibre moment");
    if(D.every(d=>d%2===0))sharedPrimeAll++;
    for(const G of [1,2,3,5,8,13,21,34,55]){
      const Delta=Math.max(...gcds.map((a,i)=>a.filter((h,j)=>i!==j&&h>G).length));
      if(Delta===0)zeroHeavy++;else positiveHeavy++;
      if(sumSq>r*(r-1)*G*G+r*Delta*X*X)throw Error("gcd cutoff");
      const M=Array.from({length:4*L+1},(_,b)=>b===0?0:D.filter(e=>e%b===0).length);
      if(M.some((x,b)=>b>G&&x>Delta+1))throw Error("large divisor reuse");
      let den=1n;for(let b=1;b<=Math.max(G,4*L);b++){const B=BigInt(b);den=den/bgcd(den,B)*B}
      let energy=0n;for(let b=1;b<=4*L;b++){let inner=0;for(const f of D)inner+=gcd(b,f);energy+=BigInt(M[b]*inner)*(den/BigInt(b));}
      let H=0n;for(let b=1;b<=G;b++)H+=den/BigInt(b);
      const T=Math.max(...Array.from({length:G},(_,j)=>tau(j+1)));
      const upper=BigInt(r*(r-1)*T)*H+BigInt(8*r*L*(Delta+1))*den;
      if(energy>upper)throw Error("endpoint energy");
      pairChecks+=r*(r-1);energyChecks++;
    }
    cases++;
  }
  if(!zeroHeavy||!positiveHeavy||!sharedPrimeAll)throw Error("coverage");
  const D=[12,18,24], G=1, claimedDelta=0;
  const negativeControl=D.filter(e=>e%6===0).length>claimedDelta+1;
  if(!negativeControl)throw Error("negative control");
  return {seed:20261207,configurations:cases,orderedGcdPairChecks:pairChecks,actualOrderedSitePairs:sitePairs,endpointEnergyChecks:energyChecks,zeroHeavyCases:zeroHeavy,positiveHeavyCases:positiveHeavy,allEvenFamilies:sharedPrimeAll,negativeControlRejected:negativeControl,failures:0};
}
console.log(JSON.stringify(audit(),null,2));
