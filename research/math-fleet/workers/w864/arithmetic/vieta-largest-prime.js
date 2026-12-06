"use strict";
function audit(limit=1000000000) {
  const bound=Math.floor(Math.sqrt(limit)),mark=new Uint8Array(bound+1),primes=[];
  for(let i=2;i<=bound;i++)if(!mark[i]){
    primes.push(i);for(let j=i*i;j<=bound;j+=i)mark[j]=1;
  }
  function largest(w){
    let last=1;
    for(let p of primes){
      if(p*p>w)break;
      while(w%p===0){last=p;w/=p;}
    }
    return Math.max(last,w);
  }
  const seen=new Set(),byParity={cube:0,odd:0,even:0};
  let maximum=0,worst=null;
  for(let g=2;g*g*g<=limit;g++){
    const G=BigInt(g),H=G*G,U=[0n,1n];
    for(let n=2;;n++){
      U.push(H*U[n-1]-U[n-2]);
      const k=G*U[n];if(k>BigInt(limit))break;
      let x,y;if(n%2===1){
        const m=(n-1)/2;x=U[m+1]-U[m];y=U[m+1]+U[m];
        if(y>2n*x)throw Error("odd block ratio");byParity.odd++;
      }else{
        const m=n/2;x=U[m];y=U[m+1]-U[m-1];
        if(y>H*x||y<x)throw Error("even block ratio");
        if(n===2)byParity.cube++;else{if(x<H||y**3n>G**4n*x**4n)throw Error("power bound");byParity.even++;}
      }
      if(G*x*y!==k)throw Error("Lucas identity");
      const p=largest(Number(k));if(BigInt(p)**7n>k**4n)throw Error("largest prime");
      const score=Math.log(p)/Math.log(Number(k));
      if(score>maximum){maximum=score;worst={g,n,k:k.toString(),largestPrime:p};}
      seen.add(Number(k));
    }
  }
  return {limit,representations:byParity,distinct:seen.size,maximumLogRatio:maximum,worst};
}
module.exports={audit};
if(require.main===module)console.log(JSON.stringify(audit(),null,2));
