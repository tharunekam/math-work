"use strict";

function checkReturnRatios(){
  const primes=[2n,3n,5n,7n,11n,13n];
  function gcd(a,b){while(b){const c=a%b;a=b;b=c}return a<0n?-a:a}
  function fraction(n,d){const a=gcd(n,d);return [n/a,d/a]}
  const masks=Array.from({length:1<<primes.length},(_,i)=>primes.map((p,k)=>Number(Boolean(i&(1<<k)))));
  function ratio(m){let a=1n,b=1n;for(let i=0;i<primes.length;i++)if(m[i]){a*=primes[i]-1n;b*=primes[i]}return fraction(a,b)}
  const atoms=masks.map(ratio),returns=new Map();
  for(let a=0;a<masks.length;a++)for(let b=0;b<masks.length;b++){
    const q=fraction(atoms[b][0]*atoms[a][1],atoms[b][1]*atoms[a][0]);
    const delta=masks[b].map((u,i)=>u-masks[a][i]);
    const k=q.join('/');if(returns.has(k)&&String(returns.get(k))!==String(delta))throw Error('nonunique Euler word');returns.set(k,delta);
  }
  let rationalTests=0;
  for(const u of returns.values()){
    if(!u.some(Boolean))continue;
    for(let n=1;n<=5;n++)for(let m=-7;m<=7;m++){
      if(gcd(BigInt(m),BigInt(n))!==1n)continue;
      const valid=u.every(v=>v*m%n===0 && Math.abs(v*m/n)<=1);
      if(valid!==(n===1&&Math.abs(m)<=1))throw Error('rational exponent returned a forbidden signed word');
      rationalTests++;
    }
  }
  let a=1n,b=1n;const reflection=[];
  for(const p of primes){
    [a,b]=fraction(a*4n*(p-1n),b*p*p);
    reflection.push({through:String(p),squaredHellinger:String(a)+'/'+String(b)});
  }
  return {primeAlphabet:primes.map(String),orderedMaskPairs:masks.length**2,distinctReturnRatios:returns.size,rationalPowerTests:rationalTests,finiteReflectionBounds:reflection,scope:'Exact finite controls for Euler coordinates and reflection. The infinite return-rank, tail ergodicity and Six Exponentials arguments are in the paper.'};
}

console.log(JSON.stringify(checkReturnRatios(), null, 2));
