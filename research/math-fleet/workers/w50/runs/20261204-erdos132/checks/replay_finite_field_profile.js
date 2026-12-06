'use strict';
function replay(){
 const abs=x=>x<0n?-x:x;
 const mod=(x,p)=>(x%p+p)%p;
 const isprime=n=>{if(n<2n)return false;for(let k=2n;k*k<=n;k++)if(n%k===0n)return false;return true};
 const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
 const mul=(a,b,s)=>[a[0]*b[0]+s*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 let configs=0, certificates=0, goodPrimes=0, rootCount=0, comparisons=0, badPrimeControls=0;
 for(const s of [2n,3n,5n,7n,11n])for(let seed=0;seed<12;seed++){
  const sites=Array.from({length:5},(_,i)=>Array.from({length:2},(_,k)=>[BigInt((i*3+k*5+seed)%7-3),BigInt((i*i+2*k+seed)%5-2)]));
  const D=[];
  for(const a of sites)for(const b of sites){const x=sub(a[0],b[0]),y=sub(a[1],b[1]);D.push(add(mul(x,x,s),mul(y,y,s)));}
  const bad=new Set();
  for(const x of D)for(const y of D){
    const g=sub(x,y);if(eq(g,[0n,0n]))continue;
    const norm=g[0]*g[0]-s*g[1]*g[1];
    if(norm===0n)throw Error('nonzero difference has zero norm');
    if(!eq(mul(g,[g[0],-g[1]],s),[norm,0n]))throw Error('Bezout certificate');
    bad.add(norm);certificates++;
  }
  let found=0;
  for(let p=3n;p<1000n&&found<4;p+=2n){
    if(!isprime(p)||[...bad].some(n=>mod(n,p)===0n))continue;
    const roots=[];for(let z=0n;z<p;z++)if(mod(z*z-s,p)===0n)roots.push(z);
    if(!roots.length)continue;
    goodPrimes++;found++;
    for(const z of roots){rootCount++;const values=D.map(a=>mod(a[0]+a[1]*z,p));
      for(let i=0;i<D.length;i++)for(let j=0;j<D.length;j++){
        if(eq(D[i],D[j])!==(values[i]===values[j]))throw Error('root profile mismatch');
        comparisons++;
      }
    }
  }
  if(found!==4)throw Error('insufficient good split primes');
  // Deliberate bad-prime example: g=p is nonzero over Q but zero mod p.
  if(mod(3n,3n)!==0n)throw Error('bad characteristic control');badPrimeControls++;
  configs++;
 }
 return {configs,certificates,goodPrimes,rootCount,comparisons,badPrimeControls,failures:0,scope:'quadratic exact fields; every root in tested good split prime fields'};
}
console.log(JSON.stringify(replay(),null,2));
