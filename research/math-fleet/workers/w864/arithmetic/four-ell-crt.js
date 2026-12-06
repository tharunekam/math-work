"use strict";
const primes=[41n,17n,193n,21523361n,926510094425921n,1716841910146256242328924544641n,257n,275201n,138424618868737n,3913786281514524929n,153849834853910661121n];
function pow(a,e,m){let r=1n;for(;e;e>>=1n,a=a*a%m)if(e&1n)r=r*a%m;return r;}
function roots(p){
  let b=2n;while(pow(b,(p-1n)/2n,p)!==p-1n)b++;
  const z=pow(b,(p-1n)/8n,p),inv4=pow(4n,p-2n,p);
  const roots=[1n,3n,5n,7n].map(j=>pow(z,j,p)*inv4%p);
  if(new Set(roots).size!==4||roots.some(x=>pow(4n*x,4n,p)!==p-1n))throw Error("fourth roots");
  return roots;
}
function run(){
  const local=primes.map(roots), r=primes.length, counts=Array(r+1).fill(0),candidates=new Map();
  let visited=0;
  function subset(index,D,selected){
    if(index<r){subset(index+1,D,selected);subset(index+1,D*primes[index],[...selected,index]);return;}
    if(!selected.length)return;
    const mods=selected.map(j=>primes[j]),offsets=selected.map((j,i)=>{
      const z=D/mods[i],inv=pow(z,mods[i]-2n,mods[i]);
      return local[j].map(x=>x*inv%mods[i]*z);
    });
    const low=D-1n;
    function collect(i,x){
      if(i===mods.length){
        visited++;counts[i]++;
        if(x>1n&&low%x===0n){
          if((4n*x)**4n%D!==D-1n)throw Error("CRT residue");
          const key=String(x);if(!candidates.has(key))candidates.set(key,[]);
          candidates.get(key).push(String(D));
        }
        return;
      }
      for(const y of offsets[i]){let n=x+y;if(n>=D)n-=D;collect(i+1,n);}
    }
    collect(0,0n);
  }
  subset(0,1n,[]);
  if(visited!==5**r-1)throw Error("incomplete CRT enumeration");
  return {primeFactors:primes.map(String),distinctSubsets:2**r-1,visited,byCardinality:counts,candidates:Object.fromEntries(candidates)};
}
module.exports={run,primes,pow,roots};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
