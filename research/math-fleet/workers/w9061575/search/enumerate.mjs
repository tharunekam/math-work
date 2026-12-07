// Exact odd-only sieve. For every n, minimize the final prime among i < j.
// Run: node enumerate.mjs [positive upper bound, at most 300000000]
import {primeIndex} from "./prime-index.mjs";

function witnesses(limit) {
  const {at,rank,prime}=primeIndex(limit);

  const result=[];
  for(let n=1;n<=86;n++){
    let best=null,cut=limit;
    for(let i=1;;i++){
      const a=at(i*n);if(a*a-2>=cut)break;
      for(let j=i+1;;j++){
        const b=at(j*n), x=a*b-2;if(x>cut)break;
        if(prime(x)&&rank(x)%n===0){best={n,k:rank(x)/n,i,j,p:a,q:b,s:x};cut=x-1;break;}
      }
    }
    result.push(best);
  }
  return result;
}
const limit=Number(process.argv[2]??300000000);
if (!Number.isSafeInteger(limit)||limit<2||limit>300000000) throw Error('invalid sieve bound');
process.stdout.write(JSON.stringify(witnesses(limit),null,2)+'\n');
