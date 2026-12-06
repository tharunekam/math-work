"use strict";
// Independent odd-only segmented Eratosthenes. Answer each requested
// inclusive endpoint as its containing segment is scanned, without reusing
// any recurrence or rank value of the Lehmer generator.
function verify(entries,blockOdds=1<<18){
  const by=entries.slice().sort((a,b)=>a.endpoint-b.endpoint),end=by.at(-1).endpoint,root=Math.floor(Math.sqrt(end))+1;
  const small=new Uint8Array(root+1),primes=[];
  for(let p=2;p<=root;p++)if(!small[p]){primes.push(p);for(let u=p*p;u<=root;u+=p)small[u]=1;}
  let qi=0,count=0,blocks=0;const actual=[];
  function close(n){while(qi<by.length&&by[qi].endpoint<=n){const e=by[qi++];if(e.rank!==count)throw Error("rank disagreement at "+e.endpoint+": "+count+" versus "+e.rank);actual.push([e.k,e.iteration,e.endpoint,count]);}}
  close(1);count=1;close(2);
  for(let lo=3;lo<=end;lo+=2*blockOdds){
    const hi=Math.min(end,lo+2*blockOdds-1),size=Math.floor((hi-lo)/2)+1,bad=new Uint8Array(size);
    for(const p of primes){if(p===2)continue;if(p*p>hi)break;let v=Math.max(p*p,Math.ceil(lo/p)*p);if(v%2===0)v+=p;for(let t=(v-lo)/2;t<size;t+=p)bad[t]=1;}
    for(let t=0;t<size;t++){if(!bad[t])count++;const val=lo+2*t;if(qi<by.length&&by[qi].endpoint<=val+1)close(val+1);}
    blocks++;
  }
  close(end);if(qi!==by.length)throw Error("Endpoint coverage incomplete");
  return {end,block_odds:blockOdds,blocks,base_prime_count:primes.length,verified:actual.length,actual};
}
module.exports={verify};
