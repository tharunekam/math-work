// Exact ranked primes through a caller-specified bound, using one bit per odd candidate.
export function primeIndex(limit) {
  const wordCount=Math.ceil((limit+1)/64), bits=new Uint32Array(wordCount);
  function composite(x){const h=x>>>1;return ((bits[h>>>5]>>>(h&31))&1)!==0;}
  function cross(x){const h=x>>>1;bits[h>>>5]|=1<<(h&31);}
  cross(1);
  for(let p=3;p*p<=limit;p+=2)if(!composite(p))for(let x=p*p;x<=limit;x+=2*p)cross(x);
  function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
  const prev=new Uint32Array(wordCount);let count=1;
  for(let t=0;t<wordCount;t++){prev[t]=count;count+=pop(~bits[t]);}
  function rank(x){if(x===2)return 1;const h=x>>>1,t=h>>>5;return prev[t]+pop((~bits[t]) & (0xffffffff>>>(31-(h&31))));}
  // Every prospective factor is below limit/p_n; grow on demand.
  const primes=[0,2];let next=3;
  function at(k){while(primes.length<=k&&next<=limit){if(!composite(next))primes.push(next);next+=2;}return primes[k]??Infinity;}
  const prime = x=>x===2 || (x>=3 && (x&1)===1 && !composite(x));
  return {at, rank, prime};
}
