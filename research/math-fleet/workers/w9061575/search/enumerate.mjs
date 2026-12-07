// Exact odd-only sieve. For every n, minimize the final prime among i < j.
// Run: node enumerate.mjs [positive upper bound, at most 300000000]
function witnesses(limit) {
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
  const result=[];
  for(let n=1;n<=86;n++){
    let best=null,cut=limit;
    for(let i=1;;i++){
      const a=at(i*n);if(a*a-2>=cut)break;
      for(let j=i+1;;j++){
        const b=at(j*n), x=a*b-2;if(x>cut)break;
        if((x===2||x%2===1&&!composite(x))&&rank(x)%n===0){best={n,k:rank(x)/n,i,j,p:a,q:b,s:x};cut=x-1;break;}
      }
    }
    result.push(best);
  }
  return result;
}
const limit=Number(process.argv[2]??300000000);
if (!Number.isSafeInteger(limit)||limit<2||limit>300000000) throw Error('invalid sieve bound');
process.stdout.write(JSON.stringify(witnesses(limit),null,2)+'\n');
