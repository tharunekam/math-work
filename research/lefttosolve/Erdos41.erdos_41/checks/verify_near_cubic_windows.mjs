// Check exact rank placement, B3 uniqueness and the quadratic error bound for finite extensions.
import assert from "node:assert/strict";

function check(prime,prefix,lambdaDenominator) {
  const p=BigInt(prime), R=6n*p, alpha=18n*BigInt(lambdaDenominator)**3n;
  assert(prime>3);
  for(let j=2;j*j<=prime;j++) assert(prime%j!==0);
  const N=Math.floor(prime/lambdaDenominator), first=Math.ceil(N/2);
  const A=prefix.map(BigInt), used=[];
  function encode(x) {return x*R*R + ((x*x)%p)*R + ((x*x*x)%p);}
  function parameter(n) {
    const y=(alpha*BigInt(n)**3n)/(R*R);
    return 1n+4n*((y-1n)/4n);
  }
  for(let x=1n;A.length<first-1;x+=4n){
    assert(x<parameter(first));A.push(encode(x));used.push(x);
  }
  let maxError=0n;
  for(let n=first;n<=N;n++){
    const x=parameter(n);
    assert(x>0n&&x<p&&x%4n===1n&&(!used.length||x>used[used.length-1]));
    const v=encode(x), target=alpha*BigInt(n)**3n;
    const e=v>target?v-target:target-v;
    assert(e<5n*R*R);if(e>maxError)maxError=e;
    A.push(v);used.push(x);
  }
  assert.equal(A.length,N);
  for(let i=1;i<N;i++)assert(A[i-1]<A[i]);
  const sums=new Set();
  for(let i=0;i<N;i++)for(let j=i;j<N;j++)for(let k=j;k<N;k++){
    const s=A[i]+A[j]+A[k];assert(!sums.has(s));sums.add(s);
  }
  assert.equal(sums.size,N*(N+1)*(N+2)/6);
  return {prime,N,first,prefix,distinctSums:sums.size,maxError:String(maxError),bound:String(5n*R*R)};
}
console.log(JSON.stringify([check(4001,[1,2,5],80),check(10007,[1,2,5],80)]));
