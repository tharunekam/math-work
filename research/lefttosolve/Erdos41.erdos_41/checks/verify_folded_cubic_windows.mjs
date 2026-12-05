// Exact rank assignment after folding several periods of the most significant digit.
import assert from "node:assert/strict";

function experiment(prime,alphaNumber) {
  const p=BigInt(prime), R=6n*p, alpha=BigInt(alphaNumber), N=Math.floor(prime/16);
  const prefix=[1n,2n,5n], H=4*(Math.ceil(alphaNumber/(144*16**3))+3);
  assert(prime>2*H);
  for(let t=2;t*t<=prime;t++)assert(prime%t!==0);
  const bins=[];
  for(let low=0;low<prime;low+=H){
    const high=prime-low<2*H?prime:low+H;
    bins.push({low,high,next:low});if(high===prime)break;
  }
  const higher=[], residues=new Set();
  for(let n=1;n<=N;n++){
    const k=BigInt(n), num=2*n<=N?alpha*BigInt(N)**2n*k:4n*alpha*k**3n;
    const den=16n*R*R;
    const yf=num/den, period=yf/p, r=Number(yf%p);
    const b=bins.find(b=>b.low<=r&&r<b.high);
    assert(b.next<b.high);
    const residue=b.next++;assert(!residues.has(residue));residues.add(residue);
    const z=period*p+BigInt(residue);
    if(higher.length)assert(z>higher[higher.length-1]);
    higher.push(z);
    assert((z*den-num)**2n<=(BigInt(2*H)*den)**2n);
  }
  const A=prefix.slice();let maxError=0n;
  for(let n=A.length+1;n<=N;n++){
    const z=higher[n-1], w=(4n*z+1n)*R*R+(z*z%p)*R+(z**3n%p);
    assert(w>A[A.length-1]);A.push(w);
    if(2*n>=N){
      const diff=w-alpha*BigInt(n)**3n, e=diff<0n?-diff:diff;
      assert(e<=(BigInt(8*H+1)*R*R)+(p-1n)*(R+1n));
      if(e>maxError)maxError=e;
    }
  }
  const sums=new Set();
  for(let i=0;i<N;i++)for(let j=i;j<N;j++)for(let k=j;k<N;k++){
    const w=A[i]+A[j]+A[k];assert(!sums.has(w));sums.add(w);
  }
  return {prime,N,periods:Number(higher.at(-1)/p)+1,bins:bins.length,
    maxError:String(maxError),distinctSums:sums.size};
}
console.log(JSON.stringify([experiment(1019,2**24),experiment(1523,2**24)]));
