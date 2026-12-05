// Independent fixed-point enclosures. Use three different small log arguments.
import { createHash } from 'node:crypto';

const grid = 1n << 4608n, terms = 1100;
const ceil = (a,b) => (a+b-1n)/b;
function logPair(a,b) {
  let low=grid*a/b, high=ceil(grid*a,b), lowerSum=0n, upperSum=0n;
  for (let j=0;j<terms;j++) {
    const odd=BigInt(2*j+1);
    lowerSum+=2n*low/odd; upperSum+=ceil(2n*high,odd);
    low=low*a*a/(b*b); high=ceil(high*a*a,b*b);
  }
  upperSum+=ceil(2n*high*b*b,BigInt(2*terms+1)*(b*b-a*a));
  return [lowerSum,upperSum];
}
// log 2=log(4/3)+log(3/2), log_2(53)=6-log(64/53)/log(2).
const a=logPair(1n,7n), b=logPair(1n,5n), c=logPair(11n,117n);
const log2=[a[0]+b[0],a[1]+b[1]];
let lower=[6n*log2[0]-c[1],log2[0]], upper=[6n*log2[1]-c[0],log2[1]];
const low=lower, high=upper;
const bits=[32,64,128,256,512,1024,2048,4096];
let oldP=0n, oldQ=1n, p=1n, q=0n, count=0, worst=[1n,1n], ends=[], worstPair;
const hash=createHash('sha256');
while (!ends.length || ends.at(-1)[0]!==4096) {
  const part=lower[0]/lower[1];
  if (part!==upper[0]/upper[1]) throw Error('Logarithm accuracy exhausted');
  const prev=q;
  [oldP,p]=[p,part*p+oldP]; [oldQ,q]=[q,part*q+oldQ];
  const determinant=p*oldQ-oldP*q;
  if (determinant!==1n && determinant!==-1n) throw Error('Non-unimodular pair');
  const abs=x=>x<0n?-x:x;
  for (const [n,d] of [low,high]) {
    if (abs(n*q-d*p)*q>=d) throw Error('Approximation not certified');
  }
  hash.update(q.toString()+'\n'); count++;
  if (prev && q*worst[1]>prev*worst[0]) {
    worst=[q,prev]; worstPair=[prev.toString(),q.toString()];
  }
  while (ends.length<bits.length && q*q>=1n<<BigInt(bits[ends.length])) {
    ends.push([bits[ends.length],Number(ceil(worst[0],worst[1]))]);
  }
  const nextLower=[upper[1],upper[0]-part*upper[1]];
  const nextUpper=[lower[1],lower[0]-part*lower[1]];
  lower=nextLower; upper=nextUpper;
}
console.log(JSON.stringify({count, max_ratio_by_exponent_bits:ends, worst_pair:worstPair,
  final_denominator:q.toString(), sequence_sha256:hash.digest('hex')},null,2));
