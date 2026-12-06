"use strict";

// The returned bounds are integer numerators over the same exact denominator.
// Inputs p=2 or 3 put the ratio below every tested window. Their absent mass is 1/3.
const SCALE=2**44;
const LOG_SCALE=1n<<80n;
function primesThrough(n) {
  const composite=new Uint8Array(n+1),out=[];
  for(let p=2;p<=n;p++)if(!composite[p]) {
    if(p>=5)out.push(p);
    for(let j=p*p;j<=n;j+=p)composite[j]=1;
  }
  return out;
}
function ceilDiv(x,y){return (x+y-1n)/y;}
// Directed fixed-point evaluation of log(a/b) by the atanh series.
// For (a-b)/(a+b)<=1/3 the tail from power 61 is <2^-80.
function logBounds(a,b) {
  const x=a-b,y=a+b;
  if(x<0n||3n*x>y)throw Error("log range");
  let num=x,den=y,lower=0n;
  for(let j=1n;j<61n;j+=2n){lower+=(2n*LOG_SCALE*num)/(j*den);num*=x*x;den*=y*y;}
  return [lower,lower+31n];
}
function latticeCdf(Q,D,K,max) {
  const primes=primesThrough(Q),massScale=BigInt(SCALE),upper=new Float64Array(max+1);
  upper.fill(SCALE);
  let meanUnits=0n;
  for(const p of primes) {
    const P=BigInt(p),[a,b]=logBounds(P,P-1n);
    const rounded=t=>(2n*D*t+LOG_SCALE)/(2n*LOG_SCALE);
    if(rounded(a)!==rounded(b))throw Error("ambiguous jump rounding at "+p);
    const w=Number(rounded(a));
    // Each update is the ceiling of the true convex combination on the integer mass scale.
    for(let i=max;i>=w;i--)upper[i]-=Math.floor((upper[i]-upper[i-w])/p);
    for(let i=Math.min(max,w-1);i>=0;i--)upper[i]-=Math.floor(upper[i]/p);
    meanUnits+=ceilDiv(1000000n,P);
  }
  let factorial=1n;for(let j=2;j<=K+1;j++)factorial*=BigInt(j);
  const tail=ceilDiv(massScale*meanUnits**BigInt(K+1),1000000n**BigInt(K+1)*factorial);
  return {upper,primeCount:primes.length,tail};
}
function cutoffBins(Q,resolution=8192,K=16) {
  if(!Number.isInteger(Q)||Q<31||Q>50000||!Number.isInteger(resolution)||resolution<64||resolution>65536||
     !Number.isInteger(K)||K<2||K>100)throw Error("parameter range");
  const D=BigInt(Q)*BigInt(resolution),massScale=BigInt(SCALE);
  const windows=[];
  for(let j=-4;j<=4;j++) {
    const [a,b]=logBounds(16n*BigInt(Q),12n*BigInt(Q)+BigInt(j));
    const lo=Number((2n*D*a-BigInt(K)*LOG_SCALE)/(2n*LOG_SCALE));
    const hi=Number((2n*D*b+BigInt(K)*LOG_SCALE)/(2n*LOG_SCALE));
    if(lo<0)throw Error("window below supported lattice");
    windows.push({lo,hi});
  }
  const max=windows[0].hi;
  const {upper,primeCount,tail}=latticeCdf(Q,D,K,max);
  const correction=BigInt(primeCount)+2n*tail;
  const bins=[];
  for(let j=0;j<8;j++) {
    const low=BigInt(upper[windows[j].lo])-BigInt(upper[windows[j+1].hi])-correction;
    const high=BigInt(upper[windows[j].hi])-BigInt(upper[windows[j+1].lo])+correction;
    bins.push({j:j-4,lower:String(low<0n?0n:low),upper:String(high>massScale?massScale:high)});
  }
  return {Q,resolution,K,conditionalPrimeCount:primeCount,latticeCells:max+1,
    tailUpperMassUnits:String(tail),denominator:String(3n*massScale),normalizingSlopeFactor:16*Q,bins};
}
module.exports={cutoffBins,latticeCdf,logBounds,ceilDiv,SCALE,LOG_SCALE};
if(require.main===module)console.log(JSON.stringify(cutoffBins(Number(process.argv[2]),Number(process.argv[3]||8192),Number(process.argv[4]||16)),null,2));
