// Verify both the integer representation band and the real prefix bound.
"use strict";

const scale = 10n ** 12n;
const ceilDiv = (a, b) => (a + b - 1n) / b;

// Enclose log((1+z)/(1-z)) at z=numerator/denominator <= 1/3.
// The remainder after z^29 is at most (9/4) 3^-31 < 1/scale.
function twiceAtanh(numerator, denominator) {
  const zl = scale*numerator/denominator, zh = ceilDiv(scale*numerator,denominator);
  const z2l = zl*zl/scale, z2h = ceilDiv(zh*zh,scale);
  let pl=zl, ph=zh, lo=0n, hi=0n;
  for (let j=0n; j<15n; ++j) {
    const odd=2n*j+1n;
    lo += pl/odd; hi += ceilDiv(ph,odd);
    pl=pl*z2l/scale; ph=ceilDiv(ph*z2h,scale);
  }
  return [2n*lo,2n*hi+1n];
}
const logTwo=twiceAtanh(1n,3n);
function logInteger(m) {
  const k=BigInt(m.toString(2).length-1), base=1n<<k;
  const [a,b]=twiceAtanh(m-base,m+base);
  return [k*logTwo[0]+a,k*logTwo[1]+b];
}

function atanReciprocal(q) {
  let lo=0n,hi=0n;
  for(let j=0n;j<12n;++j) {
    const odd=2n*j+1n, den=odd*q**odd;
    const l=scale/den,h=ceilDiv(scale,den);
    if (j%2n===0n) {lo+=l;hi+=h;} else {lo-=h;hi-=l;}
  }
  // The next term is positive and less than one scaled unit.
  return [lo,hi+1n];
}
const atan5=atanReciprocal(5n), atan239=atanReciprocal(239n);
const pi=[16n*atan5[0]-4n*atan239[1],16n*atan5[1]-4n*atan239[0]];
const denominator=[pi[0]*logTwo[0]/scale,ceilDiv(pi[1]*logTwo[1],scale)];

function sqrtFloor(x) {
  if (x<2n) return x;
  let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));
  while(true) {
    const z=(y+x/y)/2n;
    if (z>=y) return y;
    y=z;
  }
}

// Square the signed residual polynomial using fixed-width nonnegative digits.
// Each true coefficient of the shifted polynomial is less than the digit base.
function quadraticCertificate(scaledError, widths) {
  const size=scaledError.length, unit=scale*scale;
  const digits=(4n*BigInt(size)*unit).toString(16).length;
  const shifted=scaledError.map(e=>e+scale);
  const packed=BigInt("0x"+shifted.map(x=>x.toString(16).padStart(digits,"0")).reverse().join(""));
  const product=(packed*packed).toString(16).padStart((2*size-1)*digits,"0");
  let prefix=0n,uncertainty=0n,highest=null,lowest=null,highestAt=-1,lowestAt=-1;
  let maxUpper=-(BigInt(size)+1n)*unit,minLower=(BigInt(size)+1n)*unit;
  let largestSquare=0n,largestLevel=1n,squareWitness=0;
  for(let n=0;n<size;n++){
    prefix+=shifted[n]; uncertainty+=2n*scale*widths[n];
    const end=product.length-n*digits;
    const center=BigInt("0x"+product.slice(end-digits,end))-2n*scale*prefix+BigInt(n+1)*unit;
    // Each true and approximating residual has magnitude at most scale.
    // The two factors in each product cost at most one input width apiece.
    const lo=center-uncertainty,hi=center+uncertainty;
    const level=BigInt((n+1).toString(2).length);
    const abs=hi>-lo?hi:-lo;
    const sq=abs*abs;
    if(sq*largestLevel>largestSquare*level){largestSquare=sq;largestLevel=level;squareWitness=n;}
    if(hi>maxUpper) maxUpper=hi;
    if(lo<minLower) minLower=lo;
    if(highest===null||lo>highest){highest=lo;highestAt=n;}
    if(lowest===null||hi<lowest){lowest=hi;lowestAt=n;}
    if(n<32||n===size-1||n%509===0){
      let direct=0n;
      for(let j=0;j<=n;j++) direct+=scaledError[j]*scaledError[n-j];
      if(direct!==center) throw new Error("Packed convolution mismatch at "+n);
    }
  }
  const million=1000000n;
  const squareUnits=ceilDiv(largestSquare*million*million,largestLevel*unit*unit);
  const k=sqrtFloor(squareUnits);
  const safeK=k+(k*k<squareUnits?1n:0n);
  return {maxAbsPerSqrtDyadicLevelAtMost:Number(safeK)/Number(million),dyadicUpperWitness:squareWitness,
    denominator:unit.toString(),minimumNumeratorEnclosure:[minLower.toString(),lowest.toString()],
    maximumNumeratorEnclosure:[highest.toString(),maxUpper.toString()],
    minimumWitness:lowestAt,maximumWitness:highestAt};
}

function frozenObstruction(A,H,claim) {
  if(!claim) return null;
  const {through,target}=claim;
  if(!Number.isInteger(through)||through<0||through>H||target!==H+1)
    throw new Error("Invalid frozen-prefix obstruction");
  const frozen=new Set(A.filter(x=>x<=through));
  let count=0;
  for(const x of frozen) if(frozen.has(target-x)) count++;
  const t=BigInt(target+1).toString(2).length-1,k=4n*BigInt(t),sf=sqrtFloor(k);
  const upper=t+Number(sf+(sf*sf<k?1n:0n))+4;
  if(count<=upper) throw new Error("Frozen pairs do not exceed the upper bound");
  return {through,target,frozenOrderedPairs:count,upper};
}

function verify(data) {
  const H=data.horizon,A=data.summands;
  if(!Number.isSafeInteger(H)||H<0||H>1000000||
      !A.every((a,i)=>Number.isInteger(a)&&a>=0&&a<=H&&(i===0||a>A[i-1])))
    throw new Error("Invalid finite prefix");
  const count=new Int32Array(H+1),set=new Set(A);
  for(const a of A) for(const b of A) {if(a+b>H) break;count[a+b]++;}
  let massLo=0n,massHi=0n,size=0n,worst=0n,minCount=Infinity;
  const scaledError=[],widths=[];
  let lowerTight=0,upperTight=0;
  for(let n=0;n<=H;n++){
    const m=BigInt(n+1),t=m.toString(2).length-1;
    const sf=sqrtFloor(4n*BigInt(t));
    const width=Number(sf+(sf*sf<4n*BigInt(t)?1n:0n))+4;
    const lower=t-width,upper=t+width;
    if(count[n]<lower||count[n]>upper) throw new Error("Count bound at "+n);
    if(count[n]===lower) lowerTight++;
    if(count[n]===upper) upperTight++;
    if(lower>0) minCount=Math.min(minCount,count[n]);
    const [ll,lh]=logInteger(m);
    // p^2=(1+log(m))/(m*pi*log(2)). Outward integer square roots enclose scale*p.
    const low=sqrtFloor(scale*scale*(scale+ll)/(m*denominator[1]));
    const high=1n+sqrtFloor(scale*scale*(scale+lh)/(m*denominator[0]));
    if(low<0n||high>scale) throw new Error("Invalid probability enclosure");
    massLo+=low; massHi+=high;
    scaledError.push((set.has(n)?scale:0n)-low);
    widths.push(high-low);
    if(set.has(n)) size++;
    const upperPositive=size*scale-massLo,upperNegative=massHi-size*scale;
    if(upperPositive>worst) worst=upperPositive;
    if(upperNegative>worst) worst=upperNegative;
  }
  if(worst>2n*scale) throw new Error("Prefix discrepancy exceeds two");
  return {horizon:H,summands:A.length,checkedTargets:H+1,lowerTight,upperTight,
    frozenObstruction:frozenObstruction(A,H,data.frozenObstruction),
    pointwiseQuadratic:quadraticCertificate(scaledError,widths),
    minCountWhereLowerPositive:minCount,maxAbsPrefixDiscrepancyAtMost:
      (Number(ceilDiv(1000000n*worst,scale))/1000000).toFixed(6),
    exactScaledBound:worst.toString()+"/"+scale.toString()};
}
const fs=require("node:fs");
const path=require("node:path");
const file=process.argv[2]||path.join(__dirname,"balanced-prefix.json");
console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(file,"utf8")))));
