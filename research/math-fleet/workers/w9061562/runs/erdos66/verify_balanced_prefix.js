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

function verify(data) {
  const H=data.horizon,A=data.summands;
  if(!Number.isSafeInteger(H)||H<0||H>1000000||
      !A.every((a,i)=>Number.isInteger(a)&&a>=0&&a<=H&&(i===0||a>A[i-1])))
    throw new Error("Invalid finite prefix");
  const count=new Int32Array(H+1),set=new Set(A);
  for(const a of A) for(const b of A) {if(a+b>H) break;count[a+b]++;}
  let massLo=0n,massHi=0n,size=0n,worst=0n,minCount=Infinity;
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
    massLo+=sqrtFloor(scale*scale*(scale+ll)/(m*denominator[1]));
    massHi+=1n+sqrtFloor(scale*scale*(scale+lh)/(m*denominator[0]));
    if(set.has(n)) size++;
    const upperPositive=size*scale-massLo,upperNegative=massHi-size*scale;
    if(upperPositive>worst) worst=upperPositive;
    if(upperNegative>worst) worst=upperNegative;
  }
  if(worst>2n*scale) throw new Error("Prefix discrepancy exceeds two");
  return {horizon:H,summands:A.length,checkedTargets:H+1,lowerTight,upperTight,
    minCountWhereLowerPositive:minCount,maxAbsPrefixDiscrepancyAtMost:
      (Number(ceilDiv(1000000n*worst,scale))/1000000).toFixed(6),
    exactScaledBound:worst.toString()+"/"+scale.toString()};
}
const fs=require("node:fs");
const path=require("node:path");
const file=process.argv[2]||path.join(__dirname,"balanced-prefix.json");
console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(file,"utf8")))));
