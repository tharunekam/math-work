"use strict";
const {latticeCdf,logBounds,ceilDiv,SCALE,LOG_SCALE}=require("./three-quarter-lattice-cdf");
const SURVIVAL=1n<<40n,UNIT=1n<<38n;
function tailMeanUnits(Q){
  const bound=128*Q,bad=new Uint8Array(bound+1),q=BigInt(Q);
  let upper=ceilDiv(UNIT*q,BigInt(bound));
  for(let p=2;p<=bound;p++)if(!bad[p]){
    for(let j=p*p;j<=bound;j+=p)bad[j]=1;
    if(p>Q){const b=BigInt(p);upper+=ceilDiv(UNIT*q,b*(b-1n));}
  }
  return upper;
}
// e^(-x) <= 1/(1+x+...+x^40/40!). Fixed-point downward operations bound the denominator below.
function expNegativeUpper(x){
  if(x<=0n)return SURVIVAL;
  let term=UNIT,sum=UNIT;
  for(let k=1n;k<=40n;k++){term=term*x/(k*UNIT);sum+=term;}
  return ceilDiv(SURVIVAL*UNIT,sum);
}
function tailProbabilities(mean,steps,subdivisions) {
  const out=[SURVIVAL];
  for(let i=1;i<=steps;i++){
    const tu=UNIT*BigInt(i)/BigInt(subdivisions);
    let best=ceilDiv(SURVIVAL*mean,tu);
    for(let s=1n;s<=5n;s++){
      // e^s <= (2719/1000)^s; both the mgf and its exponential tail are bounded upward.
      const cost=ceilDiv(mean*(2719n**s-1000n**s),1000n**s);
      const prob=expNegativeUpper(s*tu-cost);
      if(prob<best)best=prob;
    }
    out.push(best>out[i-1]?out[i-1]:best);
  }
  return out;
}
function infiniteBins(H,Q,resolution=8192,K=18) {
  if(!Number.isInteger(H)||H<8||H>8192||!Number.isInteger(Q)||Q<H||Q>150000||
     !Number.isInteger(resolution)||resolution<128||resolution>65536||!Number.isInteger(K)||K<2||K>100)throw Error("parameter range");
  const sub=8,steps=10*sub,d=BigInt(H*resolution),B=BigInt(SCALE),unit=2n*LOG_SCALE*BigInt(sub*Q);
  const points=Array.from({length:9},(_,i)=>logBounds(16n*BigInt(H),12n*BigInt(H)+BigInt(i-4)));
  function index(j,step,upper){
    const x=points[j][upper?1:0],shift=BigInt(step);
    // floor of D(log endpoint − step/(sub*Q)) ± K/2, with directed log inputs.
    const t=2n*d*(BigInt(sub*Q)*x-shift*LOG_SCALE)+(upper?1n:-1n)*BigInt(K)*LOG_SCALE*BigInt(sub*Q);
    return t<0n?-1:Number(t/unit);
  }
  const max=index(0,0,true),{upper:df,primeCount,tail}=latticeCdf(Q,d,K,max);
  const read=i=>i<0?0n:BigInt(df[i]);
  const margin=BigInt(primeCount)+2n*tail,mean=tailMeanUnits(Q),survival=tailProbabilities(mean,steps,sub);
  const bins=[];
  for(let j=0;j<8;j++){
    let low=0n,high=0n,lowMass=0n,highMass=0n;
    for(let i=0;i<=steps;i++){
      const lx=i===steps?0n:read(index(j,i+1,false))-read(index(j+1,i,true))-margin;
      const ux=i===steps?B:read(index(j,i,true))-read(index(j+1,i+1,false))+margin;
      const l=lx>0n?lx:0n,u=ux<B?ux:B;
      if(i===0){low=l;high=u;lowMass=l*SURVIVAL;highMass=u*SURVIVAL;}
      else {
        if(l<low){lowMass-=(low-l)*survival[i];low=l;}
        if(u>high){highMass+=(u-high)*survival[i];high=u;}
      }
    }
    bins.push({j:j-4,lower:String(lowMass>0n?lowMass:0n),upper:String(highMass)});
  }
  return {H,Q,resolution,K,latticeCells:max+1,conditionalPrimeCount:primeCount,primeTailMeanUpperNumerator:String(mean),
    primeTailMeanDenominator:String(UNIT),lastSurvivalBound:String(survival[steps]),survivalDenominator:String(SURVIVAL),
    denominator:String(3n*B*SURVIVAL),normalizingSlopeFactor:16*H,bins};
}
module.exports={infiniteBins};
if(require.main===module)console.log(JSON.stringify(infiniteBins(Number(process.argv[2]),Number(process.argv[3]),Number(process.argv[4]||8192),Number(process.argv[5]||18)),null,2));
