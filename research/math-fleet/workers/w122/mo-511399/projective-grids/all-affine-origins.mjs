import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {R,div,sub,root} from './two-marked-family.mjs';
import {buildRationalPointPool} from './rational-origin-search.mjs';

function gcd(a,b) {
  while(b) [a,b]=[b,a%b];
  return a;
}

function fac(input) {
  let remaining=input;
  const factors=[];
  for(let prime=2n;prime*prime<=remaining;prime+=prime===2n?1n:2n){
    while(remaining%prime===0n){
      factors.push(prime);
      remaining/=prime;
    }
  }
  if(remaining>1n)factors.push(remaining);
  return factors;
}
function* anchorQuotients(N,D,p,upper,threshold,proofs) {
  if(upper<=threshold){
    for(let k=2n;k<=upper;k++)yield k;
    return;
  }
  const factors=[fac(N),fac(N-p*D)];
  const values=[N,N-p*D];
  for(let i=0;i<2;i++) {
    if(factors[i].reduce((v,x)=>v*x,1n)!==values[i])throw Error('Exact divisor factorization');
  }
  const counts=new Map();
  for(const prime of factors.flat())counts.set(prime,(counts.get(prime)||0)+1);
  let divisors=[1n];
  const least=N-p*D*upper,greatest=N-2n*p*D;
  for(const [prime,exponent] of counts) {
    const previous=divisors;divisors=[];
    for(let power=1n,i=0;i<=exponent;i++,power*=prime) {
      for(const divisor of previous)if(divisor*power<=greatest)divisors.push(divisor*power);
    }
  }
  const eligible=[];
  for(const divisor of divisors) {
    if(divisor<least || (N-divisor)%(p*D))continue;
    const k=(N-divisor)/(p*D);
    if(k<2n||k>upper)throw Error('Divisor quotient interval');
    eligible.push(k);
  }
  eligible.sort((a,b)=>a<b?-1:1);
  proofs.push({N:String(N),D:String(D),p:String(p),upper:String(upper),factorizations:factors.map(row=>row.map(String)),quotients:eligible.length});
  yield* eligible;
}

export function allAffineOrigins(rootValues,coordinateValues,threshold=2000000n) {
  const roots=rootValues.map(BigInt).sort((a,b)=>a<b?-1:1);
  const values=coordinateValues.map(point=>point.map(BigInt));
  const [r,s,t]=roots;
  const rootScale=gcd(s-r,t-r),p=(s-r)/rootScale,q=(t-r)/rootScale;
  const charts=new Map(),divisorProofs=[];
  let eligibleAnchors=0,quotientTrials=0,integralTriples=0,squareTriples=0;
  for (const point of values) {
    const [N,D]=div(sub(point,R(r)),R(rootScale));
    if (N<=q*D) continue;
    const upper=(N-1n)/(D*q);
    if (upper<2n || q*(q-p)*D*D>=p*N) continue;
    eligibleAnchors++;
    for (const k of anchorQuotients(N,D,p,upper,threshold,divisorProofs)) {
      quotientTrials++;
      const middleNumerator=k*(N-p*D),middleDenominator=N-p*D*k;
      if (middleNumerator%middleDenominator) continue;
      const j=middleNumerator/middleDenominator;
      const lastNumerator=k*(N-q*D),lastDenominator=N-q*D*k;
      if (lastNumerator%lastDenominator) continue;
      const ell=lastNumerator/lastDenominator;
      integralTriples++;
      const square=k*j*ell;
      if (root(square)**2n!==square) continue;
      squareTriples++;
      const scale=gcd(k-1n,gcd(j-1n,ell-1n));
      const abc=[k-1n,j-1n,ell-1n].map(x=>x/scale);
      if (!(0n<abc[0] && abc[0]<abc[1] && abc[1]<abc[2])) throw Error('Positive distinct coefficient order');
      const origin=R(r*D*k+rootScale*N,D*k);
      const step=R(rootScale*N*(k-1n),D*k*scale);
      const key=abc.join(',');
      if (charts.has(key)) {
        const previous=charts.get(key);
        if (String(previous.origin)!==String(origin)||String(previous.step)!==String(step)) {
          throw Error('A primitive model has inconsistent source coordinates');
        }
        continue;
      }
      const marks=[];
      for (const [numerator,denominator] of values) {
        const top=(numerator*origin[1]-origin[0]*denominator)*step[1];
        const bottom=denominator*origin[1]*step[0];
        if (top<=0n || top%bottom) continue;
        const x=top/bottom;
        const value=abc.reduce((product,a)=>product*(1n+a*x),1n),y=root(value);
        if (y*y!==value) throw Error('Transformed input square identity');
        marks.push([String(x),String(y)]);
      }
      marks.sort((left,right)=>BigInt(left[0])<BigInt(right[0])?-1:1);
      if(!marks.some(([x])=>BigInt(x)===scale))throw Error('Retained anchor missing');
      charts.set(key,{abc:abc.map(String),origin:origin.map(String),step:step.map(String),marks});
    }
  }
  const result=[...charts.values()].sort((left,right)=>{
    for(let i=0;i<3;i++) {
      const a=BigInt(left.abc[i]),b=BigInt(right.abc[i]);
      if(a!==b)return a<b?-1:1;
    }
    return 0;
  });
  return {coordinateCount:values.length,eligibleAnchors,quotientTrials,integralTriples,squareTriples,divisorProofs,
    charts:result.length,maximumInputs:Math.max(0,...result.map(chart=>chart.marks.length)),models:result};
}

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const models=JSON.parse(readFileSync(new URL('./models.json',import.meta.url),'utf8'));
  const results=[];
  for(const model of models){
    const [a,b,c]=model.abc.map(BigInt),product=a*b*c;
    const points=[0,...model.marks].map(mark=>{
      const x=BigInt(mark),square=(1n+a*x)*(1n+b*x)*(1n+c*x),y=root(square);
      if(y*y!==square)throw Error('Source input identity');
      return [product*x,product*y];
    });
    const pool=buildRationalPointPool([-a*b,-a*c,-b*c],points,6);
    const result=allAffineOrigins(pool.roots,pool.values);
    results.push({source:model.abc.join('_'),abc:model.abc,knownMarks:model.marks,radius:6,...result});
  }
  console.log(JSON.stringify({results}));
}
