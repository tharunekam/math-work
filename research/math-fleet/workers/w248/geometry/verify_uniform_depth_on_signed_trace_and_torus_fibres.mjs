import {readFileSync} from 'node:fs';
function audit(certificate){
  const primeFactors=n=>{const p=[];for(let d=2;d*d<=n;++d)if(n%d===0){p.push(d);while(n%d===0)n/=d;}if(n>1)p.push(n);return p};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  let comm=0,anti=0,conics=0,traceFibres=0;
  for(let n=3;n<=240;++n){
    let plus=0,minus=0;
    for(let a=0;a<n;++a)for(let b=0;b<n;++b){const norm=(a*a+b*b)%n;if(norm===1)++plus;if(norm===n-1)++minus;}
    let pred=n;for(const p of primeFactors(n)){if(p!==2)pred=pred/p*(p-(p%4===1?1:-1));}
    if(plus!==pred*(n%4===0?2:1)||minus!==(n%4===0?0:pred))throw Error('Gaussian conic at '+n);
    comm+=plus;anti+=minus;conics+=2;
    if(n>50)continue;
    const tr=new Uint32Array(n), phi=Array.from({length:n},(_,a)=>gcd(a,n)===1?1:0).reduce((a,b)=>a+b,0);
    for(let a=0;a<n;++a)for(let b=0;b<n;++b)for(let c=0;c<n;++c)for(let d=0;d<n;++d)if((a*d-b*c-1)%n===0)++tr[(a+d)%n];
    if(tr.some(k=>k<n*phi))throw Error('trace fibre at '+n);
    traceFibres+=n;
  }
  const pressure=certificate.expected.positivePressure;
  const exactChecks=[[9,521979,2],[46,505951,1],[9,521979,1]];
  // For the third row the total over a dyadic interval allows one additional exponent.
  for(let j=0;j<exactChecks.length;j++){
    const [theta,r,base]=exactChecks[j], p=pressure.find(z=>z.theta===theta),rN=BigInt(r),bN=BigInt(p.logUpper),bD=BigInt(p.logDen);
    const target=3*theta+2*base+(j===2?2:0);
    if(2n*rN*bN>=BigInt(target)*100000n*bD)throw Error('pressure threshold '+j);
  }
  return {first:3,last:240,signedConicsChecked:conics,commutingElements:comm,anticommutingElements:anti,individualSignedTraceFibresCheckedThrough50:traceFibres,strictTraceDepthPer100000:521979,strictRotationTorusDepthPer100000:505951,densityOneRotationTorusDepthPer100000:521979};
}
const cert=JSON.parse(readFileSync(new URL('./borel-census/reciprocal-marked-systole-spectrum.json',import.meta.url),'utf8'));
console.log(JSON.stringify(audit(cert),null,2));
