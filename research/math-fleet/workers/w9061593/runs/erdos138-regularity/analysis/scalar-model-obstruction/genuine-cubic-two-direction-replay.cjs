'use strict';

function check(x,msg){if(!x)throw Error(msg);}
function mod(x,p){return (x%p+p)%p;}
function modpow(a,d,p){let y=1n;for(;d;d>>=1n,a=a*a%p)if(d&1n)y=y*a%p;return y;}
function isPrime(n){
  for(const d of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){
    if(n%d===0n)return n===d;
  }
  let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++;}
  for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
    if(a%n===0n)continue;
    let z=modpow(a%n,d,n);
    if(z===1n||z===n-1n)continue;
    let ok=false;for(let j=1;j<s;j++){z=z*z%n;if(z===n-1n){ok=true;break;}}
    if(!ok)return false;
  }
  return n>1n;
}
function primeAbove(n){let p=n+1n;while(!isPrime(p))p+=2n;return p;}
function e(r,p){
  const ang=2*Math.PI*Number(mod(r,p))/Number(p);
  return [Math.cos(ang),Math.sin(ang)];
}
function add(a,b){return [a[0]+b[0],a[1]+b[1]];}
function mul(a,b){return [a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];}
function scale(a,x){return [a[0]*x,a[1]*x];}
function abs(a){return Math.hypot(...a);}
function geom(t,l,p){
  t=mod(t,p);if(t*2n>p)t-=p;
  if(t===0n)return [l,0];
  const theta=Math.PI*Number(t)/Number(p),q=Math.sin(l*theta)/Math.sin(theta),phase=(l-1)*theta;
  return [q*Math.cos(phase),q*Math.sin(phase)];
}
function sets(N,p,whole){
  const M=6*N,B=N/16;
  const every=whole?1:Math.max(1,Math.floor(B/31));
  const pairs=[];
  let total=0,smallest=N,rows=0,signs=new Set(),maxFourDifference=0;
  for(let b=B;b<2*B;b+=every){
    let count=0;
    const jmin=Math.floor(b*B/(4*M)),jmax=Math.floor(b*(2*B-1)/(4*M));
    for(let fourj=jmin;fourj<=jmax;fourj++){
      const k=4*fourj;
      const lo=Math.max(B,Math.ceil(M*k/b)),hi=Math.min(2*B-1,Math.ceil((M*k+M/32)/b)-1);
      for(let v=lo;v<=hi;v++){
        if(v===b)continue;
        check((b*v-M*k)>=0 && b*v-M*k<M/32,'remainder');
        count++;total++;
        if(pairs.length<12 && k%4===0 && (pairs.length===0||b>pairs[pairs.length-1][0]+B/24))
          pairs.push([b,v,k]);
      }
    }
    if(count){
      const sb=(p*BigInt(b)+BigInt(M*M)/2n)/BigInt(M*M);
      const u=N/4-1;
      const low=Number(sb)/Number(p)*u;
      const high=Math.abs(Number(sb*BigInt(M*M)-p*BigInt(b))/Number(p*BigInt(M*M)))*(u+M*(2*B-1));
      maxFourDifference=Math.max(maxFourDifference,2*(1/32+2*(low+high)));
    }
    smallest=Math.min(smallest,count);rows++;
  }
  for(const [b,v] of pairs){
    const found=[];
    for(let a=-1;a<=1;a++)for(let c=-1;c<=1;c++)
      for(let d=-1;d<=1;d++)for(let f=-1;f<=1;f++)
        if(a+c+d+f===0 && b*(c+f)+v*(d+f)===0)found.push([a,c,d,f].join(','));
    check(found.length===3,'modulation did not isolate three signs');
    for(const x of found)signs.add(x);
  }
  check(maxFourDifference<1/6,'four-difference cap');
  return {pairs,rows,total,smallest,maxFourDifference,signPatterns:[...signs].sort()};
}
function average(N,p,b,v,k,u1,u2){
  const M=BigInt(6*N),K=BigInt(k),B=BigInt(b),V=BigInt(v);
  const C=modpow(6n,p-2n,p);
  const con=3n*C*B*V*(B+V),la=2*N-u1-u2,lb=2*N-b-v;
  const match=mul(e(con,p),geom(B*V-M*K,lb,p));
  const opposite=mul(e(-con,p),geom(-B*V-M*K,lb,p));
  const constant=geom(-M*K,lb,p);
  const sum=add(scale(constant,1/16),scale(add(match,opposite),1/256));
  const normal=scale(mul(e(-K,p),geom(-K,la,p)),1/Number(p));
  return {magnitude:abs(mul(normal,sum)),matched:abs(mul(normal,scale(match,1/256))),
    nuisanceBound:abs(normal)*(abs(constant)/16+abs(opposite)/256)};
}
function actual(N,p,pairs){
  const M=BigInt(6*N),C=modpow(6n,p-2n,p),xi=17n,eta=123n;
  const values=Array.from({length:2*N},(_,i)=>{const t=BigInt(i);return (1+e(C*t*t*t+xi*t+eta,p)[0])/2;});
  const data=[];
  for(const [b,v,k] of pairs){
    const u1=Math.floor(N/8),u2=Math.floor(N/16),la=2*N-u1-u2,lb=2*N-b-v,K=BigInt(k);
    let z=[0,0];
    for(let j=0;j<lb;j++) z=add(z,scale(e(-M*K*BigInt(j),p),values[j]*values[j+b]*values[j+v]*values[j+b+v]));
    const coeff=scale(mul(e(-K,p),mul(geom(-K,la,p),z)),1/Number(p));
    const r0=p/4n,sign=add([1,0],e(-K*r0,p));
    data.push({b,v,k,magnitude:abs(coeff),signedMagnitude:abs(mul(coeff,sign)),expected:average(N,p,b,v,k,u1,u2)});
  }
  return data;
}
function checkCase(N,full){
  const p=primeAbove(128n*BigInt(N)*BigInt(N)),s=sets(N,p,full);
  check(p<256n*BigInt(N)*BigInt(N),'prime host');
  return {N,p:String(p),allFirstHighDigits:full,baseRowsExamined:s.rows,eligibleHighPairs:s.total,
    minEligiblePerExaminedRow:s.smallest,eligibleRowLowerBound:N/16384,
    measuredFourDifferenceAngleBound:s.maxFourDifference,signPatterns:s.signPatterns,
    explicitModulations:actual(N,p,s.pairs)};
}
const small=[checkCase(8192,true),checkCase(16384,true)];
const largeN=2**23,largeP=primeAbove(128n*BigInt(largeN)**2n),M=6*largeN;
const high=[];
for(let j=1;j<=18;j++){
  const b=Math.floor(largeN*(1/16+j/1024));
  const k=4*Math.ceil((b*(largeN/16))/(4*M));
  const v=Math.ceil(k*M/b);
  check(b!==v && v>=largeN/16 && v<largeN/8 && b*v-M*k<M/32,'large marked pair');
  const r=average(largeN,largeP,b,v,k,largeN/8,largeN/16);
  check(r.matched-r.nuisanceBound>=2**(-17),'uniform cubic average at explicit large host');
  high.push({b,v,k,matchedMinusNuisance:r.matched-r.nuisanceBound,averagedMagnitude:r.magnitude});
}
const result={small,large:{N:largeN,p:String(largeP),directionSamples:high,provenThreshold:2**(-17)}};
if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(result,null,2));
