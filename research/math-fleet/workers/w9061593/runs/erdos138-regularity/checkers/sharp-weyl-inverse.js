"use strict";
const mod=(x,p)=>(x%p+p)%p;
const center=(x,p)=>{const r=mod(x,p);return 2n*r>p?r-p:r;};
const abs=x=>x<0n?-x:x;
function check(x,m){if(!x)throw Error(m);}
let progressions=0,strict=0,displacements=0,largestGain=0;
for(const p of [1000000007n,1000000009n])for(const N of [128,257,513])for(let q=2;q<20;q++){
  for(const offset of [1n,7n,-4n]){
    const numerator=(p+BigInt(q)/2n)/BigInt(q)+offset;
    const eps=BigInt(N)*25n;
    const hits=[];for(let h=1;h<=N;h++)if(abs(center(BigInt(h)*numerator,p))<=eps)hits.push(h);
    if(hits.length<4)continue;
    const t=Math.min(...hits.slice(1).map((h,i)=>h-hits[i]));
    check(t*hits.length<=2*N && 4n*BigInt(N)*eps<p,'close hit or no-wrap');
    const by=Array.from({length:t},()=>[]);
    for(const h of hits)by[h%t].push(h);
    const g=by.reduce((a,b)=>a.length>=b.length?a:b);
    if(g.length<2)continue;
    const k=(g.at(-1)-g[0])/t,delta=abs(center(BigInt(t)*numerator,p));
    check(BigInt(k)*delta===abs(center(BigInt(k*t)*numerator,p)),'far-hit wrap');
    check(BigInt(k)*delta<=2n*eps,'extra denominator gain');
    if(k>1&&delta>0n)strict++;largestGain=Math.max(largestGain,k);progressions++;
  }
}
for(const p of [257,1009])for(const N of [43,77,107]){
  for(const [a,b,c,d] of [[1,2,5,9],[7,0,1,0],[3,4,7,2]]){
    const val=x=>((a*x**3+b*x*x+c*x+d)%p+p)%p;
    const w=Array.from({length:p},(_,j)=>[Math.cos(2*Math.PI*j/p),Math.sin(2*Math.PI*j/p)]);
    let R=0,I=0;for(let x=1;x<=N;x++){R+=w[val(x)][0];I+=w[val(x)][1];}
    let re=N,im=0,large=0;const S2=R*R+I*I;
    for(let h=1;h<N;h++){
      let r=0,i=0;
      for(let x=1;x<=N-h;x++){
        const e=(val(x+h)-val(x)+p)%p;
        const form=(((3*a*h)*x*x+(3*a*h*h+2*b*h)*x+a*h**3+b*h*h+c*h)%p+p)%p;
        check(e===form,'cubic derivative coefficient');
        r+=w[e][0];i+=w[e][1];displacements++;
      }
      re+=2*r;im+=i;
      if(Math.hypot(r,i)>=S2/(8*N))large++;
    }
    check(Math.abs(re-S2)<1e-7,'complete overlap identity');
    if(S2>=4*N)check(4*large*N>=S2-1e-7,'density of useful quadratic derivatives');
  }
}
const receipt={rationalManyHitProgressions:progressions,strictImprovements:strict,
  largestCertifiedImprovementFactor:largestGain,actualCubicDerivativeCoefficients:displacements,
  allChecksPassed:true};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt,null,2));
