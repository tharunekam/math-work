'use strict';
// Run with Node >= 18. All host, phase, rational and mask arithmetic is exact
// BigInt; displayed trigonometric evaluations alone use Float64.
function powmod(a, n, m) {
  let t = 1n;
  for (; n > 0n; n >>= 1n, a = a*a%m) if (n&1n) t = t*a%m;
  return t;
}
function primeAbove(lower) {
  let f = 2n;
  while (f*f <= 2n*lower) f *= 2n;
  let t = (lower + f - 1n)/f;
  if (t%2n === 0n) t++;
  for (; t*f+1n < 2n*lower; t+=2n) {
    const p = t*f+1n;
    for (let a = 2n; a <= 24n; a++) {
      if (powmod(a,(p-1n)/2n,p) === p-1n) {
        // For every prime divisor ell of p the order of a mod ell
        // contains the full 2-part f of p-1, so ell>=f+1>sqrt(p).
        return {p, f, t, a};
      }
    }
  }
  throw Error('no explicit prime certificate');
}
function centered(x,p) {
  let z = (x%p+p)%p;
  return z>p/2n ? z-p : z;
}
function dL(L,x,p) {
  let t=Number(centered(x,p))/Number(p);
  if (!t) return 1;
  return Math.abs(Math.sin(Math.PI*Number(L)*t)/(Number(L)*Math.sin(Math.PI*t)));
}
function momentData() {
  let data=[];
  for(let m=0;m<256;m++) {
    let s=Array.from({length:8},(_,j)=>2*(m>>j&1)-1);
    let found;
    for(let j=0;j<=3 && found===undefined;j++) for(let a=0;a<8;a++) {
      if(a.toString(2).replaceAll('0','').length!==j) continue;
      if(s.reduce((sum,z,i)=>sum+((i&a)===a?z:0),0)) {found=j;break;}
    }
    data.push({s, j:found});
  }
  return data;
}
const masks=momentData();
function checkHost(B) {
  const M=2048n*B*B, C=98304n;
  const {p,f,t,a}=primeAbove(C*M*B);
  const b1=B+B/7n, b3=B+B/3n, A=b1*b3;
  let eligible=0, nongeneric=0, sample=[], minGap=Infinity;
  for(let b2=B;b2<2n*B;b2++) {
    const T=A*b2, K=T/M, r=T%M;
    if(K===0n || K%4n || 64n*r>=M) continue;
    eligible++;
    const off=Array.from({length:8},(_,j)=>((j&1)?b1:0n)+((j&2)?b2:0n)+((j&4)?b3:0n));
    if(masks.some(({s,j})=>j<3 && s.reduce((z,si,i)=>z+BigInt(si)*off[i]**BigInt(j),0n)===0n)) {nongeneric++;continue;}
    const U=M/192n, La=M/4n-3n*U, Lv=12n*B-b1-b2-b3;
    function envelope(k) {return dL(La,k,p)*Math.max(dL(Lv,T-M*k,p),dL(Lv,-T-M*k,p));}
    const near=[0n,K-1n,K+1n,-K-1n,-K+1n,p/M+K,p/M-K,2n*(p/M)+K,p/2n];
    const value=envelope(K), greatest=Math.max(...near.map(envelope));
    if(value<=greatest) throw Error('physical envelope failed');
    minGap=Math.min(minGap,value-greatest);
    // Mixed finite difference, including its intercept, checked at 3 anchors.
    for(const v of [0n,7n,3n*B]) {
      const symbolic=off.reduce((z,x,i)=>z+BigInt((i.toString(2).replaceAll('0','').length%2)?1:-1)*(v+x)**4n,0n);
      if(symbolic!==24n*T*v+12n*T*(b1+b2+b3)) throw Error('quartic mixed difference');
    }
    if(sample.length<3) sample.push({b2,K,r,value,greatest});
  }
  if(!eligible || !sample.length) throw Error('no genuine high-digit examples');
  return {B,M,p,pCertificate:{twoPower:f,oddCofactor:t,witness:a},b1,b3,eligible,nongeneric,minSampledEnvelopeGap:minGap,sample};
}
function report() {
  const histogram=[0,0,0,0];
  for(const m of masks) histogram[m.j]++;
  if(histogram.join()!=='186,62,6,2') throw Error('wrong sign-mask classification');
  return {n:3,momentOrderHistogram:histogram,hosts:[6144n,12288n,24576n,49152n,98304n].map(checkHost),
    scope:'All 256 masks and all eligible b2 in each displayed fixed b1,b3 fiber; exact quartic slope and sampled principal envelopes. Nonalternating Fourier cancellation and global maximality for sufficiently large hosts use the uniform Weyl and alias arguments of the accompanying proof.'};
}
const data=report();
if(typeof module!=='undefined' && require.main===module) process.stdout.write(JSON.stringify(data,(_,v)=>typeof v==='bigint'?String(v):v,2)+'\n');
