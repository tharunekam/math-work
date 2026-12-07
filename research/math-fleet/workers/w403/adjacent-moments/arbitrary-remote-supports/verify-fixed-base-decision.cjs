'use strict';

function valuation(n) {
  let s=0;
  while(n%2===0){ n/=2; s++; }
  return s;
}
function positions(word){
  const digits=word.toString(2), es=[];
  for(let j=0;j<digits.length;j++) if(digits[digits.length-1-j]==='1') es.push(j);
  return es;
}
function powerSumMoments(word, orders, precision){
  const mod=(1n<<BigInt(precision))-1n, es=positions(word);
  let degree=0,sum=0;
  while(degree<es.length && sum+es[degree]<precision) sum+=es[degree++];
  const powers=[0n], coeff=[1n], scalars=orders.map(()=>1n), results=orders.map(()=>1n);
  for(let j=1;j<=degree;j++){
    let s=0n;
    for(const e of es){if(e*j>=precision)break; s|=1n<<BigInt(e*j);}
    powers.push(s);
    let v=0n, falling=1n;
    for(let h=1;h<=j;h++){
      v+=falling*((coeff[j-h]*powers[h])&mod);
      falling=-falling*BigInt(j-h);
    }
    coeff.push(v&mod);
    for(let i=0;i<orders.length;i++){
      scalars[i]=scalars[i]*BigInt(orders[i]+j-1)/BigInt(j);
      results[i]=(results[i]+scalars[i]*coeff[j])&mod;
    }
  }
  return results;
}
function directMoments(word, orders, precision){
  const mask=(1n<<BigInt(precision))-1n, es=positions(word);
  function product(lo,hi){
    if(hi===lo)return [1n];
    if(hi===lo+1)return [1n,1n<<BigInt(es[lo])];
    const mid=Math.floor((lo+hi)/2),left=product(lo,mid),right=product(mid,hi);
    let degree=0,weight=0;
    while(lo+degree<hi && weight+es[lo+degree]<precision)weight+=es[lo+degree++];
    const out=Array(degree+1).fill(0n);
    for(let i=0;i<left.length&&i<=degree;i++)for(let j=0;j<right.length&&i+j<=degree;j++)
      out[i+j]+=!i?right[j]:!j?left[i]:left[i]*right[j];
    return out.map(v=>v&mask);
  }
  const e=product(0,es.length);
  return orders.map(d=>{
    let value=0n,factor=1n;
    for(let j=0;j<e.length;j++){value=(value+factor*e[j])&mask;factor=factor*BigInt(d+j)&mask;}
    return value;
  });
}
function fixedCap(K,g,smallOrd){
  const k=smallOrd?K-1:K+g-1,j=smallOrd?K+g-3:K-3,p=Math.max(k,j),q=Math.min(k,j),d=p-q;
  if(!d)throw Error('equal moving counts need the separate effective bound');
  const vf=n=>{let s=0;for(let t=Math.floor(n/2);t;t=Math.floor(t/2))s+=t;return s;};
  const upper=1n<<BigInt(q+(smallOrd?vf(j+2)-vf(k):2+vf(k)-vf(j+2)));
  function fits(z){let v=1n;const x=p+z+(smallOrd?2:0);for(let i=0;i<d;i++)v*=BigInt(x-i);return v<upper;}
  if(!fits(0))return -1;
  let hi=1;
  while(fits(hi)){hi*=2;if(!Number.isSafeInteger(hi))throw Error('cap too large for this replay');}
  let lo=0;while(lo+1<hi){const mid=Math.floor((lo+hi)/2);if(fits(mid))lo=mid;else hi=mid;}
  return lo;
}
function ratio(K,g){let f=1n;for(let i=K;i<K+g;i++)f*=BigInt(i/2**valuation(i));return f;}
function inverseOdd(n,bits){
  let y=1n;
  for(let t=1;t<bits;t*=2)y=y*(2n-n*y)&((1n<<BigInt(Math.min(2*t,bits)))-1n);
  return y;
}
function derive(K,g,smallOrd,upper,moments=powerSumMoments){
  const Q=K+g,s=valuation(Q),f=ratio(K,g),cap=fixedCap(K,g,smallOrd),side=smallOrd?1:0;
  const words=[0n,0n];let H=1;
  while(H<upper){
    const T=Math.min(upper,2*H),bits=T-H,mask=(1n<<BigInt(bits))-1n;
    const d0=smallOrd?K:Q,d1=smallOrd?Q:K;
    const [m0,a,w0,u0]=moments(words[0],[1,2,d0,d0+1],T+s);
    const [m1,s1,w1,u1]=moments(words[1],[3,4,d1,d1+1],T+s);
    const b=-3n*s1,c=smallOrd?BigInt(K/2**s)*u0:-f*BigInt(Q/2**s)*u0;
    const d=smallOrd?-f*BigInt(Q/2**s)*u1:BigInt(K/2**s)*u1;
    const U=m1-m0,V=smallOrd?f*w1-w0:f*w0-w1;
    if(U%(1n<<BigInt(H))||V%(1n<<BigInt(H+s)))throw Error('prefix inconsistency');
    const x=U>>BigInt(H),y=V>>BigInt(H+s),z=inverseOdd(a*d-b*c,bits);
    words[0]|=(((d*x-b*y)*z)&mask)<<BigInt(H);
    words[1]|=(((a*y-c*x)*z)&mask)<<BigInt(H);
    const chosen=positions(words[side]);
    if(chosen.length>cap){
      const e=chosen[cap],low=(1n<<BigInt(e+1))-1n,final=words.map(w=>w&low);
      return {K,g,smallerOrdinary:smallOrd,cap,through:e,counts:final.map(w=>positions(w).length),prefixHex:final.map(w=>'0x'+w.toString(16))};
    }
    H=T;
  }
  throw Error('no exclusion at this precision');
}
function verify(r){
  const {K,g,smallerOrdinary:o,through:e,cap,prefixHex}=r,Q=K+g,s=valuation(Q);
  const words=prefixHex.map(BigInt),es=words.map(positions),side=o?1:0;
  if(fixedCap(K,g,o)!==cap||es[side].length!==cap+1||es[side].at(-1)!==e||es.some((l,i)=>l[0]<1||l.at(-1)>e||l.length!==r.counts[i]))throw Error('wrong first excess');
  const [m0,t0]=directMoments(words[0],[1,o?K:Q],e+s+1),[m1,t1]=directMoments(words[1],[3,o?Q:K],e+s+1);
  const f=ratio(K,g);
  if((m0-m1)%(1n<<BigInt(e+1))||(o?t0-f*t1:t1-f*t0)%(1n<<BigInt(e+s+1)))throw Error('certificate equations failed');
  return {K,g,smallerOrdinary:o,cap,through:e,counts:r.counts};
}
module.exports={derive,verify,directMoments,powerSumMoments};
if(require.main===module){
 const data=require('./fixed-base-inverse-check.json');
 for(const r of data.records)console.log(JSON.stringify(verify(r)));
}
