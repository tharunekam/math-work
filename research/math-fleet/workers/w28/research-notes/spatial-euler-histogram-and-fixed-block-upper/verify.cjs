'use strict';
// node verify.cjs. Dyadic spatial sums use exact BigInt probabilities rounded down.
const assert=require('node:assert/strict');
function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a}
function primesThrough(n){const sieve=new Uint8Array(n+1).fill(1);for(let p=2;p*p<=n;p++)if(sieve[p])for(let q=p*p;q<=n;q+=p)sieve[q]=0;return Array.from({length:n-1},(_,i)=>i+2).filter(p=>sieve[p])}
function lowerLogCode(a,b,G){ // floor(G times a rational lower approximation of log(b/a)).
 a=BigInt(a);b=BigInt(b);G=BigInt(G);
 const x=b-a,y=b+a;assert(0n<=x&&3n*x<=y);
 if(!x)return 0;
 const n=(4n*G).toString(2).length;let s=0n,d=1n,u=x,v=y;
 for(let k=0;k<n;k++){
  const q=v*BigInt(2*k+1);s=s*q+2n*u*d;d*=q;const g=gcd(s,d);s/=g;d/=g;
  u*=x*x;v*=y*y;
 }
 return Number(G*s/d);
}
function histogram(j){
 const Y=2**j, G=Y*j, scale=1n<<BigInt(6*j), hex=3*j+1;
 const ps=primesThrough(G+1),deg=[];
 let lost=0n;
 let level=[];
 for(const p of ps){
   const k=lowerLogCode(p-1,p,G);if(!k)continue;
   const a=Array(k+1).fill(0n),d=BigInt(p);
   a[0]=scale*(d-1n)/d;a[k]=scale/d;
   lost+=scale-a[0]-a[k];deg.push(k);level.push(a);
 }
 const pack=a=>BigInt('0x'+a.slice().reverse().map(x=>x.toString(16).padStart(hex,'0')).join(''));
 while(level.length>1){
  const next=[];
  for(let i=0;i<level.length;i+=2){
   const a=level[i],b=level[i+1];if(!b){next.push(a);continue}
   const size=a.length+b.length-1;
   const raw=(pack(a)*pack(b)).toString(16).padStart(size*hex,'0');
   assert.equal(raw.length,size*hex);
   const c=Array(size);
   for(let k=0;k<size;k++){const end=(size-k)*hex;c[k]=BigInt('0x'+raw.slice(end-hex,end))/scale}
   lost+=BigInt(size);next.push(c);
  }
  level=next;
 }
 const h=level[0],sum=h.reduce((a,b)=>a+b,0n);
 assert(sum<=scale&&scale-sum<=lost);
 return {Y,G,scale,h,lost,nontrivialFactors:deg.length};
}
function outcome(j){const {Y,G,h,scale,lost,nontrivialFactors}=histogram(j);
 function strip(a,b){
   const q=lowerLogCode(a,b,G), v=[];
   for(const [l,r] of [[q-j,q],[q,q+j]]){
    const w=h.slice(Math.max(0,l),r).reduce((x,y)=>x+y,0n);
    v.push({lowerNumerator:String(w*BigInt(Y)),denominator:String(scale)});
   }
   return {center:a+'/'+b,logCenterGridCode:q,scaledLogWindowMassLower:v};
 }
 return {Y,gridDenominator:G,nontrivialFactors,degree:h.length-1,roundedTotalLossNumerator:String(scale-h.reduce((a,b)=>a+b,0n)),certifiedNumericalLossUpperNumerator:String(lost),probabilityDenominator:String(scale),tests:[strip(3,4),strip(5,8)]};
}
// Independent direct enumeration for the unrounded coefficient law at Y=4.
const j=2,{G,h,scale}=histogram(j),ps=primesThrough(G+1),D=ps.reduce((v,p)=>v*BigInt(p),1n);
const actual=Array(h.length).fill(0n);
for(let m=0;m<1<<ps.length;m++){
 let w=1n,n=0;for(let i=0;i<ps.length;i++)if((m>>i)&1)n+=lowerLogCode(ps[i]-1,ps[i],G);else w*=BigInt(ps[i]-1);
 actual[n]+=w;
}
assert.equal(actual.reduce((x,y)=>x+y,0n),D);
assert(h.every((x,i)=>x*D<=actual[i]*scale));
console.log(JSON.stringify({method:'fixed-point balanced convolution; lower histogram data, prior path coupling proved in manuscript',smallEnumeratedMasks:1<<ps.length,dyadic:[4,6,8].map(outcome)},null,2));
