"use strict";
// The same proposals as natural-profile/natural-finite-scales.js; its exact scale enclosure is used below.
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}


const S=1000000000n,T=100000000000000n;
function ceil(x,y){return -floor(-x,y);}
function floor(x,y){return x>=0n?x/y:-((-x+y-1n)/y);}
function min(x,y){return x<y?x:y;}
function max(x,y){return x>y?x:y;}
function quadrant(n,k){
  // Machin bounds established by verifyPi before the sweep.
  const a=T*3141592653n*BigInt(k)/(1000000000n*2n*BigInt(n)),b=ceil(T*3141592654n*BigInt(k),1000000000n*2n*BigInt(n));
  const a2=a*a/T,b2=ceil(b*b,T);
  let lo=a,hi=b,left=0n,right=0n;
  for(let j=0;j<13;j++){
    if(j%2===0){left+=lo;right+=hi;}else{left-=hi;right-=lo;}
    const q=T*BigInt((2*j+2)*(2*j+3));
    lo=lo*a2/q;hi=ceil(hi*b2,q);
  }
  left-=hi;
  return [max(0n,floor(left*S,T)),min(S,ceil(right*S,T))];
}
function trigonometric(n){
  const a=Array.from({length:n+1},(_,i)=>quadrant(n,i)),out=[];
  for(let i=0;i<4*n;i++){
    const positive=i<=2*n,t=i%(2*n),w=a[t>n?2*n-t:t];out.push(positive?w:[-w[1],-w[0]]);
  }
  return out;
}
function upperProduct(x,y){
  return max(max(x[0]*y[0],x[0]*y[1]),max(x[1]*y[0],x[1]*y[1]));
}
function energyBound(n,odd=true){
  const a=approximate(n),N=BigInt(n),f=1000001n,g=1000000n,f2=f*f,g2=g*g,f4=f2*f2,g4=g2*g2;
  const c=[],trig=trigonometric(n),fsize=4*n;
  for(let d=0;d<n;d++){
    let l=0n,h=0n,positive=0n,negative=0n;
    for(let i=0;i+d<n;i++){const w=a[i]*a[i+d];l+=w;h+=w*w;const signed=Math.abs(n-1-2*i-d)-d;
       if(signed>=0)positive+=BigInt(signed)*w*w;else negative-=BigInt(signed)*w*w;}
    const d0=N*S,d1=N*N*S**3n;
    const full=[floor(l*g2,d0*f2)-ceil(BigInt(d)*h*f4,d1*g4),ceil(l*f2,d0*g2)-floor(BigInt(d)*h*g4,d1*f4)];
    const subtract=[floor(positive*g4,2n*d1*f4)-ceil(negative*f4,2n*d1*g4),ceil(positive*f4,2n*d1*g4)-floor(negative*g4,2n*d1*f4)];
    c.push(odd?subtract:[full[0]-subtract[1],full[1]-subtract[0]]);
  }
  const power=[];
  for(let h=0;h<=n;h++){
    let v=c[0][1]*S;
    for(let d=1;d<n;d++){const vcos=trig[(n+2*d*h)%fsize];v+=2n*upperProduct(c[d],vcos);}
    power.push(max(0n,ceil(v,S)));
  }
  let best=0n,at=0;
  for(let d=1;d<n;d++){
    let tot=0n;
    for(let h=1;h<=n;h++){
      const sin=trig[((2*d+1)*h)%fsize],ab=max(-sin[0],sin[1]);
      tot+=BigInt(h===n?1:2)*power[h]*trig[h][1]*ab;
    }
    const bound=ceil(tot,N*S*S);if(bound>best){best=bound;at=d;}
  }
  return {n,at,upper:String(best),units:String(S)};
}
function verifyPi(){
  function atanInv(q){
    let lo=0n,hi=0n;const B=10n**18n;
    for(let j=0;j<16;j++){const d=BigInt(2*j+1)*q**BigInt(2*j+1),a=B/d,b=ceil(B,d);
      if(j%2){lo-=b;hi-=a;}else{lo+=a;hi+=b;}
    }hi+=ceil(B,33n*q**33n);return [lo,hi];
  }
  const a=atanInv(5n),b=atanInv(239n);
  if(16n*a[0]-4n*b[1]<3141592653n*1000000000n || 16n*a[1]-4n*b[0]>3141592654n*1000000000n)throw Error("Machin");
}
function verify(first,last,odd=true){verifyPi();const rows=[];for(let n=first;n<=last;n++)rows.push(energyBound(n,odd));return {first,last,worst:rows.reduce((a,b)=>BigInt(a.upper)>=BigInt(b.upper)?a:b),rows};}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));