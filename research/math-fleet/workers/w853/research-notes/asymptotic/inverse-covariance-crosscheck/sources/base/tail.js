'use strict';
const Q=10n**12n, W=10n**30n;
function ceil(a,b){return (a+b-1n)/b;}
function min(a,b){return a<b?a:b;}
function tail(fixture,upper,angularCaps){
 const n=fixture.f.length,h=fixture.axes.axes.flatMap(ax=>ax.brackets.map(([lo,hi])=>({value:BigInt(Math.max(-lo,hi)),neg:lo<0,even:ax.parity===1})));
 let total=Q+fixture.degrees.reduce((a,x)=>a+BigInt(x.lo),0n);const detail=[];
 for(let k=11;k<=n;k++){const even=!(k&1),positive=even?BigInt(fixture.z.degrees[k][0]):0n;let adverse=null;
  for(let t=8n;t<=128n;t++){const c=Array(k+1).fill(0n);c[0]=W;
   for(const x of h){const marked=even?x.neg:x.even;const a=x.value*(marked?t:8n);for(let i=1;i<=k;i++)c[i]+=ceil(c[i-1]*a,8n*Q);}
   const angle=ceil(c[k]*BigInt(angularCaps[k])*Q,1000000n*W);
   const residual=ceil(8n*(angle-positive>0n?angle-positive:0n),t);
   adverse=adverse===null?residual:min(adverse,residual);
  }
  let signed=positive-adverse;
  if(k<=upper.length){const net=2n*positive-BigInt(upper[k-1]);if(net>signed)signed=net;}
  total+=signed;detail.push([k,signed.toString()]);}
 return {signedLower:total.toString(),detail};}
function capacityRatio(a,b){
 const n=a.f.length,nominal=a.scale.reduce((p,x)=>p*BigInt(x)**2n,1n),den=b.scale.reduce((p,x)=>p*BigInt(x)**2n,1n);
 return Q*nominal*(Q-20n)**BigInt(n)/(den*(Q+20n)**BigInt(n));}
module.exports={tail,capacityRatio};