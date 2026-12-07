"use strict";
const UNIT=10000000;
function anchor52(inputs,runtime,profile,groups,profileScale=1) {
 const src={...inputs.sources},m='const e=column.map((_,j)=>Z-M.reduce',s=src['four-block-certificate.js'];
 if(s.split(m).length!==2)throw Error('quota marginal hook');src['four-block-certificate.js']=s.replace(m,'if(tangent===2)return {Z,b,F};'+m).replace('module.exports={certify,columnWeights,tangent};','module.exports={certify,columnWeights,tangent,blockData};');
 const r=runtime({sources:src,data:{}}),q=r.get('four-block-certificate'),t=r.get('tangent'),w=q.columnWeights(profile.map(x=>x/profileScale)),g=groups.length;
 const {Z,b,F}=q.blockData(profile,w,groups,inputs.natural.naturalPermanent,2),U=BigInt(UNIT),factorial=k=>{let a=1n;for(let i=2;i<=k;i++)a*=BigInt(i);return a;};
 const num=Z*groups.reduce((a,k)=>a*factorial(k),1n),den=BigInt(inputs.natural.naturalPermanent)*w.reduce((a,k)=>a*BigInt(k),1n)*groups.reduce((a,k)=>a*BigInt(k)**BigInt(k),1n);
 const seg=groups.flatMap((v,g)=>Array(v).fill(g)),floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
 const all=b.flatMap((v,i)=>v.map((sum,k)=>{const m=F[i][k]*sum;return [Number(U*m/Z),Number((U*m+Z-1n)/Z),Number(sum)];}));
 const l=t.logBounds(num,den)[0],base=Number(floor(U*l,1n<<70n));
 return {n:profile.length,groups,profile,profileScale,w,seg,all,base};
}
function evaluate52(a,f,L){
 const {n,groups,w,seg,profileScale,all,base}=a,g=groups.length,U=UNIT;
 const colLo=new Float64Array(n),colHi=new Float64Array(n),minima=new Float64Array(g);let bound=base,worst=0;
 const B=new Float64Array(g),mins=new Float64Array(g),M=new Float64Array(n);
 for(let i=0;i<n;i++){
  B.fill(0);mins.fill(Infinity);
  for(let j=0;j<n;j++){const x=w[j]*f[Math.abs(i-j)]*profileScale,k=seg[j];M[j]=x;B[k]+=x;if(x<mins[k])mins[k]=x;}
  for(let k=0;k<g;k++){const [muLo,muHi,b0]=all[g*i+k],b=B[k];if(b<=0||b0<=0)return null;
   const top=U*(b-b0);if(!Number.isSafeInteger(top))throw Error('tilt ratio width');const lo=Math.floor(top/b0),hi=Math.ceil(top/b0);
   const sq=Math.max(Math.abs(lo),Math.abs(hi))**2,small=U+Math.min(0,lo);if(small<=0)return null;if(!Number.isSafeInteger(sq))throw Error('log width');
   const log=lo-Math.ceil(sq/(2*small)),x=log*(log>=0?muLo:muHi);if(!Number.isSafeInteger(x))throw Error('weighted log width');bound+=Math.floor(x/U);
   const p=muLo*mins[k];if(!Number.isSafeInteger(p))throw Error('minimum width');minima[k]+=Math.floor(p/b);
  }
  for(let j=0;j<n;j++){const k=seg[j],[l,h]=all[g*i+k],b=B[k],x=M[j];if(!Number.isSafeInteger(h*x))throw Error('column width');colLo[j]+=Math.floor(l*x/b);colHi[j]+=Math.ceil(h*x/b);}
 }
 let cost=0;
 for(let j=0;j<n;j++){const k=seg[j],lo=U-colHi[j],hi=U-colLo[j],p=Math.max(Math.abs(lo),Math.abs(hi));if(lo < -minima[k]||minima[k]<=0)return null;
  if(!Number.isSafeInteger(p*p))throw Error('defect width');cost+=Math.ceil(p*p/minima[k]);worst=Math.max(worst,p);
 }
 // The anchor used a common scale on its entries. Per-profile multiplication
 // by that same number in B above must be canceled in the coefficient ratio.
 if(profileScale!==1)throw Error('scaled anchor requires explicit log normalization');
 bound-=cost;return {lower:bound,loss:cost,strict:256*n*n*bound>U*L,worst};
}
module.exports={UNIT,anchor52,evaluate52};
