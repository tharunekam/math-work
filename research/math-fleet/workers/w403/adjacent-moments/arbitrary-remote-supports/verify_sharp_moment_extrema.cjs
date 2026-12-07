
"use strict";
function elementary(es){
 const out=[1n];
 for(const e of es){const w=1n<<BigInt(e);out.push(0n);for(let j=out.length-1;j;j--)out[j]+=out[j-1]*w;}
 return out;
}
function extremes(a,e,S){
 const D=S-a*e-a*(a-1)/2;if(a<1||D<0||!Number.isSafeInteger(D))throw Error("infeasible");
 const t=Math.floor(D/a),r=D%a;
 return{
  compressed:Array.from({length:a},(_,i)=>e+i+(i===a-1?D:0)),
  balanced:Array.from({length:a},(_,i)=>e+i+t+Number(i>=a-r))
 };
}
function normalized(es,q){
 const n=es.length;if(q<n||q<0)throw Error("order");
 const el=elementary(es),f=[1n];for(let j=1;j<=n;j++)f.push(f[j-1]*BigInt(q-j+1));
 let num=0n;for(let j=0;j<=n;j++)num+=el[n-j]*(f[n]/f[j]);
 return{num,den:(1n<<BigInt(es.reduce((a,b)=>a+b,0)))*f[n]};
}
function verifyMomentExtrema(){
 let supports=0,coefficientComparisons=0,strictMax=0,strictMin=0;
 let checksum=1469598103934665603n;const mod=(1n<<64n)-1n;
 for(let mask=1;mask<65536;mask++){
  const es=[];for(let e=1;e<=16;e++)if(mask&(1<<(e-1)))es.push(e);
  const a=es.length,S=es.reduce((x,y)=>x+y,0),mid=elementary(es);
  for(const e of [...new Set([1,es[0]])]){
   const ex=extremes(a,e,S),hi=elementary(ex.compressed),lo=elementary(ex.balanced);
   for(let j=0;j<=a;j++){
    if(lo[j]>mid[j]||mid[j]>hi[j])throw Error("coefficient extremum");
    coefficientComparisons++;
   }
   const unequalMax=es.join(",")!==ex.compressed.join(","),unequalMin=es.join(",")!==ex.balanced.join(",");
   if(a>1&&((mid[a-1]<hi[a-1])!==unequalMax||(lo[a-1]<mid[a-1])!==unequalMin))throw Error("strict reciprocal extremum");
   strictMax+=Number(unequalMax);strictMin+=Number(unequalMin);supports++;
   checksum=((checksum^BigInt(mask+e*65536))*1099511628211n)&mod;
   checksum=((checksum^(hi[Math.min(2,a)]-lo[Math.min(2,a)]))*1099511628211n)&mod;
  }
 }
 let gaussian=0;
 for(let m=0;m<=64;m++)for(let e=1;e<=4;e++){
  const xs=Array.from({length:m},(_,i)=>e+i),el=elementary(xs);let gb=1n;
  for(let j=0;j<=m;j++){
   if(j){const num=gb*((1n<<BigInt(m-j+1))-1n),den=(1n<<BigInt(j))-1n;if(num%den)throw Error('Gaussian integrality');gb=num/den;}
   const actual=el[j],expected=gb<<BigInt(j*e+j*(j-1)/2);
   if(actual!==expected)throw Error("Gaussian coefficient");
   gaussian++;
  }
 }
 let insertion=0,prefixBounds=0,monotoneBalanced=0;
 for(let a=1;a<=40;a++){
  let prev=extremes(a,1,a*(a+1)/2).balanced;
  for(let D=1;D<=1000;D++){
   const next=extremes(a,1,a*(a+1)/2+D).balanced;
   if(next.some((x,i)=>x<prev[i])||next.reduce((x,y)=>x+y,0)!==prev.reduce((x,y)=>x+y,0)+1)throw Error("balanced monotonicity");
   monotoneBalanced++;prev=next;
  }
 }
 for(let mask=1;mask<256;mask++)for(let e=1;e<=8;e++){
  const P=[],F=[];for(let x=1;x<=8;x++)if(mask&(1<<(x-1)))(x<e?P:F).push(x);
  if(!F.length)continue;
  const a=F.length,S=F.reduce((x,y)=>x+y,0),ex=extremes(a,e,S),G=ex.compressed.slice(0,-1),L=ex.compressed[a-1],n=P.length+a;
  for(const q of[n,n+2]){
   const value=normalized(P.concat(F),q),lo=normalized(P.concat(ex.balanced),q),hi=normalized(P.concat(ex.compressed),q);
   if(lo.num*value.den>value.num*lo.den||value.num*hi.den>hi.num*value.den)throw Error("prefix bound");
   const base=normalized(P.concat(G),q),slope=normalized(P.concat(G),q-1),scale=BigInt(q)<<BigInt(L);
   const rightNum=base.num*slope.den*scale+slope.num*base.den,rightDen=base.den*slope.den*scale;
   if(hi.num*rightDen!==rightNum*hi.den)throw Error("exact insertion");
   insertion++;prefixBounds++;
  }
 }
 return{tailSupportsWithLowerBounds:supports,coefficientComparisons,strictMax,strictMin,
 gaussianCoefficients:gaussian,balancedMonotonicitySteps:monotoneBalanced,
 exactInsertionIdentities:insertion,prefixMomentIntervals:prefixBounds,checksum:checksum.toString(),failures:0};
}
if(typeof module!=="undefined"){
 module.exports={extremes,verifyMomentExtrema};
 if(require.main===module)console.log(JSON.stringify(verifyMomentExtrema(),null,2));
}
