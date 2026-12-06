"use strict";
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



const U=1000000000n,W=10000n,F=1000001n,G=1000000n;
function abs(x){return x<0n?-x:x;} function floor(x,y){return x>=0n?x/y:-((-x+y-1n)/y);}
function verify(lo,hi){
 let worstSpecial=0,worstOff=0,site=null;const wf=Number(W*W);
 for(let n=lo;n<=hi;n++){
  const a=approximate(n),mx=a.reduce((x,y)=>x>y?x:y);
  if(4n*(F*F-G*G)*mx*mx*W >=G*G*U*U)throw Error("trial product rounding");
  const vals=[],mass=[],diag=[],mirror=[];
  function band(i,d){return a[i]*((i>=d?a[i-d]:0n)+(i+d<n?a[i+d]:0n));}
  for(let d=1;d<n-1;d++){const row=new Float64Array(n);let b=0;
   for(let i=0;i<n;i++){row[i]=Number(floor(W*(band(i,d)-band(i,d+1)),U*U));b+=Math.abs(row[i]);}vals[d]=row;mass[d]=b;}
  for(let d=1;d<n-1;d++)for(let e=1;e<=d;e++){
   let h=2*(mass[d]+mass[e])+4*n;for(let i=0;i<n;i++)h+=vals[d][i]*vals[e][i];if(!Number.isSafeInteger(h))throw Error("integer Gram sum");
   if(d===e)diag[d]=h;else if(d+e===n-1)mirror[d]=mirror[e]=h;else if(n*h>worstOff){worstOff=n*h;site=[n,d,e];}
  }
  for(let d=1;d<n-1;d++){const z=diag[d]+Math.max(0,mirror[d]||0);if(z>worstSpecial)worstSpecial=z;}
 }
 if(worstSpecial>34*wf||worstOff>200*wf)throw Error('prefix Gram bounds');
 return {orders:[lo,hi],specialUpper:34,offDiagonalTimesNUpper:200,rawSpecialUnits:worstSpecial,rawOffTimesNUnits:worstOff,worstOffSite:site,unit:wf};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));