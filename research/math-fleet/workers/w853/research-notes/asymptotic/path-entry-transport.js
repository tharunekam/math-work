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


const scale=100000n, tableUnit=100000n, curvatureUnit=100n, bins=64n, trueFactor=1000001n, trueDen=1000000n;
const trialUnit=1000000000n;
const degree=24, vmin=93n, vmax=105n, vden=100n;
const radius=40000n; // sqrt(.16) in units of scale.
function floor(x,y){return x>=0n?x/y:-((-x+y-1n)/y);}
function ceil(x,y){return -floor(-x,y);}
function magnitude(x){return x<0n?-x:x;}
function safe(v){if(v<0n||v>4000000000000000n)throw Error("unsafe integer");return Number(v);}
function table(band,pair){
 const denom=bins*vden**2n,lb=floor(BigInt(pair)*scale*vmin**2n*trueDen**2n,denom*trueFactor**2n);
 const ub=ceil(BigInt(pair+1)*scale*vmax**2n*trueFactor**2n,denom*trueDen**2n);
 const d0=floor(BigInt(band)*scale,bins),d1=ceil(BigInt(band+1)*scale,bins);
 const k0=d0>radius?d0-radius:0n,k1=d1+radius<scale?d1+radius:scale;
 const reg=Array(degree+1).fill(0),cur=Array(degree+1).fill(0),arrays=[];
 // For fixed u, the baseline and endpoint are separately affine in d and k.
 // The four (d,k) endpoint combinations give a valid rectangle.
 // For fixed (d,k) both are affine in u. Rounding x,z outwards preserves convexity.
 for(const u of [lb,ub])for(const d of [d0,d1])for(const k of [k0,k1]){
   const xs=[floor(scale*scale-u*d,scale),ceil(scale*scale-u*d,scale)],zs=[floor(scale*scale-u*k,scale),ceil(scale*scale-u*k,scale)];
   for(const x of xs)for(const z of zs)arrays.push([x,z]);
 }
 const expr=new Set();for(const [x,z] of arrays){const key=x+","+z;if(expr.has(key))continue;expr.add(key);
   const ax=magnitude(x),az=magnitude(z),t=z-x;
   for(let j=3;j<=degree;j++){
     const J=BigInt(j),pn=ax**J,qq=az**J;
     const re=ceil(pn*tableUnit,scale**J);if(re>BigInt(reg[j]))reg[j]=safe(re);
     let val;if(t===0n)val=ceil(J*(J-1n)*ax**(J-2n)*ub*ub*curvatureUnit,2n*scale**J);
     else val=ceil((qq-pn-J*x*ax**(J-2n)*t)*ub*ub*curvatureUnit,scale**J*t*t);
     if(val>BigInt(cur[j]))cur[j]=safe(val);
   }
 }
 return {reg,cur};
}
function verify(first,last){
 const cache=new Map(),mx=Array(degree+1).fill(0),mc=Array(degree+1).fill(0);
 for(let n=first;n<=last;n++){
   const a=approximate(n),N=BigInt(n),pairs=a.map((x,i)=>a.map((y,j)=>Number(x*y*bins/(trialUnit*trialUnit))));
   const band=Array.from({length:n},(_,d)=>Math.floor(d*Number(bins)/n));
   function get(i,j){const b=band[Math.abs(i-j)],u=pairs[i][j],key=b*1000+u;let v=cache.get(key);if(!v){v=table(b,u);cache.set(key,v);}return v;}
   for(let i=0;i<n;i++){
    const rr=Array(degree+1).fill(Number(tableUnit));
    for(let d=1;i-d>=0||i+d<n;d++){
      const A=i-d>=0?get(i,i-d):null,B=i+d<n?get(i,i+d):null;
      for(let j=3;j<=degree;j++){
       rr[j]+=(A?A.reg[j]:0)+(B?B.reg[j]:0);
       const cv=(A?A.cur[j]:0)+(B?B.cur[j]:0);
       if(!Number.isSafeInteger(cv)||!Number.isSafeInteger(rr[j]))throw Error("unsafe sum");
       if(cv>mc[j])mc[j]=cv;
      }
    }
    for(let j=3;j<=degree;j++){const v=Number(ceil(BigInt(rr[j]),N));if(v>mx[j])mx[j]=v;}
   }
 }
 return {first,last,scaleBounds:[".93","1.05"],displacementUpper:".16",binCount:Number(bins),tableUnit:String(tableUnit),curvatureUnit:String(curvatureUnit),regular:mx,curvature:mc};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));