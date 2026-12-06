"use strict";

// Every input to the final comparisons is an integer. The angular profile uses monotonic
// enclosures for the cosine and for sqrt((1+x) exp(-x)), with a lower Taylor sum for exp(x).
const UNIT=1000000n, points=384, offsets=192, argGrid=256;
function floor(a,b){return a>=0n?a/b:-((-a+b-1n)/b);}
function ceil(a,b){return -floor(-a,b);}
function sqrtFloor(a,b){let lo=0n,hi=1n;while(hi*hi*b<=a)hi*=2n;while(hi-lo>1n){const x=(lo+hi)/2n;if(x*x*b<=a)lo=x;else hi=x;}return lo;}
function sqrtCeil(a,b){const k=sqrtFloor(a,b);return k*k*b===a?k:k+1n;}
function cosines(){
 const N=BigInt(points),pp=3141592654n,pd=1000000000n*N;
 // Machin's formula and the alternating arctan series certify both endpoints for pi.
 const B=10n**25n;
 function atan(d){let lo=0n,hi=0n;for(let j=0n;j<=24n;j++){const t=(2n*j+1n)*d**(2n*j+1n),a=B/t,b=ceil(B,t);if(j%2n){lo-=b;hi-=a;}else{lo+=a;hi+=b;}}lo-=ceil(B,51n*d**51n);return [lo,hi];}
 const p=atan(5n),q=atan(239n);if((16n*p[0]-4n*q[1])*1000000000n<3141592653n*B||(16n*p[1]-4n*q[0])*1000000000n>pp*B)throw Error("pi interval");
 const out=[];
 for(let k=0;k<=points;k++){
  const x=BigInt(k)*pp,den=pd,scale=10n**21n;
  let a=scale,b=scale,lo=scale,hi=scale;
  for(let j=1;j<=14;j++){const v=BigInt(2*j*(2*j-1))*den*den;a=floor(a*x*x,v);b=ceil(b*x*x,v);if(j%2){lo-=b;hi-=a;}else{lo+=a;hi+=b;}}
  const last=ceil(b*x*x,30n*29n*den*den);
  // Error in the angle is at most 1e-9. The cosine is 1-Lipschitz.
  out[k]=[Number(floor((lo-last)*UNIT,scale))-1,Number(ceil(hi*UNIT,scale))+1];
 }return out;
}
function envelope(last){
 const cs=cosines(),B=Number(UNIT),bins=Math.floor(last)+1;
 const f=[],T=10n**20n,A=BigInt(argGrid),imax=Math.ceil(2*Math.sqrt(2*(last+1))*argGrid)+10;
 for(let j=0;j<=imax;j++){const x=BigInt(j);let z=T,total=T;for(let h=1;h<=32;h++){z=floor(z*x,A*BigInt(h));total+=z;}
  f[j]=Number(sqrtCeil((A+x)*T*UNIT*UNIT,A*total));}
 const av=[];
 for(let l=0;l<=bins*4;l++){
  const R=Number(sqrtFloor(BigInt(l)*UNIT*UNIT,2n));let best=0;
  for(let h=0;h<offsets;h++){
   const left=Math.floor(h*B/offsets),right=Math.ceil((h+1)*B/offsets);let sum=0;
   for(let t=0;t<points;t++){const low=left+cs[t+1][0],high=right+cs[t][1],dist=Math.max(0,low,-high);
    const product=R*dist*argGrid;if(!Number.isSafeInteger(product))throw Error("angle product outside exact range");
    let j=Math.floor(product/(B*B));if(j*B*B>product)j--;if((j+1)*B*B<=product)j++;if(j<0||j>=f.length)throw Error("lookup");
    sum+=f[j];
   }
   if(sum>best)best=sum;
  }
  av[l]=BigInt(best);
 }
 return av;
}
function verify(first,last){
 if(!Number.isInteger(first)||!Number.isInteger(last)||first<1||last>240||last<first)throw Error("order range");
 const a=envelope(Math.ceil(last/4)),den=BigInt(points)*UNIT,rows=[];
 let worst=0n,where;
 for(let n=first;n<=last;n++){
 const N=BigInt(n),nn=N**N;let choose=1n,mx=1000000n,i=0;
 for(let k=1;2*k<=n;k++){
  choose=choose*BigInt(n-k+1)/BigInt(k);
  const K=BigInt(k),U=N-K,bin=Math.floor(4*k*(n-k)/n),divisor=K**K*U**U*choose;
  const z=ceil(UNIT*nn*a[bin]**2n,divisor*den*den);
  if(z>mx){mx=z;i=k;}
 }
 if(mx>worst){worst=mx;where=[n,i];}rows.push({order:n,maxMillionths:Number(mx),atDegree:i});
 }
 return {orders:[first,last],worstMillionths:Number(worst),attaining:where,angleCells:points,offsetCells:offsets,sBinsPerUnit:4,argumentBinsPerUnit:argGrid,rows};
}
module.exports={verify,cosines,sqrtFloor,sqrtCeil,ceil};if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));
