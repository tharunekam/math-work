"use strict";
function assert(value){if(!value)throw Error("identity failed");}
function convolution(a,b,h){
 const c=Array(h+1).fill(0n);
 for(let i=0;i<a.length&&i<=h;i++)for(let j=0;j<b.length&&i+j<=h;j++)c[i+j]+=a[i]*b[j];
 return c;
}
function blocks(radices,phase,h){
 const a=[1n],b=[1n];let d=1,j=0;
 while(d<=h){
   const width=radices(j),e=phase(j);
   for(let r=1;r<width&&r*d<=h;r++)for(let k=0;k<d&&r*d+k<=h;k++){
     a[r*d+k]=(r%2?e:1n)*a[k];b[r*d+k]=(r%2?-e:1n)*b[k];}
   d*=width;j++;
 }return [a,b];
}
function test(){
 const h=512;
 for(let b=2;b<=25;b++)for(let e of [1n,-1n]){
   const p=Array.from({length:b},(_,j)=>j%2?e:1n),q=p.map((x,i)=>i%2?-x:x);
   const c=convolution(p,q,2*b-2);
   c.forEach((x,i)=>assert(x===(i%2?0n:b%2||i/2<b/2?1n:-1n)));
 }
 const phase=j=>[1n,-1n,-1n,1n,1n][j%5];
 const [ca,cb]=blocks(()=>3,phase,h);
 const constProduct=convolution(ca,cb,h);
 constProduct.forEach((x,n)=>assert(x===(n%2?0n:1n)));
 const [a,b]=blocks(j=>[4,8,2][j%3],phase,h);
 const test=convolution(a,b,h);
 for(let n=0;n<=h;n++){
   let x=n>>1,s=1n,k=0;const ordered=[2,3,1];
   while(x){const w=ordered[k++%3];if(x&(1<<(w-1)))s=-s;x>>=w;}
   assert(test[n]===(n%2?0n:s));
 }
 const p=[1n,-1n,-1n,1n,-1n,1n,1n,1n],m=p.length;
 const af=[],bf=[];
 for(let n=0;n<=h;n++){let d=Math.floor(n/(2*m));af[n]=ca[d];bf[n]=(n%2?-1n:1n)*p[(n>>1)%m]*cb[d];}
 convolution(af,bf,h).forEach((x,n)=>assert(x===(n%2?0n:p[(n>>1)%m]*((Math.floor((n>>1)/m)%2)?-1n:1n))));
 const signs=[1n,1n,1n,-1n,1n,-1n,1n,-1n,-1n];
 for(let [i,j,L]of [[2,4,4],[3,6,6],[5,8,40],[7,9,63]]){
   const low=(w,n)=>n%w?0n:((n/w)%(L/w))%2?signs[w-1]:1n;
   let x=[],y=[],u=[],v=[];
   for(let n=0;n<=h;n++){
     x[n]=low(i,n)*ca[Math.floor(n/L)];y[n]=low(j,n)*cb[Math.floor(n/L)];
     u[n]=n%i?0n:(n/i)%2?signs[i-1]:1n;v[n]=n%j?0n:(n/j)%2?signs[j-1]:1n;
   }
   const cp=convolution(x,y,h),ref=convolution(u,v,h);assert(cp.every((v,n)=>v===ref[n]));
 }return{block_radices_checked:24,signed_examples_checked_through:h,paired_weight_lcms:[4,6,40,63]};
}
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(test(),null,2));
