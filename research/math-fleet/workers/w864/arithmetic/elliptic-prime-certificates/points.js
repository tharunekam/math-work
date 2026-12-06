'use strict';
const {gcd,mod,root}=require('./search-orders');
const {linearRoot,hilbert}=require('./class-curves');
function curveStep(opt,poly){
 const n=BigInt(opt.n),t=BigInt(opt.t),s=BigInt(opt.s),q=BigInt(opt.q),d=opt.d;
 function inv(a){let r=n,b=mod(a,n),u=0n,v=1n;while(b){const z=r/b;[r,b]=[b,r-z*b];[u,v]=[v,u-z*v];}if(r!==1n)throw Error('curve denominator');return mod(u,n);}
 const j=linearRoot(poly||hilbert(d),n),curves=[];
 if(j===0n||j===1728n){
   for(let a=1n;a<=80n;a++)curves.push(j===0n?[0n,a]:[a,0n]);
 }else{
   const k=j*inv(1728n-j)%n;let z=2n;while(root(z,n)!==null)z++;
   curves.push([3n*k%n,2n*k%n],[3n*k*z*z%n,2n*k*z*z*z%n]);
 }
 for(const [a,b] of curves){
   if(gcd(4n*a**3n+27n*b*b,n)!==1n)continue;
   function add(P,Q){
     if(!P)return Q;if(!Q)return P;const [x,y]=P,[v,w]=Q;
     if(x===v&&mod(y+w,n)===0n)return null;
     const slope=x===v?mod((3n*x*x+a)*inv(2n*y),n):mod((w-y)*inv(v-x),n);
     const X=mod(slope*slope-x-v,n);return [X,mod(slope*(x-X)-y,n)];
   }
   function times(P,h){let R=null;for(;h;h>>=1n){if(h&1n)R=add(R,P);P=add(P,P);}return R;}
   for(let x=1n,attempts=0;x<65n&&attempts<3;x++){
     const y=root(x*x*x+a*x+b,n);if(y===null)continue;attempts++;
     const Q=times([x,y],s);
     if(Q!==null&&times(Q,q)===null)return [n,t,s,a,[x,y]];
   }
 }
 throw Error('no valid curve '+n+' D='+d);
}
module.exports={curveStep};
