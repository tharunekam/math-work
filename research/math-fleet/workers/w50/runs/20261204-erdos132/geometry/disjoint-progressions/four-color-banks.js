/* Finite bank of all exterior sites having any spoke in a four-colour frame's base palette.
   Coordinates and all six spokes stored as canonical real quadratic numbers. */
'use strict';
const {frame}=require('./four-color-axes');
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){let t=a%b;a=b;b=t;}return a;}
function squarefree(n){
 let z=n,s=1;for(let p=2;p*p<=z;p++)while(z%(p*p)===0){s*=p;z/=p*p;}return [s,z];
}
function number(a,b,z,d){
 if(z===0)b=0;if(z===1){a+=b;b=0;}if(!b)z=0;
 const g=gcd(gcd(a,b),d);if(![a,b,z,d].every(Number.isSafeInteger)||!d)throw Error('quadratic integer range');
 return [a/g,b/g,z,d/g].join(',');
}
function onSupport(P,U,W,b,e,z,F){
 for(const [i,j] of [[0,1],[3,4]]){
  const a=P[j][1]-P[i][1],c=P[i][0]-P[j][0],n=a*P[i][0]+c*P[i][1];
  if(number(a*U+c*W-F*n,a*b+c*e,z,1)===number(0,0,0,1))return true;
 }
 return false;
}
function bank(h,H,board=null,cap=4){
 const {P,S}=board||frame(h,H),N=P.map(([x,y])=>x*x+S*y*y);
 const V=[...new Set(P.flatMap(([x,y],i)=>P.slice(0,i).map(([v,w])=>(x-v)**2+S*(y-w)**2)))];
 const old=new Set(V.map(v=>number(v,0,0,1))),zero=number(0,0,0,1),one=number(1,0,0,1);
 const diffs=[...new Set(V.flatMap(v=>V.map(w=>v-w)))];
 const locations=new Map();
 for(let i=0;i<6;i++)for(const R of V)for(let j=0;j<6;j++)for(let k=0;k<j;k++)for(const delta of diffs){
  const A=2*(P[j][0]-P[k][0]),B=2*S*(P[j][1]-P[k][1]),C=N[j]-N[k]-delta,F=S*A*A+B*B;
  const off=C-A*P[i][0]-B*P[i][1],Z=R*F-S*off*off;
  if(Z<0)continue;const [sf,z]=Z?squarefree(Z):[0,0];
  const U=F*P[i][0]+S*A*off,W=F*P[i][1]+B*off;
  for(const sign of (Z?[1,-1]:[1])){
   const b=B*sign*sf,e=-A*sign*sf;
   const v=number(W,e,z,F);if(onSupport(P,U,W,b,e,z,F))continue;
   const key=number(U,b,z,F)+'|'+v;if(locations.has(key))continue;
   const vals=P.map(([x,y])=>{
    const dx=U-F*x,dy=W-F*y;
    return number(dx*dx+S*dy*dy+(b*b+S*e*e)*z,2*(dx*b+S*dy*e),z,F*F);
   });
   if(vals.includes(zero))continue;
   const fresh=[...new Set(vals.filter(x=>!old.has(x)))].sort();
   if(fresh.length<=cap)locations.set(key,{key,spokes:vals,fresh});
  }
 }
 return {h,H,P,S,V,points:[...locations.values()]};
}
function combined(h,H,board=null,cap=4){
 const B=bank(h,H,board,cap),{P,S}=B,by=new Map(B.points.map(z=>[z.key,z])),n=P.map(([x,y])=>x*x+S*y*y);
 const old=new Set(B.V.map(v=>number(v,0,0,1))),zero=number(0,0,0,1),one=number(1,0,0,1);
 const eq=[];for(let j=0;j<6;j++)for(let i=0;i<j;i++)eq.push([2*(P[j][0]-P[i][0]),2*S*(P[j][1]-P[i][1]),n[j]-n[i]]);
 for(let i=0;i<eq.length;i++)for(let j=0;j<i;j++){
   const [a,b,c]=eq[i],[d,e,f]=eq[j];let det=a*e-b*d;if(!det)continue;
   let x=c*e-b*f,y=a*f-c*d;if(det<0){det=-det;x=-x;y=-y;}
   const yy=number(y,0,0,det);if(onSupport(P,x,y,0,0,0,det))continue;
   const key=number(x,0,0,det)+'|'+yy;if(by.has(key))continue;
   const vals=P.map(([v,w])=>number((x-det*v)**2+S*(y-det*w)**2,0,0,det*det));
   const fresh=[...new Set(vals.filter(v=>!old.has(v)))].sort();
   if(fresh.length<=cap&&!vals.includes(zero))by.set(key,{key,spokes:vals,fresh});
 }
 return {...B,calibrated:B.points.length,points:[...by.values()]};
}
function summaries(B){
 const freq={};for(const p of B.points)freq[p.fresh.length]=(freq[p.fresh.length]||0)+1;
 const by=new Map();for(const p of B.points){const key=p.fresh.join('|');if(!by.has(key))by.set(key,{mask:p.fresh,n:0});by.get(key).n++;}
 const masks=[...by.values()],sets=new Map([['',[]]]);let front=[[]];
 while(front.length){const next=[];for(const a of front)for(const {mask} of masks){
  if(!mask.length)continue;const s=[...new Set([...a,...mask])].sort(),key=s.join('|');
  if(s.length<=4&&!sets.has(key)){sets.set(key,s);next.push(s);}
 }front=next;}
 const histogram={};let max=0,nmax=0;for(const s of sets.values()){
  const count=masks.reduce((n,m)=>n+(m.mask.every(x=>s.includes(x))?m.n:0),0);
  histogram[count]=(histogram[count]||0)+1;if(count>max){max=count;nmax=1;}else if(count===max)nmax++;
 }
 return {h:B.h,H:B.H,old:B.V,sites:B.points.length,byFresh:freq,masks:masks.length,unions:sets.size,max,nmax,histogram};
}
module.exports={number,squarefree,bank,combined,summaries};
if(require.main===module)for(const [h,H] of [[0,1],[0,3],[0,4],[1,1],[1,2],[1,4]])console.log(JSON.stringify(summaries(combined(h,H))));
