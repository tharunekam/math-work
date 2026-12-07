"use strict";
// Coordinates and row-pair labels are zero based. Each box lists two rows
// and two columns. Boxes with a repeated unordered row pair are allowed.
function rationalGain(u,v,x,y,steps=8){
 const sum=u+v,D=sum*(x+y),P=u*(x+y),delta=x*sum-P,J=BigInt(steps),W=J*D,scale=1n<<70n;
 let bound=0n;
 for(let k=0n;k<J;k++){
  const z=J*P+k*delta,zz=z+delta,a=z<zz?z:zz,b=z<zz?zz:z;
  const max4=2n*a<=W&&2n*b>=W?W*W:2n*b<W?4n*b*(W-b):4n*a*(W-a);
  bound+=2n*scale*sum*delta*delta*(2n*k+1n)/max4;
 }
 return bound;
}
function pairBound({reference,profile,natural,boxes,logBounds,minor,rationalOnly=false}) {
 const n=profile.length,P=BigInt(reference.permanent),base=Array.from({length:n},(_,i)=>i<reference.inner.length?reference.inner[i]:i);
 if(base[0]!==0||profile[0]!==0||new Set(profile).size!==n||profile.some(k=>!Number.isInteger(k)||k<0||k>=n)||reference.weights.length!==n)throw Error("bad distance profile");
 const log=(a,b)=>logBounds(BigInt(a),BigInt(b));
 let score=P*log(P,BigInt(natural))[0];
 for(let d=1;d<n;d++)score+=BigInt(reference.weights[d])*log(profile[d],base[d])[0];
 const initial=score,rows=new Map(),seen=new Set(),used=new Set(),parts=[];
 for(const [i,j,a,b] of boxes){
  if(![i,j,a,b].every(x=>Number.isInteger(x)&&x>=0&&x<n)||i>=j||a>=b)throw Error("bad box");
  const key=i+","+j,id=key+","+a+","+b;if(seen.has(id))throw Error("duplicate box");seen.add(id);
  if(!rows.has(key)){if(used.has(i)||used.has(j))throw Error("overlapping row pairs");used.add(i);used.add(j);rows.set(key,true);}
  const product=(x,I,A,J,B)=>BigInt(x[Math.abs(I-A)])*BigInt(x[Math.abs(J-B)]);
  const u=product(base,i,a,j,b),v=product(base,i,b,j,a),x=product(profile,i,a,j,b),y=product(profile,i,b,j,a);
  if(!u||!v||x*v===y*u)continue;
  const logs=(u+v)*log(x+y,u+v)[0]-u*log(x,u)[1]-v*log(y,v)[1];const pinsker=rationalGain(u,v,x,y);const gain=rationalOnly?pinsker:logs>pinsker?logs:pinsker;if(gain<=0n)continue;
  const M=minor(n,reference.inner,[i,j],[a,b]);if(typeof M!=="bigint"||M<0n)throw Error("invalid omitted permanent");
  score+=M*gain;parts.push({box:[i,j,a,b],minor:String(M),gain:String(gain)});
 }
 return {strict:score>0n,initial:String(initial),score:String(score),parts};
}
module.exports={pairBound,rationalGain};