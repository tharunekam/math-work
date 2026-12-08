'use strict';
const {movingPinRing}=require('./moving-pin-ring.js');
function genericMovingBank(model,s=37,p=65521){
 const R=movingPinRing(model.h,s,p),{one,O,term,constant,add,sub,mul,eq,ev,mod,pow,ext,addE,subE,mulE,sqrt}=R,N=model.P.map(([a,j])=>[term(a,j),term(-a,-j)]),two=constant(2),four=constant(4);
 const old=[],axes=[];
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){
  const A=mul(N[i][0],N[j][1]),B=mul(N[i][1],N[j][0]),val=sub(sub(two,A),B);
  if(!old.some(h=>eq(h.val,val)))old.push({val,phases:[A,B]});
  const e=mul(N[i][0],N[j][0]);if(!axes.some(a=>eq(a.e,e)))axes.push({e,i,j});
 }
 const k=old.length;if(k!==4&&k!==5)throw Error('expected four or five intrinsic chords');
 const numerical=N.map(q=>q.map(ev)),hs=old.map(q=>ev(q.val)),zeroSet=new Set(hs);
 if(zeroSet.has(0)||zeroSet.size!==k||new Set(axes.map(a=>ev(a.e))).size!==axes.length)throw Error('bad residue for circular frame');
 const positions=new Map(),stats={templates:0,onCircle:0,tangent:0,duplicate:0,mergedAtResidue:0,weakAxes:0};
 const cross=(u,v,x,y)=>sub(mul(u,y),mul(v,x));
 function sameLineAtRoot(a,b,rp){
  // Intersection of two affine lines and the difference of the two norm quadrics.
  const delta=[sub(b.pin[1],a.pin[1]),sub(b.pin[0],a.pin[0]),sub(a.h,b.h)],lines=[a.line,b.line,delta];
  for(let j=1;j<3;j++){
   const L=lines[0],M=lines[j],D=cross(L[0],L[1],M[0],M[1]);
   if(!D.size)continue;if(!ev(D))return false;
   const X=cross(L[2],L[1],M[2],M[1]),Y=cross(L[0],L[2],M[0],M[2]),DD=mul(D,D);
   for(const [u,v,w] of lines)if(!eq(add(mul(u,X),mul(v,Y)),mul(w,D)))return false;
   if(!eq(mul(sub(X,mul(a.pin[0],D)),sub(Y,mul(a.pin[1],D))),mul(a.h,DD)))return false;
   return rp[0]===mod(ev(X)*pow(ev(D),-1))&&rp[1]===mod(ev(Y)*pow(ev(D),-1));
  }
  return lines.slice(1).every(M=>!cross(lines[0][0],lines[0][2],M[0],M[2]).size&&!cross(lines[0][1],lines[0][2],M[1],M[2]).size);
 }
 function create(pin,h,L){
  stats.templates++;const [u,v,w]=L,[a,b]=N[pin],H=old[h].val,M=sub(w,mul(v,b)),T=add(M,mul(u,a)),C=add(mul(a,M),mul(v,H)),disc=sub(mul(T,T),mul(mul(four,u),C));
  const ue=ev(u),ve=ev(v),we=ev(w),d=ev(disc);if(!ue||!ve||(!d&&disc.size))throw Error('nongeneric residue tangency or constant');
  if(!disc.size)stats.tangent++;
  const rt=sqrt(d),E=ev(T),us=pow(mod(2*ue),-1),vi=pow(ve,-1);
  const roots=rt?[rt,subE(0,rt)]:[0],on=[];
  for(const h0 of old[h].phases){const x=mul(a,h0),y=mul(b,sub(sub(two,H),h0));if(eq(add(mul(u,x),mul(v,y)),w))on.push([ev(x),ev(y)]);}
  const temp={pin:N[pin],h:H,line:L};
  for(const r of roots){const x=mulE(addE(E,r),us),y=mulE(subE(we,mulE(ue,x)),vi),q=[x,y],key=q.join(',');
   if(on.some(v=>v[0]===x&&v[1]===y)){stats.onCircle++;continue;}
   if(!positions.has(key))positions.set(key,{p:q,ts:[]});const group=positions.get(key);
   if(group.ts.some(a=>sameLineAtRoot(a,temp,q))){stats.duplicate++;continue;}
   if(group.ts.length)stats.mergedAtResidue++;group.ts.push(temp);
  }
 }
 for(let i=0;i<5;i++)for(let j=0;j<i;j++)for(let a=0;a<k;a++)for(let b=0;b<k;b++)create(i,a,[sub(N[j][1],N[i][1]),sub(N[j][0],N[i][0]),sub(old[a].val,old[b].val)]);
 for(const ax of axes){const g=[];for(let i=0;i<5;i++){const pr=add(N[i][0],mul(ax.e,N[i][1]));if(!g.some(([s])=>eq(s,pr)))g.push([pr,i]);}
  if(g.length<=3)stats.weakAxes++;
  for(const [,i] of g)for(let a=0;a<k;a++)create(i,a,[one,sub(O,ax.e),O]);
 }
 const pts=numerical.slice(),id0=x=>x[0]===0&&x[1]===0;
 const chargeCenter=stats.weakAxes>0;if(!chargeCenter)pts.push([0,0]);
 for(const g of positions.values()){if(id0(g.p)&&hs.includes(1))throw Error('center needs exact branch handling');for(const _ of g.ts)pts.push(g.p);}
 return {R,pts,old:hs,stats,chargeCenter};
}
module.exports={genericMovingBank};
