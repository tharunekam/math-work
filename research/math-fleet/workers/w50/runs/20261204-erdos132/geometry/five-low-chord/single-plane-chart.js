'use strict';
function parameterLowChordPlane(K,entry,univ,makePolys) {
 const {plane,words}=entry;let E=K,lift=x=>x,S=null;const circle=!K.zero(plane[3]);
 if(circle){
  if(K.d!==1)throw Error('new nonlinear heptagon plane');const [c,a,b,h]=plane.map(v=>v[0]),k=K.k[0],delta=k*k*a*a+k*b*b-4n*k*k*c*h;
  if(delta<0n)return {empty:true};let root=0n;while((root+1n)*(root+1n)<=delta)root++;
  if(root*root===delta)S=K.C(root);else{const C=x=>[BigInt(x),0n];E={d:2,O:C(0),I:C(1),C,zero:a=>!a[0]&&!a[1],add:(a,b)=>[a[0]+b[0],a[1]+b[1]],sub:(a,b)=>[a[0]-b[0],a[1]-b[1]],mul:(a,b)=>[a[0]*b[0]+delta*a[1]*b[1],a[0]*b[1]+a[1]*b[0]]};S=[0n,1n];lift=a=>C(a[0]);}
 }
 const {O,I,C,mul,zero,sub}=E,P=makePolys(E),{plus,minus,scale,times}=P,k=lift(K.k),[c,a,b,h]=plane.map(lift),norm=(x,y)=>plus(times(x,x),scale(times(y,y),k));
 let Q;
 if(circle){const T=[I,O,k],U=[I,O,sub(O,k)],den=scale(T,mul(C(2),mul(k,h)));
  const px=plus(scale(T,sub(O,mul(k,a))),scale(U,S)),py=plus(scale(T,sub(O,b)),[O,mul(C(2),S)]);
  Q=[scale(den,h),scale(px,h),scale(py,h),minus([],plus(plus(scale(den,c),scale(px,a)),scale(py,b)))];
 }else{
  const v=zero(b)?a:b,other=zero(b)?b:a,first=[O,v],second=[sub(O,c),sub(O,other)];
  const x=zero(b)?second:first,y=zero(b)?first:second;
  Q=[[mul(v,v)],scale(x,v),scale(y,v),norm(x,y)];
 }
 if(minus(norm(Q[1],Q[2]),times(Q[0],Q[3])).length)throw Error('wrong lifted plane chart');
 const L=K.labels.map(v=>v.reduce((s,a,j)=>plus(s,scale(Q[j],lift(a))),[])),H=lift(K.H),Hq=scale(Q[0],H),pal=L.map(v=>scale(times(v,Q[0]),mul(H,H)));
 const ban=[Q[0],...L,...L.flatMap((a,i)=>L.slice(0,i).map(b=>minus(a,b)))];
 if(ban.some(v=>!P.trim(v).length))return {empty:true};
 const all=[...univ,...words],sites=all.map(w=>{const v=minus(L[w>>12],L[(w>>9)&7]),z=minus(L[w>>12],L[(w>>6)&7]);
  const X=scale(minus(scale(v,lift(K.f[1])),scale(z,lift(K.e[1]))),k),Y=minus(scale(z,lift(K.e[0])),scale(v,lift(K.f[0])));
  const rad=minus(norm(minus(X,scale(Hq,lift(K.pins[0][0]))),minus(Y,scale(Hq,lift(K.pins[0][1])))),pal[w>>12]);return {w,X,Y,rad};});
 function edges(i,j){const A=sites[i],B=sites[j],h=norm(minus(A.X,B.X),minus(A.Y,B.Y));return pal.map(v=>minus(h,v));}
 return {E,P,Q,L,ban,sites,edges,circle};
}
module.exports={parameterLowChordPlane};
