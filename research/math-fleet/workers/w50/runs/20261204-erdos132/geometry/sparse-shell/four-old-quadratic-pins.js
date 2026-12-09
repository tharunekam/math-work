'use strict';
const {geometry}=require('./eight-core-observers.js');
const {grade}=require('./eight-core-completions.js');
function integerRoot(n){
 if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){const y=(x+n/x)/2n;if(y>=x)return x*x===n?x:null;x=y;}
}
function quadraticRoot(F,c){
 if(F.d!==2||F.p[2]!==1n)throw Error('monic quadratic required');
 const {add,sub,mul,div,sc,r,zero,el,is0,sq,eq}=F,half=div(r(1),r(2));
 const h=F.p[1],D=r(h*h-4n*F.p[0]),T=el([h,2n]),u=el([2n*c[0]-h*c[1]],2n*c[2]),v=el([c[1]],2n*c[2]);
 const root=q=>{if(q[1])throw Error('rational expected');const a=integerRoot(q[0]),b=integerRoot(q[2]);return a===null||b===null?null:el([a],b);};
 let z=null;
 if(is0(v)){z=root(u);if(!z){const y=root(div(u,D));if(y)z=mul(y,T);}}
 else{const k=root(sub(sq(u),mul(D,sq(v))));if(k)for(const y of [k,sc(k,-1)]){const x=root(mul(half,add(u,y)));if(x&&!is0(x)){z=add(x,mul(T,div(v,sc(x,2))));break;}}}
 if(z&&!eq(sq(z),c))throw Error('incorrect quadratic root');return z;
}
function bank(g){
 const {F,P,L,D,df,dist,coords,nm,det,triple,A,B,C}=g,{r,add,sub,mul,div,inv,sc,sq,zero,is0,key}=F,old=new Set(L.map(key)),seen=new Set(P.map(q=>q.map(key).join('|'))),V=[],used=[],irr=[];
 const plus=(p,q)=>p.map((v,i)=>add(v,q[i])),scale=(p,c)=>p.map(v=>mul(v,c));
 const dot=(p,q)=>add(mul(p[0],add(mul(A,q[0]),mul(C,q[1]))),mul(p[1],add(mul(C,q[0]),mul(B,q[1]))));
 function point(p){const k=p.map(key).join('|');if(seen.has(k))return;seen.add(k);const ds=P.map(q=>key(dist(p,q)));const fresh=[...new Set(ds.filter(v=>!old.has(v)))];if(fresh.length<=3){V.push(p);used.push(fresh);}}
 for(const {i,j,k,U,V:v,d} of triple){const a=sub(D[0][j],D[0][i]),b=sub(D[0][k],D[0][i]);point(coords(div(sub(mul(a,v[1]),mul(b,U[1])),d),div(sub(mul(b,U[0]),mul(a,v[0])),d)));}
 for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
  const e=df(P[j],P[i]),d=D[i][j],normal=[sub(zero,add(mul(C,e[0]),mul(B,e[1]))),add(mul(A,e[0]),mul(C,e[1]))],nd=nm(normal);
  if(!is0(dot(normal,e))||is0(nd))throw Error('nonorthogonal anchor');
  for(let a=0;a<L.length;a++)for(let b=0;b<L.length;b++){
   const t=div(add(d,sub(L[a],L[b])),sc(d,2)),f=plus(P[i],scale(e,t)),c=div(sub(L[a],mul(sq(t),d)),nd),s=quadraticRoot(F,c);
   if(s){for(const sg of [s,sc(s,-1)])point(plus(f,scale(normal,sg)));continue;}
   const fresh=new Set();for(const p of P){const w=df(f,p),z=add(nm(w),mul(c,nd)),y=sc(dot(w,normal),2);if(!is0(y)||!old.has(key(z)))fresh.add(key(z)+'|'+key(y));}
   if(fresh.size<=3)irr.push([i,j,a,b,c.map(String)]);
  }
 }
 return {V,used,irr,p:null,s:null,anchors:28};
}
function check(w,sol){const g=geometry(w,sol),B=bank(g);if(B.irr.length)return {irr:B.irr,bank:B.V.length};return grade(w,sol,13,7,()=>B);}
module.exports={integerRoot,quadraticRoot,bank,check};
