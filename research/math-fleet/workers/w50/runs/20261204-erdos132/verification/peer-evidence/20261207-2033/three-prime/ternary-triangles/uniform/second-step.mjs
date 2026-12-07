import {affineZero} from './torsion-zero.mjs';
import {chartPieces} from './cone.mjs';
export function secondFamily(a,r,k,tar,phase,F){
 const D=3**12,m=(x,n)=>(x%n+n)%n,plus=(u,v)=>u.map((x,i)=>x+v[i]);
 const v=F[0].v.length,base=Array(v+1).fill(0),hd=base.slice();hd[v]=1;
 const T=(h,c,w)=>({h:m(h,4),c:m(c,D),v:w}),neg=t=>T(t.h+2,t.c,t.v),bar=t=>T(-t.h,-t.c,t.v.map(x=>-x)),mul=(t,u)=>T(t.h+u.h,t.c+u.c,plus(t.v,u.v));
 const A=T(a,F[0].c,[...F[0].v,0]),R=T(r,F[1].c,[...F[1].v,0]),Q=mul(A,A),Y=[A,neg(Q)],Z=[...Y,R],tau=T(2,2*D/3,base),unit=T(0,0,base),tilt=[...Y,neg(tau)],M=[...Z,...(tar===1?[neg(unit)]:tar===2?[neg(tau)]:[])];
 const P=k===0?M:M.flatMap(t=>tilt.map(w=>mul(t,bar(w))));const H=T(phase,0,hd);
 return [...P,...P.map(t=>neg(mul(H,bar(t))))];
}
export function mergeFamily(F,H){
 const D=3**12,m=(x,n)=>(x%n+n)%n,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),dot=(u,v)=>u.reduce((n,x,j)=>n+x*v[j],0);
 const t=F.map(x=>({c:m(x.c+dot(x.v,H.map(j=>j.c)),D),v:Array.from({length:H[0].v.length},(_,i)=>dot(x.v,H.map(y=>y.v[i])))}));
 const aa=t[0].v,bb=t[1].v;let k=aa.findIndex((x,i)=>x||bb[i]);if(k<0)return t.map(x=>({c:x.c,v:[]}));
 if(aa.some((x,i)=>x*bb[k]!==aa[k]*bb[i]))return [{c:0,v:[1,0]},{c:0,v:[0,1]}];
 let x=aa[k],y=bb[k],d=gcd(x,y);if((x||y)<0)d*=-1;x/=d;y/=d;
 function bez(a,b){if(!b)return [Math.abs(a),Math.sign(a),0];const [g,p,q]=bez(b,a%b);return [g,q,p-Math.trunc(a/b)*q];}
 let [g,u,v]=bez(-y,x),c=m(-y*t[0].c+x*t[1].c,D);
 return [{c:m(u*c,D),v:[x]},{c:m(v*c,D),v:[y]}];
}
export function secondCone(a,r,F){if(F[0].v.length===2)return true;const D=3**12,q=(r-a+4)%4;
 return chartPieces(a,q,[F[0],{c:(F[1].c-F[0].c+D)%D,v:F[1].v.map((x,i)=>x-F[0].v[i])}]).length>0;
}
export function second(a,r,stepOrder=[0,1,2]){
 let F=[[{c:0,v:[1,0]},{c:0,v:[0,1]}]],stages=[];
 for(const t of stepOrder){let next=new Map,nodes=0;
 for(const G of F)for(let k=0;k<2;k++)for(let h=0;h<4;h++){const out=affineZero(secondFamily(a,r,k,t,h,G),G[0].v.length+1);
 nodes+=out.nodes;for(const T of out.solutions){const V=mergeFamily(G,T);if(secondCone(a,r,V))next.set(JSON.stringify(V),V);}}
 F=[...next.values()];stages.push({target:t,count:F.length,nodes});}
 return {a,r,stages,F};
}