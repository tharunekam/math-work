/* Exact oblique coordinates and modular prefilters for completing an eight-site sparse
   anchor in the seven-color board. For a budget of at most two, each valid observer is
   either a circumcenter or has at least four old spokes. With no four collinear this
   yields a noncollinear known triple. All construction divisions are in the pin field. */
'use strict';
const {field}=require('./pin-number-field.js'),{unfold,cmb}=require('./short-pin-extensions.js');
const primes=[];for(let p=1009;p<12000;p+=2){let ok=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){ok=false;break;}if(ok)primes.push(p);}
function geometry(w,sol){
 const F=field(sol.f),{add,sub,mul,div,inv,sq,sc,zero,is0}=F,L=sol.lengths.map(F.r),D=unfold(w).map(row=>row.map(c=>c<0?zero:L[c])),N=D.length;
 let basis=null;for(let j=2;j<N&&!basis;j++){const A=D[0][1],B=D[0][j],C=div(sub(add(A,B),D[1][j]),F.r(2)),Z=sub(mul(A,B),sq(C));if(!is0(Z))basis={A,B,C,Z,j};}
 if(!basis)throw Error('collinear eight-site core');const {A,B,C,Z,j}=basis,iv=inv(Z),half=inv(F.r(2));
 const coords=(u,v)=>[mul(iv,sub(mul(B,u),mul(C,v))),mul(iv,sub(mul(A,v),mul(C,u)))];
 const P=D.map((q,i)=>coords(mul(half,sub(add(A,D[0][i]),D[1][i])),mul(half,sub(add(B,D[0][i]),D[j][i]))));
 const nm=([x,y])=>add(add(mul(A,sq(x)),sc(mul(C,mul(x,y)),2)),mul(B,sq(y))),df=(a,b)=>a.map((v,j)=>sub(v,b[j])),dist=(a,b)=>nm(df(a,b)),det=(u,v)=>sub(mul(u[0],v[1]),mul(v[0],u[1]));
 const triple=[];for(const [i,j,k] of cmb(N,3)){const U=df(P[j],P[i]).map(z=>sc(z,2)),V=df(P[k],P[i]).map(z=>sc(z,2)),d=det(U,V);if(!is0(d))triple.push({i,j,k,U,V,d});}
 return {F,L,D,N,P,A,B,C,Z,coords,nm,df,det,dist,triple};
}
function residue(g){
 const {F,L,Z,triple}=g;for(const p of primes){const md=a=>(a%p+p)%p;let s=-1;
  for(let t=0;t<p;t++)if(!F.p.reduceRight((v,a)=>md(v*t+Number(a%BigInt(p))),0)){s=t;break;}if(s<0)continue;
  const iv=Array(p).fill(0);iv[1]=1;for(let t=2;t<p;t++)iv[t]=p-Math.floor(p/t)*iv[p%t]%p;let bad=false;
  function ev(a){const d=md(Number(a.at(-1)%BigInt(p)));if(!d)bad=true;return a.slice(0,-1).reduceRight((v,b)=>md(v*s+Number(b%BigInt(p))),0)*iv[d]%p;}
  const ls=L.map(ev);if(bad||new Set(ls).size!==L.length||ls.includes(0)||!ev(Z)||triple.some(t=>!ev(t.d))||bad)continue;return {p,s,md,iv,ev,ls};
 }throw Error('no good prime');
}
function candidates(g,b){
 const {F,P,D,L,N,triple,coords,dist}=g,{sub,add,mul,zero,key,is0}=F,{p,s,md,iv,ev,ls}=residue(g),q=P.map(v=>v.map(ev)),nn=D[0].map(ev),A=ev(g.A),B=ev(g.B),C=ev(g.C),iz=iv[ev(g.Z)],set=new Set(ls);
 const pts=new Map(),V=[],known=new Set(L.map(key)),ids=new Set(P.map(v=>v.map(key).join('|'))),used=[];
 function exact(t,labels){const {i,j,k,U,V:v,d}=t,u0=sub(sub(D[0][j],D[0][i]),labels?sub(L[labels[1]],L[labels[0]]):zero),v0=sub(sub(D[0][k],D[0][i]),labels?sub(L[labels[2]],L[labels[0]]):zero),h=F.inv(d),K=mul(h,sub(mul(u0,v[1]),mul(v0,U[1]))),T=mul(h,sub(mul(v0,U[0]),mul(u0,v[0]))),pt=coords(K,T),id=pt.map(key).join('|');if(ids.has(id)||pts.has(id))return;
  const vals=P.map(z=>dist(z,pt));if(vals.some(is0))return;const fresh=[...new Set(vals.map(key).filter(z=>!known.has(z)))];if(fresh.length>b)return;
  pts.set(id,true);V.push(pt);used.push(fresh);
 }
 const subsets=cmb(N,N-2*b),todo=new Set(subsets.map((_,j)=>j)),anchors=[];
 while(todo.size){let best=null,cov=[];for(const t of triple){const ix=[...todo].filter(i=>[t.i,t.j,t.k].every(j=>subsets[i].includes(j)));if(ix.length>cov.length){best=t;cov=ix;}}
  if(!cov.length)throw Error('not enough old noncollinear anchors');anchors.push(best);for(const i of cov)todo.delete(i);}
 for(const t of triple){
  const U=t.U.map(ev),E=t.V.map(ev),dd=iv[ev(t.d)],{i,j,k}=t;
  function tryOne(labels){const u=md(nn[j]-nn[i]-(labels?ls[labels[1]]-ls[labels[0]]:0)),v=md(nn[k]-nn[i]-(labels?ls[labels[2]]-ls[labels[0]]:0)),K=md(u*E[1]-v*U[1])*dd%p,T=md(v*U[0]-u*E[0])*dd%p,x=md(B*K-C*T)*iz%p,y=md(A*T-C*K)*iz%p;
   const vals=q.map(([a,b])=>{const X=md(x-a),Y=md(y-b);return md(md(A*X)*X+md(2*C*X)*Y+md(B*Y)*Y);});
   if(labels&&vals[i]!==ls[labels[0]])return;if(new Set(vals.filter(v=>!set.has(v))).size>b)return;exact(t,labels);
  }
  tryOne(null);if(anchors.includes(t))for(let i=0;i<L.length;i++)for(let j=0;j<L.length;j++)for(let k=0;k<L.length;k++)tryOne([i,j,k]);
 }
 return {V,used,p,s,anchors:anchors.length};
}
module.exports={geometry,residue,candidates};
