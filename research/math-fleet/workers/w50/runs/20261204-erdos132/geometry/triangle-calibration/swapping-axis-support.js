'use strict';
const H=require('./three-old-subsets.js'),P=require('../five-chord/projection.js'),A=require('../five-chord/one-old-axial.js');
const {D,old}=H,{C,sub,add,mul,sq,scale,key}=P;
const proj=[C(2),[-1n,3n],[-1n,-3n]],rr=proj.map(v=>scale(v,-1)),constant=p=>[p,[],[],[]];
const uniq=a=>[...new Map(a.map(q=>[q.map(key).join('|'),q])).values()];
function curves(){
 const out=[];
 for(let i=0;i<3;i++)for(let j=0;j<4;j++){
  const s={i,j,U:C(1),V:scale(proj[i],-1),W:sub(D,old[j])};
  if(A.branches(s)[0].quadratic)out.push(s);
 }
 return out;
}
function constantValues(){
 const result=[...old,D];for(const r of rr){
   result.push(sq(r));for(const a of proj)result.push(sub(add(D,sq(r)),mul(a,r)));
   for(const b of rr)result.push(sq(sub(r,b)),add(add(sq(r),sq(b)),mul(r,b)));
 }
 return uniq(result.map(constant));
}
function one(s){
 const x2=scale(s.W,-1),x1=scale(s.V,-1),out=[[x2,x1]];
 for(const a of proj)out.push([add(D,x2),sub(x1,a)]);
 for(const r of rr)for(const n of [1,-2])out.push([add(x2,sq(r)),add(x1,scale(r,n))]);
 return out;
}
function quadraticProduct(a,b,s){
 const c=mul(a[1],b[1]);
 return [sub(mul(a[0],b[0]),mul(s.W,c)),sub(add(mul(a[0],b[1]),mul(a[1],b[0])),mul(s.V,c))];
}
function normPair(E,s,t){
 const c=[E[0],E[1]],d=[E[2],E[3]];
 const c2=quadraticProduct(c,c,s),cd=quadraticProduct(c,d,s),d2=quadraticProduct(d,d,s);
 return P.norm(c2.map((p,i)=>add(sub(p,mul(t.V,cd[i])),mul(t.W,d2[i]))),s);
}
function support(e,s,t){
 const f=normPair(e,s,t);if(f.length)return A.squarefree(f);
 const n=[1,2,3,4].map(z=>normPair([add(e[0],C(z)),...e.slice(1)],s,t));
 // 24 times coefficients at powers 1,2,3, for the monic norm with zero
 // constant term. The first nonzero one detects all additional zero roots.
 const weights=[[96,-72,32,-6],[-104,114,-56,11],[36,-48,28,-6]];
 for(const w of weights){
   const v=n.reduce((r,v,i)=>add(r,scale(v,w[i])),[]);if(v.length)return A.squarefree(v);
 }
 return C(1);
}
function angleFactors(){
 const c=curves(),known=constantValues(),bag=new Set();
 for(const v of c)bag.add(key(A.squarefree(sub(sq(v.V),scale(v.W,4)))));
 for(let i=0;i<c.length;i++)for(let j=0;j<=i;j++){
   const s=c[i],t=c[j],x=one(s).map(([a,b])=>[a,b,[],[]]),y=one(t).map(([a,b])=>[a,[],b,[]]);
   const pair=[1,-2].map(k=>[scale(add(s.W,t.W),-1),scale(s.V,-1),scale(t.V,-1),C(k)]);
   const list=uniq([...known,...x,...y,...pair]);
   for(let m=0;m<list.length;m++)for(let n=0;n<m;n++){
     const v=support(list[m].map((p,i)=>sub(p,list[n][i])),s,t);
     if(v.length>1)bag.add(key(v));
   }
 }
 return {known:known.length,curves:c.length,raw:[...bag]};
}
module.exports={proj,rr,curves,constantValues,one,quadraticProduct,normPair,support,angleFactors};
