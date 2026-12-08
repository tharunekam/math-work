'use strict';
const F=require('./pair-forms.js'),{old,add,sub,eq,sc,uniq,key,modPlane,prim}=F;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function pairRelations(values){
 const pairs=[];for(let i=0;i<values.length;i++)for(let j=0;j<=i;j++)pairs.push([i,j,add(values[i],values[j])]);
 const arr=[];
 for(let i=0;i<pairs.length;i++)for(let j=0;j<i;j++){const [a,b,p]=pairs[i],[c,d,q]=pairs[j];
  if(a===c||a===d||b===c||b===d)continue;const g=prim(sub(p,q));if(g.slice(1).some(x=>x))arr.push(g);
 }
 return uniq(arr);
}
function line(h,g){
 const m=(a,b)=>h[a]*g[b]-g[a]*h[b],dir=[m(2,3),m(3,1),m(1,2)];
 const k=dir.findIndex(x=>x);if(k<0)return null;const p=k+1,i=(k+1)%3+1,j=(k+2)%3+1;
 let d=dir[k],u=[0,0,0],w=dir.slice();
 u[i-1]=-m(0,j);u[j-1]=-m(i,0);
 let v=[d,...u,...w];const factor=v.reduce(gcd,0)*(d<0?-1:1);v=v.map(x=>x/factor);
 return {d:v[0],u:v.slice(1,4),w:v.slice(4),k};
}
function planeOK(h){
 const v=old.map(o=>modPlane(o,h));return uniq(v).length===7&&!v.some(z=>eq(z,F.zero));
}
// Parameter q is a,b, or c, so all three coordinates must reach (-2,2)
// simultaneously. Ordered representatives use 0<a<b<|c|<2; use exact
// rational endpoints throughout, with a separate test for each sign of c.
function feasible(L,sign){
 const {u,w,d}=L;let low=[-2,1],high=[2,1];
 function positive(m,n){if(n===0)return m>0;const r=n>0?[-m,n]:[m,-n];if(n>0){if(r[0]*low[1]>low[0]*r[1])low=r}else if(r[0]*high[1]<high[0]*r[1])high=r;return low[0]*high[1]<high[0]*low[1];}
 return positive(u[0],w[0])&&positive(u[1]-u[0],w[1]-w[0])&&positive(sign*u[2]-u[1],sign*w[2]-w[1])&&positive(2*d-sign*u[2],-sign*w[2]);
}
function lines(){
 const {planes,extra}=F.forms(),base=planes.filter(planeOK),all=new Map(),s=old.map(o=>sc(o,2));
 for(const e of extra)for(const g of pairRelations(uniq([...s,e])))for(const h of base){
   const L=line(h,g);if(!L||!feasible(L,1)&&!feasible(L,-1))continue;
   const id=[L.d,...L.u,...L.w].join(',');
   if(!all.has(id))all.set(id,L);
 }
 return [...all.values()];
}
module.exports={pairRelations,line,planeOK,feasible,lines};
