'use strict';
const PP=require('../five-chord/projection.js'),A=require('../five-chord/one-old-axial.js'),E=require('../five-chord/one-old-special.js');
const {C,add,sub,mul,sq,scale,key,gcd,quo}=PP;
const D=[1n,0n,3n],one=C(1);
const rot=([x,y])=>[scale(add(x,y),-1),x],norm=(x,y)=>add(add(sq(x),mul(x,y)),sq(y));
const v=[[1n,-2n,-3n],[0n,4n]],a=[D,[]],pins=[a,rot(a),rot(rot(a)),v,rot(v),rot(rot(v))];
const old=[scale(D,3),...pins.slice(3).map(([x,y])=>sub(scale(D,2),add(scale(x,2),y)))];
const center={x:[],y:[],d:one},sites=pins.map(([x,y])=>({x,y,d:D}));
const frac=(n,d=one)=>({n,d}),subF=(a,b)=>sub(mul(a.n,b.d),mul(b.n,a.d));
const dist=(a,b)=>{const d=mul(a.d,b.d);return frac(norm(sub(mul(a.x,b.d),mul(b.x,a.d)),sub(mul(a.y,b.d),mul(b.y,a.d))),sq(d))};
const reducePoint=c=>{const g=gcd(c.x,gcd(c.y,c.d));return {x:PP.divide(c.x,g),y:PP.divide(c.y,g),d:PP.divide(c.d,g)}};
const reduceF=r=>{const g=gcd(r.n,r.d);return frac(PP.divide(r.n,g),PP.divide(r.d,g))};
const oldL=old.map(n=>frac(n,D));
function cramer(i,j,k,values,dd){
 const [pa,qa]=pins[i];
 function normal(j){const x=sub(pins[j][0],pa),y=sub(pins[j][1],qa);return [add(scale(x,2),y),add(x,scale(y,2))]}
 const [e,f]=normal(j),[g,h]=normal(k),dt=sub(mul(e,h),mul(f,g));
 const m=mul(D,sub(values[0],values[1])),n=mul(D,sub(values[0],values[2]));
 return reducePoint({x:sub(mul(m,h),mul(n,f)),y:sub(mul(n,e),mul(m,g)),d:mul(dd,dt)});
}
function pool(){
 const rows=[],generic=[];
 const identity=(p,q)=>!sub(mul(p.x,q.d),mul(q.x,p.d)).length&&!sub(mul(p.y,q.d),mul(q.y,p.d)).length;
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++)for(let l=0;l<4;l++)for(let m=0;m<4;m++)for(let n=0;n<4;n++){
   const c=cramer(i,j,k,[l,m,n].map(b=>old[b]),D),sp=dist(c,sites[i]),poly=subF(sp,oldL[l]);
   if(!sub(norm(c.x,c.y),sq(c.d)).length||(!c.x.length&&!c.y.length))continue;
   const avoid=[c.d,sub(norm(c.x,c.y),sq(c.d)),D,...old];
   for(let x=0;x<4;x++)for(let y=0;y<x;y++)avoid.push(sub(old[x],old[y]));
   const F=A.drop(poly,avoid);if(F.length===1)continue;
   if(!F.length&&!generic.some(s=>identity(c,s)))generic.push(c);
   rows.push({c,i,j,k,l,m,n,p:A.squarefree(F)});
 }
 return {rows,generic};
}
function angles({rows,generic}){
 const f=new Set(rows.filter(z=>z.p.length>1).map(z=>key(z.p)));
 const pp=[...sites,center,...generic],ll=[];
 for(let i=0;i<pp.length;i++)for(let j=0;j<i;j++){
   const r=reduceF(dist(pp[i],pp[j]));if(!ll.some(q=>!subF(r,q).length))ll.push(r);
 }
 for(let i=0;i<ll.length;i++)for(let j=0;j<i;j++){
   const p=subF(ll[i],ll[j]);if(p.length>1)f.add(key(A.squarefree(p)));
 }
 return E.atoms([...f].map(p=>({p}))).map(key);
}
module.exports={D,one,pins,sites,old,oldL,norm,center,dist,frac,subF,cramer,pool,angles,reduceF};
