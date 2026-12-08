'use strict';
const P=require('./projection.js'),G=require('./grade.js'),{parse}=require('./group-palettes.js');
const {sub,mul,add,scale,sq,T,chi,C}=P;
function distance(c,d){
 const M=mul(c.M,d.M),x=sub(mul(c.X,d.M),mul(d.X,c.M)),y=sub(mul(c.Y,d.M),mul(d.Y,c.M));
 return [add(mul(chi,sq(x)),sq(sub(scale(y,2),mul(T,x)))),scale(mul(chi,sq(M)),4)];
}
function clique(vertices,edge){
 let best=0;
 function walk(cons,candidates){if(cons+candidates.length<=best)return;best=Math.max(best,cons);
   for(let j=0;j<candidates.length; j++){if(cons+candidates.length-j<=best)return;const v=candidates[j];walk(cons+1,candidates.slice(j+1).filter(u=>edge[v][u]))}
 }
 walk(0,vertices);return best;
}
function refine(chart,r,q,res){
 const {sites,eq}=res,labels=r.v.map(v=>[parse(v),parse(r.c[0])]);
 const equal=(x,y)=>eq(sub(mul(x[0],y[1]),mul(y[0],x[1])));
 let c={M:C(1),X:[],Y:[],B:C(1)},unit=[C(1),C(1)];
 const pool=[...sites.map(s=>({c:s.c,extra:s.extra?[s.extra,s.c.M]:null})),{c,extra:labels.some(v=>equal(v,unit))?null:unit}];
 const colors=[];
 function index(u){
   if(labels.some(v=>equal(v,u)))return -1;
   const n=colors.findIndex(v=>equal(v,u));
   if(n>=0)return n;colors.push(u);return colors.length-1;
 }
 const vertex=pool.map(s=>s.extra?index(s.extra):-1),ed=pool.map((s,i)=>pool.map((v,j)=>i>j?index(distance(s.c,v.c)):-2));
 let best=0;
 for(const a of (labels.length===7?[-1,...colors.map((_,i)=>i)]:[-1])){
   const vs=vertex.map((id,j)=>id===-1||id===a?j:-1).filter(x=>x>=0);
   const graph=pool.map((_,i)=>pool.map((__,j)=>{const z=ed[Math.max(i,j)][Math.min(i,j)];return z===-1||z===a}));
   best=Math.max(best,clique(vs,graph));
 }
 return best;
}
module.exports={distance,clique,refine};
