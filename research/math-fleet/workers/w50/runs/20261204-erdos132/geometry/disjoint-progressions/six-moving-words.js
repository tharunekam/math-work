/* Every local word on a moving six-colour line: a generic lift or an explicit
   polynomial of degree at most three vanishing at the line parameter. */
'use strict';
const {charts}=require('./six-generic-lines.js');
const {gcdZ,primitiveZ,divZ}=require('../six-higher-model-nine-projection.js');
const {sf}=require('./five-height-norms.js');
const P=[[-2,0],[0,0],[2,0],[-2,1],[0,1],[2,1]];
const at=(p,t)=>(p[0]||0)+(p[1]||0)*t;
function grade(id){
 const [Z,R]=charts[id],oldSet=new Map(),norm=(x,y)=>[x*x+2*x*y*Z[0]+y*y*R[0],2*x*y*Z[1]+y*y*R[1]];
 const zz=s=>at(Z,s),rr=s=>at(R,s),W=s=>rr(s)-zz(s)**2;
 const N=P.map(p=>norm(...p));for(let j=0;j<6;j++)for(let i=0;i<j;i++){const v=norm(P[j][0]-P[i][0],P[j][1]-P[i][1]);oldSet.set(v.join(),v);}
 const old=[...oldSet.values()],generic=[],exc=new Map();let words=0;
 function inspect(w){
  words++;const gs=[-1,-1,-1],L=[];for(let j=0;j<6;j++){
   const g=Math.max(0,w[j]-5);if(gs[g]<0){gs[g]=j;continue;}const i=gs[g];
   L.push({a:2*(P[j][0]-P[i][0]),b:2*(P[j][1]-P[i][1]),C:N[j].map((x,k)=>x-N[i][k]-(g?0:old[w[j]][k]-old[w[i]][k]))});
  }
  const u=L[0],v=L.find(q=>q.a*u.b!==q.b*u.a);let linear=null,dead=false;
  function constrain(a,b){if(!b){if(a)dead=true;return;}if(linear&&linear[0]*b!==a*linear[1])dead=true;else linear=[a,b];}
  let condition=[];
  if(!v){if(gs[0]<0)return;for(const q of L){const c=q.C.map((x,i)=>u.a?u.a*x-q.a*u.C[i]:u.b*x-q.b*u.C[i]);constrain(...c);}
  }else{
   const d=u.a*v.b-v.a*u.b,A=u.C.map((x,i)=>x*v.b-v.C[i]*u.b),B=v.C.map((x,i)=>x*u.a-u.C[i]*v.a);
   for(const q of L){const c=q.C.map((x,i)=>q.a*A[i]+q.b*B[i]-d*x);constrain(...c);}if(dead)return;
   if(gs[0]>=0){const i=gs[0],[x,y]=P[i],a=old[w[i]],ev=t=>{const k=at(A,t),m=at(B,t);return rr(t)*k*k-2*zz(t)*k*m+m*m+
     W(t)*(d*d*(at(N[i],t)-at(a,t))-2*d*(x*k+y*m));};
    const y0=ev(0),y1=ev(1),y2=ev(2),y3=ev(3),d1=y1-y0,d2=y2-2*y1+y0,d3=y3-3*y2+3*y1-y0;
    condition=[6*y0,6*d1-3*d2+2*d3,3*d2-3*d3,d3];
    if(!condition.every(Number.isSafeInteger))throw Error('cubic coefficient range');
    while(condition.length&&!condition.at(-1))condition.pop();
   }
  }
  if(dead||condition.length===1)return;let p=condition.map(BigInt);if(linear)p=p.length?gcdZ(p,linear.map(BigInt)):primitiveZ(linear.map(BigInt));
  if(!p.length){generic.push(w.join(''));return;}p=sf(p);if(p.length<2)return;
  const k=p.join();if(!exc.has(k))exc.set(k,{p:p.map(String),words:[]});exc.get(k).words.push(w.join(''));
 }
 const w=[];function go(k){if(w.length===6){inspect(w);return;}for(let i=0;i<Math.min(8,7+k);i++){w.push(i);go(Math.max(k,i-5));w.pop();}}go(0);
 return {id,words,generic,exceptional:[...exc.values()]};
}
module.exports={grade};if(require.main===module)for(let i=0;i<8;i++)console.log(JSON.stringify(grade(i)));
