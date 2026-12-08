'use strict';
const A=require('./low-fresh.js');
const plus=(a,b)=>a.map((v,i)=>v+b[i]),scale=(a,m)=>a.map(v=>v*m),minus=(a,b)=>plus(a,scale(b,-1)),c=n=>[n,0,0,0];
const K=[...[1,4,9].map(c),[0,1,0,0],[0,1,1,0],[2,1,2,0],[6,1,3,0],[0,0,0,1]],U=K.slice(3);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function primitive(e){
 if(e.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe elimination');
 const g=e.reduce((a,b)=>gcd(a,b),0);if(!g)return [0,0,0,0];const k=g*Math.sign(e.slice(1).find(x=>x)||e[0]);return e.map(x=>x/k);
}
function cancel(a,b,i){return primitive(minus(scale(a,b[i]),scale(b,a[i])));}
function chart(eqs){
 const rows=eqs.map(primitive),piv=[];let h=0;
 for(let i=1;i<=3;i++){let j=rows.findIndex((v,k)=>k>=h&&v[i]);if(j<0)continue;
  [rows[h],rows[j]]=[rows[j],rows[h]];
  for(let k=0;k<rows.length;k++)if(k!==h&&rows[k][i])rows[k]=cancel(rows[k],rows[h],i);
  piv.push(i);h++;
 }
 if(rows.slice(h).some(r=>r[0]))return null;
 return rows.slice(0,h);
}
const key=rs=>rs.map(r=>r.join(',')).join('|');
function remainder(e,C){
 for(const b of C){const i=b.findIndex((v,j)=>j>0&&v!==0);if(e[i])e=cancel(e,b,i);}return e;
}
const equal=(a,b,C)=>!remainder(minus(a,b),C).some(Boolean);
function admissible(C){
 for(let i=0;i<8;i++){if(equal(K[i],c(0),C))return false;for(let j=0;j<i;j++)if(equal(K[i],K[j],C))return false;}
 return true;
}
function templates(){
 const rows=[];
 for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let q=0;q<5;q++)for(let d=0;d<5;d++){
  if(a>d||new Set([a,b,q,d]).size<4)continue;const L=[a,b,q,d].map(i=>U[i]);
  const eqs=[minus(plus(L[0],L[2]),plus(scale(L[1],2),c(2))),minus(plus(L[1],L[3]),plus(scale(L[2],2),c(2)))];
  const C=chart(eqs);if(C&&admissible(C))rows.push({id:'h'+[a,b,q,d].join(''),C});
 }
 let n=0;
 for(const v of A.pool().filter(p=>p.e===1&&2n*p.x[0]<3n*p.x[1])){
  if(v.extra.length!==2)throw Error('unexpected low orbit');
  const vals=v.extra.map(z=>z.split('/').map(Number));
  for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j){
   const eqs=[i,j].map((h,k)=>minus(scale(U[h],vals[k][1]),c(vals[k][0]))),C=chart(eqs);
   if(C&&admissible(C))rows.push({id:'l'+n,C});
  }
  n++;
 }
 return rows;
}
function strata(){
 const rows=templates(),seed=rows.find(r=>r.id==='h0123');if(!seed||seed.C.length)throw Error('missing free seed');
 const bank=new Map();
 for(let i=0;i<rows.length;i++){const p=rows[i];if(p.id===seed.id)continue;
  for(let j=0;j<i;j++){const q=rows[j];if(q.id===seed.id||q.id===p.id)continue;
   const C=chart([...p.C,...q.C]);if(C&&admissible(C))bank.set(key(C),C);}
 }
 return [...bank.values()];
}
module.exports={plus,scale,minus,c,K,U,gcd,primitive,chart,key,remainder,equal,admissible,templates,strata};