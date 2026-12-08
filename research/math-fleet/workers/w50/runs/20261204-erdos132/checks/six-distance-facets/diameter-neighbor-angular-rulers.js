'use strict';
function angularRulers(q){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function prim(x){const d=x.reduce(gcd,0);return d?x.map(a=>a/d):x;}
 function insert(B,v){
  const b=B.slice();v=prim(v);
  for(const p of b){const j=p.findIndex(Boolean);if(v[j])v=prim(v.map((x,k)=>x*p[j]-v[j]*p[k]));}
  if(!v.some(Boolean))return b;
  if(v.every(a=>a>=0)||v.every(a=>a<=0))return null;
  const h=v.findIndex(Boolean);if(v[h]<0)v=v.map(a=>-a);
  for(let i=0;i<b.length;i++){const p=b[i];if(p[h])b[i]=prim(p.map((x,k)=>x*v[h]-p[h]*v[k]));}
  if(b.some(p=>p.every(x=>x>=0)||p.every(x=>x<=0)))return null;
  b.push(v);b.sort((p,r)=>p.findIndex(Boolean)-r.findIndex(Boolean));
  if(b.some(p=>p.some(x=>!Number.isSafeInteger(x))))throw Error('unsafe');
  return b;
 }
 let nodes=0,forced=0,flex=0;const answers=new Set();
 for(let miss=1;miss<q;miss++){
  const labs=Array.from({length:q+1},(_,j)=>j).filter(j=>j!==miss);
  function close(B){
   const piv=B.map(p=>p.findIndex(Boolean)),free=Array.from({length:q},(_,i)=>i).find(i=>!piv.includes(i));
   const vals=Array(q).fill(0);let mul=1;for(let j=0;j<B.length;j++){const h=piv[j],r=B[j];mul=mul/gcd(mul,r[h])*r[h];}vals[free]=mul;
   for(let j=0;j<B.length;j++){const h=piv[j],p=B[j];vals[h]=-p[free]*mul/p[h];}
   if(!vals.every(x=>Number.isSafeInteger(x)&&x>0))return;
   const gaps=prim(vals),D=[0];for(const g of gaps)D.push(D.at(-1)+g);
   const s=labs.map(i=>D[i]),d=new Set();for(let j=0;j<q;j++)for(let i=0;i<j;i++)d.add(s[j]-s[i]);
   if(d.size===q&&[...d].every(v=>D.includes(v)))answers.add(s.join(','));
  }
  function go(i,j,last,B,used){
   nodes++;
   if(B.length===q-1){forced++;close(B);return;}
   if(j===q){if(i===q-2){if(used)flex++;return;}go(i+1,i+2,0,B,used);return;}
   const top=q-1-(q-1-j);
   for(let t=last+1;t<=top;t++){
    const row=Array.from({length:q},(_,h)=>Number(h<labs[j])-Number(h<labs[i])-Number(h<t));
    const C=insert(B,row);if(C)go(i,j+1,t,C,used||t===miss);
   }
  }
  go(1,2,0,[],false);
 }
 if(flex)throw Error('positive-dimensional surviving equality class '+q+' '+flex);
 return {q,nodes,forced,shapes:[...answers].sort()};
}
console.log(JSON.stringify([5,6,7,8,9,10].map(angularRulers),null,2));
