"use strict";
const assert=require('node:assert/strict'),path=require('node:path');
const root=process.argv[2]?path.resolve(process.argv[2]):__dirname;
const {gram}=require(path.join(root,'primitive-gram53')), {context}=require(path.join(root,'past-gram'));
function* perms(a,k=0){if(k===a.length){yield a;return;}for(let j=k;j<a.length;j++){[a[k],a[j]]=[a[j],a[k]];yield*perms(a,k+1);[a[k],a[j]]=[a[j],a[k]];}}
const result=[];
for(let n=4;n<=9;n++){
 const m=n-1,g=gram(n),contexts=new Map();let checked=0,strict=0,ids=0,maxdrop=0;
 for(const a of perms(Array.from({length:m},(_,i)=>i+1))){
  const f=[0,...a],L=f.reduce((t,j,i)=>t+(j-i)**2,0);if(L===0||L>82)continue;
  if(!contexts.has(L))contexts.set(L,context(n,L,g));const pg=contexts.get(L);
  let radius=0;while((radius+1)*(radius+2)<=L)radius++;let E=0,sum=0,delta=0,older=0,drop=0,exact=0;
  const used=new Set(),P=[0];
  for(let d=1;d<=m;d++){
   used.add(f[d]);E+=(f[d]-d)**2;delta+=f[d]-d;P.push(delta);
   let mask=0;for(let j=Math.max(1,d+1-radius);j<=Math.min(m,d+radius);j++)if(used.has(j))mask|=1<<(j-d-1+radius);
   const key=mask*(L+1)+E,ds=[...used].reduce((t,j)=>t+j*j,0)-d*(d+1)*(2*d+1)/6;
   assert(2*sum===E+2*d*delta-ds&&pg.primitive(d,mask)===delta);ids++;
   const reduction=pg.correct(d,key,delta),trueSlack=d===m?0:2*delta*P.slice(1,d).reduce((t,v,i)=>t+v*pg.prices[d][i+1],0);
   assert(reduction>=0&&reduction<=trueSlack);drop+=reduction;sum+=delta;
   if(d<m){older+=g.diagTwice[d]*delta*delta+L*g.off[d]*delta;
    for(let e=1;e<=d;e++)exact+=(e===d?2:4)*g.gram[d][e]*delta*P[e];}
  }
  assert(2*sum===L&&exact<=older-drop&&older-drop<=older);if(drop>0)strict++;maxdrop=Math.max(maxdrop,drop);checked++;
 }
 result.push({n,checked,strict,maxdrop,ids});
}
console.log(JSON.stringify(result));
