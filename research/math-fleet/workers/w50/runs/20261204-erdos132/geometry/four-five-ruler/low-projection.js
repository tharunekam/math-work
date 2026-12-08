'use strict';
const R=require('../symmetric-ruler/rational-observers.js'),F=require('./high-projection.js'),{primitiveZ}=require('../six-higher-model-nine-projection.js');
const pins=F.pins.map(p=>R.rational(p)),old=F.old.map(p=>R.rational(p)),known=new Set(old.map(R.key));
function bank(){
 const out=new Map();
 function record(x,h){if(!h[0].length)return;const k=R.key(x)+'|'+R.key(h);if(out.has(k))return;
  const possible=pins.map(p=>R.plus(R.sq(R.sub(x,p)),h)),e=[...new Map(possible.filter(v=>!known.has(R.key(v))).map(v=>[R.key(v),v])).values()];
  if(e.length>2)throw Error('too many fresh labels');out.set(k,{x,h,e,spokes:possible});
 }
 for(let i=0;i<4;i++)for(let j=0;j<i;j++){const p=pins[i],q=pins[j];
  for(const a of old)for(const b of old){const x=R.div(R.plus(R.sub(R.sq(q),R.sq(p)),R.sub(a,b)),R.mul(R.c(2),R.sub(q,p)));record(x,R.sub(a,R.sq(R.sub(x,p))));}
  const x=R.div(R.plus(p,q),R.c(2));for(const p of pins)for(const a of old)record(x,R.sub(a,R.sq(R.sub(x,p))));
 }
 return [...out.values()];
}
function paletteTable(e,budget){
 const sets=new Map([['',[]]]);for(const p of e){for(const a of [...sets.values()]){const b=[...new Set([...p,...a])].sort((x,y)=>x-y);if(b.length<=budget)sets.set(b.join(),b);}}
 return [...sets.values()].map(L=>({L,ids:e.map((x,i)=>x.every(j=>L.includes(j))?i:-1).filter(i=>i>=0)}));
}
function forms(rows){const vs=[...new Map([...old,...rows.flatMap(r=>r.e)].map(z=>[R.key(z),z])).values()],idx=new Map(vs.map((v,i)=>[R.key(v),i])),extra=rows.map(s=>s.e.map(v=>idx.get(R.key(v))));
 return {vs,extra};
}
function projection(){const B=bank(),{vs,extra}=forms(B),a=paletteTable(extra,3),rich=a.filter(q=>q.ids.length>=7),polys=new Map();
 for(let i=0;i<vs.length;i++)for(let j=0;j<i;j++){const p=R.sub(vs[i],vs[j])[0];if(p.length>1){const q=primitiveZ(p);polys.set(q.join(),q);}}
 return {B,vs,extra,palettes:a.length,max:a.reduce((m,q)=>Math.max(m,q.ids.length),0),rich,polys:[...polys.values()]};
}
module.exports={pins,old,bank,forms,paletteTable,projection};