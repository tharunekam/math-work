"use strict";
function summarize(w,tree,bank,goal) {
  const bit=p=>1<<(p%32),left=new Set(Array.from({length:45},(_,j)=>j).filter(j=>Math.floor(w/2**j)%2));
  const forced=p=>{for(let d=1;3*d<=p;d++)if(left.has(p-d)&&left.has(p-2*d)&&left.has(p-3*d))return true;return false;};
  const live=Array.from({length:45},(_,i)=>i+45).filter(p=>!forced(p));
  const xy=sites=>{let l=0,h=0;for(const x of sites){const i=x-45;if(i<32)l|=bit(i);else h|=bit(i);}return [l,h];};
  const [u0,u1]=xy(live),pool=[],byId=new Map();
  for(const key of bank){
    const a=key%90,d=1+Math.floor(key/90),ps=[a,a+d,a+2*d,a+3*d];
    if(ps[3]>=90||ps.some(p=>p<45&&!left.has(p)))continue;
    const physical=ps.filter(p=>p>=45),[l,h]=xy(physical);
    if((u0&l)!==l||(u1&h)!==h)continue;
    const row={key,l,h,sites:physical};pool.push(row);byId.set(key,row);
  }
  const encode=(a,d)=>a+90*(d-1),decode=k=>[k%90,1+Math.floor(k/90)];
  const counts={nodes:0,leaves:0,branches:0,completed:0,seed_count:[],tested:0},usedIds=[];
  function witness(t,ulo,uhi,hlo,hhi,need) {
    counts.nodes++;
    if(!need)return {hint:[0],tree:[0]};
    if(t[0]===3){const key=encode(t[1],t[2]);usedIds.push(key);return {hint:[3,key],tree:t};}
    if(t[0]===2){
      const key=encode(t[1],t[2]),r=byId.get(key);
      if(!r)throw Error("missing original pivot");
      const free=r.sites.filter(p=>p-45<32?!(hlo&bit(p-45)):!(hhi&bit(p-45)));
      if(free.length!==t[3].length)throw Error("inconsistent branch");
      const kids=[];counts.branches++;usedIds.push(key);
      for(let i=0;i<free.length;i++){
        const j=free[i]-45,b=bit(j);
        kids.push(witness(t[3][i],j<32?ulo&~b:ulo,j<32?uhi:uhi&~b,hlo,hhi,need-1));
        if(j<32)hlo|=b;else hhi|=b;
      }
      return {hint:[2,key,kids.map(x=>x.hint)],tree:[2,t[1],t[2],kids.map(x=>x.tree)]};
    }
    if(t[0]!==1)throw Error("invalid positive-budget leaf");
    counts.leaves++;
    const domain=[],byKey=new Map(),degrees=new Uint16Array(45);
    for(const r of pool)if((r.l&ulo)===r.l&&(r.h&uhi)===r.h){
      const l=r.l&~hlo,h=r.h&~hhi;
      if(!l&&!h){counts.completed++;usedIds.push(r.key);return {hint:[3,r.key],tree:[3,...decode(r.key)]};}
      const free=r.sites.map(p=>p-45).filter(j=>j<32?!!(l&bit(j)):!!(h&bit(j)));
      for(const j of free)degrees[j]++;
      const x={key:r.key,l,h,k:free.length,free};domain.push(x);byKey.set(r.key,x);
    }
    for(const r of domain)r.degree=r.free.reduce((v,j)=>v+degrees[j],0);
    domain.sort((a,b)=>a.k-b.k||a.degree-b.degree||a.key-b.key);
    const original=t[1].map(([a,d])=>encode(a,d));
    function fill(hints){
      counts.tested++;
      let lo=0,hi=0;const selection=[];
      for(const id of hints){
        const r=byKey.get(id);if(!r||(lo&r.l)||(hi&r.h))return null;
        selection.push(r.key);lo|=r.l;hi|=r.h;
      }
      for(const r of domain){
        if(selection.length===need)break;if((lo&r.l)||(hi&r.h))continue;
        selection.push(r.key);lo|=r.l;hi|=r.h;
      }
      return selection.length>=need?selection:null;
    }
    let hints=[],matching=fill(hints);
    if(!matching)for(let i=0;i<original.length;i++){
      const h=[original[i]],candidate=fill(h);
      if(candidate){hints=h;matching=candidate;break;}
    }
    if(!matching)for(let i=0;!matching&&i<original.length;i++)for(let j=i+1;j<original.length;j++){
      const h=[original[i],original[j]],candidate=fill(h);
      if(candidate){hints=h;matching=candidate;break;}
    }
    if(!matching){hints=original.slice(0,need);matching=fill(hints);}
    if(!matching)throw Error("original physical matching cannot be recovered");
    counts.seed_count[hints.length]=(counts.seed_count[hints.length]||0)+1;usedIds.push(...hints);
    return {hint:[1,hints],tree:[1,matching.map(decode)]};
  }
  const res=witness(tree,u0,u1,0,0,Math.max(0,live.length-goal));
  return {...res,counts,usedIds,bankSize:pool.length};
}
module.exports={summarize};