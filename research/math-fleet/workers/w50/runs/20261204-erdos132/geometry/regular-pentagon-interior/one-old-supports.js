'use strict';
function oneOldAngularSupports(K,F,ker,axes,coprime){
 const fg=(p,q)=>coprime(p,q)?[1n]:F.gcd(p,q),cache=new Map(),groups=new Map(),refs=[];
 function insert(raw,kind,id){
  const ref=refs.length;refs.push({kind,id});for(let p of raw){p=F.prim(p);if(p.length<2)continue;const k=p.join(',');let sf=cache.get(k);if(!sf){sf=F.quo(p,F.gcd(p,p.slice(1).map((c,i)=>BigInt(i+1)*c)));cache.set(k,sf);}if(sf.length<2)continue;const key=sf.join(',');if(!groups.has(key))groups.set(key,{f:sf,ids:new Set()});groups.get(key).ids.add(ref);}
 }
 for(let i=0;i<ker.candidates.length;i++){const v=ker.candidates[i];if(!v.rad.length)throw Error('generic rational outsider');insert([K.norm(v.rad)],'r',i);}
 for(let i=0;i<axes.length;i++)insert(axes[i].raw,'a',i);
 const basis=[];for(const {f:original} of groups.values()){let f=original;for(let i=0;i<basis.length&&f.length>1;i++){const p=basis[i],d=fg(p,f);if(d.length<=1)continue;f=F.quo(f,d);if(d.length!==p.length){basis[i]=d;basis.push(F.quo(p,d));}}if(f.length>1)basis.push(f);}
 const result=[];for(const f of basis){const ids=new Set();for(const g of groups.values())if(g.f.length>=f.length&&fg(g.f,f).length===f.length)for(const j of g.ids)ids.add(j);
 const rational=[],axial=[];let possible=0;for(const j of ids){const v=refs[j];if(v.kind==='r'){rational.push(v.id);possible++;}else{axial.push(v.id);possible+=axes[v.id].pinBranch?1:2;}}
 if(possible>=6)result.push({f:f.join(','),rational,axial});
 }return {polynomials:groups.size,basis:basis.length,large:result};
}
module.exports={oneOldAngularSupports};
