'use strict';
function alignedSupports(K,F){
 const ds=K.descriptors(),group=new Map(),generic=new Map(),old=[];
 const key=p=>p.join(','),fund=p=>{p=F.prim(p);return p.length<2?p:F.quo(p,F.gcd(p,p.slice(1).map((x,i)=>BigInt(i+1)*x)));};
 function pos(z){const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,v=z.xy.flat(2),k=v.reduce(gcd,z.d);return (z.d/k)+'|'+z.xy.map(t=>t.map(a=>a.map(c=>c/k).join(',')).join(':')).join(';');}
 for(let j=0;j<7;j++){const v=K.norm(K.K[j]);old.push(fund(v));for(let i=0;i<j;i++)old.push(fund(K.norm(K.sub(K.K[j],K.K[i]))));}
 for(const z of ds){const h=pos(z);if(!z.r.length){if(!generic.has(h))generic.set(h,z.id);continue;}let f=fund(K.norm(z.r));for(const x of old)f=F.without(f,x);if(f.length<2)continue;const k=key(f);if(!group.has(k))group.set(k,new Map());group.get(k).set(h,z.id);}
 const factors=[];for(const k of group.keys()){let f=k.split(',').map(BigInt);for(let i=0;i<factors.length&&f.length>1;i++){const g=factors[i],d=F.gcd(f,g);if(d.length<2)continue;f=F.quo(f,d);if(d.length!==g.length){factors[i]=d;factors.push(F.quo(g,d));}}if(f.length>1)factors.push(f);}
 const entries=[...group].map(([k,v])=>[k.split(',').map(BigInt),v]),atoms=[];
 for(const f of factors){const cand=new Map(generic);for(const [p,mp] of entries)if(F.gcd(p,f).length===f.length)for(const [k,v] of mp)cand.set(k,v);atoms.push({f:key(f),ids:[...cand.values()]});}
 return {generic:[...generic.values()],oldCoincidence:[...new Set(old.filter(p=>p.length>1).map(key))],atoms};
}
module.exports={alignedSupports};
