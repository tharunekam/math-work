const fs=require('fs');
const syndromeAudit=function syndromeAudit(data){
 let total=0;return data.map(s=>{const {A,B}=s.best;let vectors=new Set(),tagMap=new Map(),fiber=new Map();const mod=(x,p)=>(x%p+p)%p;
 const tag=(z)=>s.slots.filter((_,j)=>j%2===0).map(({p,s:root},i)=>s.best.values[2*i].indexOf(mod(z[0]+root*z[1],p))).join("");
 const aTags=new Map,bTags=new Map;for(let a of A){let t=tag(a);aTags.set(t,(aTags.get(t)||0)+1)}for(let b of B){let t=tag(b);bTags.set(t,(bTags.get(t)||0)+1)}
 for(let a of A)for(let b of B){let v=[a[0]-b[0],a[1]-b[1]],vk=v.join(","),sy=s.slots.map(({p,s})=>mod(v[0]+s*v[1],p)).join(","),tk=tag(a)+"/"+tag(b);if(tagMap.has(sy)&&tagMap.get(sy)!==tk)throw Error("syndrome collision");tagMap.set(sy,tk);vectors.add(vk);let d=v[0]**2+v[1]**2;if(!fiber.has(d))fiber.set(d,new Set);fiber.get(d).add(vk);total++}
 let lower=aTags.size*B.length+bTags.size*A.length-aTags.size*bTags.size;
 if(vectors.size<lower||tagMap.size!==aTags.size*bTags.size)throw Error("lower bound");
 let maxFiber=Math.max(...[...fiber.values()].map(v=>v.size));
 return {blocks:s.blocks,n:s.n,tags:[aTags.size,bTags.size],vectorCount:vectors.size,lower,maxObservedFiber:maxFiber,palette:fiber.size,syndromes:tagMap.size,physicalRadius:Math.ceil(Math.sqrt(s.best.height)),rationalPeriod:s.P}
 })
};
console.log(JSON.stringify(syndromeAudit(JSON.parse(fs.readFileSync(process.argv[2],'utf8')).results),null,2));
