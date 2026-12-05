export function propagatePublishedImplications(g,physicalCases,shortCases) {
 const D=new Int16Array(g.D),events=[],rules=[];
 for(const q of physicalCases.certificates)if(!q.end)for(const [d,t]of q.newFacts)rules.push([q.d,q.t,d,t,'marked plane']);
 for(const [a,b]of shortCases.short_implications)rules.push([a,0,b,0,'short implication']);
 for(const [t,u]of [[7,32],[33,393],[34,32],[35,112],[46,1788],[54,32],[57,393],[58,112],[59,32],[65,1788],[89,112],[135,112],[336,393],[361,377],[1834,1788],[1996,23]])rules.push([1297,t,g.rep[t],u,'conditional vector host']);
 let changed=true;while(changed){changed=false;for(const [a,t,b,u,source]of rules)if(D[a]===t){const ds=u?[b,g.rep[g.add(b,u)],g.rep[g.sub(b,u)]]:[b];
    for(const d of ds){if(D[d]>=0&&D[d]!==u)return {conflict:[a,t,b,u,d,D[d],source],events};if(D[d]<0){D[d]=D[g.opp[d]]=u;events.push([a,t,d,u,source]);changed=true;}}
 }}
 const holes=new Map,old=new Set;
 for(let d=1;d<g.N;d++)if(g.rep[d]===d&&D[d]>0){
  const t=D[d],axes=[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]].sort((a,b)=>a-b),k=g.N*axes[0]+t;if(old.has(k))continue;old.add(k);
  const h=g.rep[t];if(holes.has(h)&&holes.get(h)!==k)return {conflict:['two long orbits have the same diagonal',h,k,holes.get(h)],events};holes.set(h,k);
  const next=D[h];if(next>=0){if(!next||g.rep[next]===h||axes.includes(g.rep[next]))return {conflict:['wrong successor of a diagonal',h,next,axes],events};
    const u=g.rep[next],s=D[u];if(s>=0&&(!s||!axes.includes(g.rep[s])))return{conflict:['third projective successor misses side',h,u,s,axes],events};}
 }
 return {D,events,published_rules:rules.length,distinct_known_long_orbits:old.size};
}
