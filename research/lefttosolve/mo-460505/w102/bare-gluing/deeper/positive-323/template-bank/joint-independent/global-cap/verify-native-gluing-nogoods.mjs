// Independent forward and inverted-index replay of signed implication and forbidden-conjunction closure.
export function conditionedNativeNogoods(g,rows,mask,clauses,edges) {
 const N=g.N,orb=(d,t)=>t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d],norm=(d,t)=>Math.min(...orb(d,t))*N+t,has=(k)=>!!(mask[k>>3]&(1<<(k&7))),known=k=>{const t=k%N,arm=orb(k/N|0,t);if(arm.some(d=>g.D[d]>=0&&g.D[d]!==t))return -1;return arm.some(d=>g.D[d]===t)?1:0;};
 const outgoing=new Map;for(const[x,Y]of edges){const k=norm(x/N|0,x%N);if(!outgoing.has(k))outgoing.set(k,new Set);for(const y of Y)outgoing.get(k).add(norm(y/N|0,y%N));}const oldAxioms=[...outgoing.keys()].filter(k=>known(k)===1),by=new Map(),cc=[];let absorbed=0;
 for(const [i,cl]of clauses.entries()){if(cl.some(x=>has(x)||known(x)===-1)){absorbed++;continue;}const c=cl.filter(k=>known(k)!==1);if(!c.length)throw Error('bare original signs already violate a clause');const x={id:i,c};cc.push(x);for(const k of c){if(!by.has(k))by.set(k,[]);by.get(k).push(x);}}
 const rejected=[],near=[],edgeActivated=[],seen=new Map;
 for(const lane of rows)for(const h of lane){
  const start=[...new Set([...oldAxioms,...h.cells.map(([d,t])=>norm(d,t))])],truth=new Set(start),via=new Map;for(const k of truth)for(const y of outgoing.get(k)||[])if(!truth.has(y)){truth.add(y);via.set(y,k);}
  const touched=new Set;for(const k of truth)for(const ck of by.get(k)||[])touched.add(ck);
  const omit=new Map;for(const p of touched){const missing=p.c.filter(x=>!truth.has(x));if(!missing.length){rejected.push([h.support,h.id,p.id,p.c.map(k=>[k,via.get(k)??null])]);break;}if(missing.length===1&&!omit.has(missing[0]))omit.set(missing[0],p.id);}
  if(omit.size)near.push([h.support,h.id,[...omit].sort((a,b)=>a[0]-b[0])]);if(via.size)edgeActivated.push([h.support,h.id,[...via]]);
 }return{clauses_previously_redundant:absorbed,retained_clauses:cc.length,violations:rejected,near,edgeActivated};
}

export function invertedNativeClauseAudit(g,rosters,mask,clauses,edges) {
 const N=g.N,canonical=(d,t)=>N*(t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d)+t,canonicalKey=k=>canonical(k/N|0,k%N),has=k=>!!(mask[k>>3]&(1<<(k&7))),E=new Map,P=new Map,add=(k,row)=>{if(!P.has(k))P.set(k,new Set);P.get(k).add(row);};
 function classify(k){const d=k/N|0,t=k%N;const a=t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d];return a.some(x=>g.D[x]>=0&&g.D[x]!==t)?-1:a.some(x=>g.D[x]===t)?1:0;}
 for(const [raw,list]of edges){const k=canonicalKey(raw);if(!E.has(k))E.set(k,[]);E.get(k).push(...list.map(canonicalKey));}
 const fixedKeys=[...E.keys()].filter(k=>classify(k)===1),all=new Set;for(const lane of rosters)for(const h of lane){const code=10000*h.support+h.id;all.add(code);const todo=[...new Set([...h.cells.map(([d,t])=>canonical(d,t)),...fixedKeys])],done=new Set;while(todo.length){const k=todo.pop();if(done.has(k))continue;done.add(k);if(E.has(k))todo.push(...E.get(k));add(k,code);}}
 const near=new Set,invalid=new Set;function intersect(keys){if(!keys.length)return all;const postings=keys.map(k=>P.get(k)||new Set).sort((a,b)=>a.size-b.size);return [...postings[0]].filter(i=>postings.slice(1).every(p=>p.has(i)));}
 for(const cl of clauses){if(cl.some(k=>has(k)||classify(k)<0))continue;const k=cl.filter(v=>classify(v)===0);for(const row of intersect(k))invalid.add(row);
  for(let j=0;j<k.length;j++){const x=k[j];for(const row of intersect(k.filter((_,i)=>i!==j)))if(!P.get(x)?.has(row))near.add(row+','+x);}}
 return{direct:[...invalid].sort((a,b)=>a-b),near};
}
