export function verifyNativeProductFrontier(g,original,flags,record,domains,api){
 const width=domains.length,total=domains.reduce((n,s)=>n*s.ids.length,1);
 if(record.cases.length!==total||new Set(record.cases.map(q=>JSON.stringify(q.choices))).size!==total)throw Error('Incomplete product');
 const seed=api.seeds(g,original,5);if(seed.direct)throw Error('Ancestor contradiction before the product');const levels=[seed.hulls];
 for(let k=0;k<5;k++){const z=api.grow(g,levels[k]);if(z.witness)throw Error('Unexpected ancestor obstruction');levels.push(z.refined);if(!z.stats.added_points)break;}
 function sourceAt(i,j){const x=levels[i][j];if(x.source.kind!=='refined')return x;return{P:x.P,base:sourceAt(i-1,x.source.base),operations:x.source.operations.map(q=>q.kind==='glue'?{...q,donor:sourceAt(i-1,q.fragment)}:q)};}
 const fragments=new Map,cases=[];
 for(const row of record.cases){if(row.choices.length!==width)throw Error('Incorrect number of compulsory supports');const models=g.hosts.slice(),D=new Int16Array(g.D);
  for(let i=0;i<width;i++){const [s,h]=row.choices[i];if(s!==domains[i].support||!domains[i].ids.includes(h))throw Error('Unexpected native option');models.push(domains[i].bank.find(q=>q.id===h));}
  if(row.kind==='native geometry'){if(api.geometry(g,models,new Set()))throw Error('Geometry conflict has no independent proof');cases.push({choices:row.choices,kind:row.kind,witness:row.witness});continue;}
  for(const h of models.slice(g.hosts.length))for(const[d,t]of h.cells){if(D[d]>=0&&D[d]!==t)throw Error('Inconsistent native signed table');D[d]=D[g.opp[d]]=t;}
  const gg={...g,D,hosts:models},w=row.witness;
  if(row.kind==='bounded unresolved'){if(!/^[a-f0-9]{64}$/.test(row.physical_sha256))throw Error('missing future physical checksum');cases.push({choices:row.choices,kind:row.kind,physical_sha256:row.physical_sha256});continue;}
  if(row.kind==='inherited capacity'){if(!fragments.has(w.index))fragments.set(w.index,api.verifySource(g,original,sourceAt(levels.length-1,w.index)));
   const initial=fragments.get(w.index);if(initial.length!==w.initial.length||initial.some(x=>!w.initial.includes(x)))throw Error('Incorrect antecedent fragment');
   cases.push({choices:row.choices,kind:row.kind,source:w.index,proof:w,checked_joins:api.capacity(gg,initial,w.joins)});}
  else if(row.kind==='physical contradiction')cases.push({choices:row.choices,kind:row.kind,witness:api.physical(gg,flags,w)});
  else throw Error('Unsupported product conclusion '+row.kind);
 }
 return {condition:record.condition,required_domains:domains.map(q=>[q.support,q.ids]),expected:total,terminals:cases.filter(q=>q.kind!=='bounded unresolved'),remaining:cases.filter(q=>q.kind==='bounded unresolved')};
}
