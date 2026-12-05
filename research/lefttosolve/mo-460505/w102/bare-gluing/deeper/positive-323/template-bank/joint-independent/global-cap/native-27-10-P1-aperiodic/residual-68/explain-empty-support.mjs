export function explainEmptyNativeSupport(g,beforeMask,afterMask,physical,evidence,candidates,api) {
 const {N,rep,add,sub}=g,has=(M,d,t)=>!!(M[(d*N+t)>>3]&(1<<((d*N+t)&7))),index=new Map(evidence.map(e=>[N*e[5]+e[4],e])),needed=new Map,oldNonshort=new Set,currentNonshort=new Set;
 for(let d=1;d<N;d++)if(d===rep[d]){if(!has(beforeMask,d,0))oldNonshort.add(d);if(!has(afterMask,d,0))currentNonshort.add(d);}
 function explain(d,t){const arms=t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d],prior=arms.find(q=>!has(beforeMask,q,t));if(prior!==undefined)return {source:'earlier signed mask or fixed host',arm:prior,total:t};
  const e=index.get(N*Math.min(...arms)+t);if(!e)throw Error('missing signed obstruction');
  const[f,a,b,z]=e;if(physical[N*f+a]!==1||physical[N*f+b]!==1||physical[N*f+z]!==2||add(add(a,b),z)!==t||!arms.includes(rep[sub(a,b)]))throw Error('unsupported signed contradiction');
  if(!needed.has(f))needed.set(f,new Set);for(const x of[a,b,z])needed.get(f).add(x);return {source:'physical pair and exterior point',fragment:f,positive:[a,b],negative:z,arm:d,total:t};
 }
 const cases=[];
 for(const h of candidates){
  const old=api.explainGeometry(g,g.hosts,h,oldNonshort);
  if(old){if(api.geometry(g,[...g.hosts,h],oldNonshort))throw Error('native geometry validators disagree');cases.push({id:h.id,reason:'prior native geometry',proof:old});continue;}
  const bad=h.cells.find(([d,t])=>!has(afterMask,d,t));if(bad){cases.push({id:h.id,reason:'incompatible prescribed signed sum',proof:explain(...bad)});continue;}
  const now=api.explainGeometry(g,g.hosts,h,currentNonshort);if(!now||now.kind!=='required short is forbidden'||api.geometry(g,[...g.hosts,h],currentNonshort))throw Error('a native host survived the allegedly empty domain');cases.push({id:h.id,reason:'equivalent short is excluded',proof:explain(now.axis,0)});
 }
 return {cases,needed:[...needed].map(([f,S])=>[f,[...S].sort((a,b)=>a-b)])};
}