// Joint signed, geometry, short-cap, and nonvector-fragment restrictions for all 36 original native supports.
export function filterNativeUniverse(g,{flags,mask,first,nativeRows}){const {N,F,add,sub,opp,rep}=g,L=(a,b)=>[a,b,rep[add(a,b)],rep[sub(a,b)]].sort((x,y)=>x-y),key=q=>q[0]*N+q[1],lines=new Map(),affine=new Map(),nativeT=new Map(first),knownShort=[1,...first.filter(x=>!x[1]).map(x=>x[0])];function insert(m,k,a,t,w){if(!m.has(k))m.set(k,new Map());const G=m.get(k);if(!G.has(N*a+t))G.set(N*a+t,w);}
 for(let f=0;f<F;f++){const p=[];for(let x=0;x<N;x++)if(flags[f*N+x]===1)p.push(x);for(let i=2;i<p.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){const [x,y,z]=[p[k],p[j],p[i]],a=rep[sub(x,y)],b=rep[sub(x,z)],c=rep[sub(y,z)],t=add(x,add(y,z));if(a===b)insert(affine,a,a,t,[f,x,y,z]);else{const h=key(L(a,b));for(const d of[a,b,c])insert(lines,h,d,t,[f,x,y,z]);}}}
 const geometryCache=new Map(),buckets=Array.from({length:36},()=>[]),counts={},reasons=[];
 for(const row of nativeRows){const table=new Map(row.cells),S=row.space,sk=S.join(','),{support,id}=row;let why=null;
  for(const[d,t]of row.cells){const j=N*d+t;if((mask[j>>3]>>(j&7))&1){why=['forbidden',d,t];break;}if(nativeT.has(d)&&nativeT.get(d)!==t){why=['different_signed_values',d,t,nativeT.get(d)];break;}}
  if(!why){const shared=S.filter(x=>nativeT.has(x));if(shared.length>1&&shared.length<13)why=['distinct_spaces',shared[0],shared[1]];else if(shared.length&&shared.length<13&&nativeT.get(shared[0])!==0)why=['shared_nonshort',shared[0]];}
  if(!why){const all=[...new Set([...knownShort,...row.short])];for(let i=1;i<all.length&&!why;i++)for(let j=0;j<i;j++){const a=all[i],b=all[j],c=[rep[add(a,b)],rep[sub(a,b)]].find(x=>all.includes(x));if(c){why=['short_cap',a,b,c];break;}}}
  if(!why){let requirements=geometryCache.get(sk);if(!requirements){const ks=new Set();for(let i=1;i<S.length;i++)for(let j=0;j<i;j++)ks.add(key(L(S[i],S[j])));if(ks.size!==13)throw Error('invalid native vector plane');requirements=[];for(const d of S)if(affine.has(d))requirements.push(...affine.get(d));for(const k of ks)if(lines.has(k))requirements.push(...lines.get(k));geometryCache.set(sk,requirements);}
    for(const [a,w]of requirements){const d=(a/N)|0,t=a%N;if(table.get(d)!==t){why=['third_in_nonvector_coset',d,t,...w];break;}}}
  if(why){counts[why[0]]=(counts[why[0]]||0)+1;reasons.push([support,id,why]);}else buckets[support].push(row);
 }
 return{buckets,counts,reasons};}
