// Two translates of forced, nonvector 27-point planes sharing a noncollinear
// triple are equal. For each orbit of unordered triples, pin all three choices
// of origin that attain its minimal ordered pair of difference vectors.
export function translatedTripleEdges(g,inside,possible) {
 const {n,add,sub,rep}=g,classes=new Map(),edges=new Map(),counts={physical_triples:0,noncollinear:0,canonical_occurrences:0,shared_orbits:0,redundant_origin_identities:0};
 const bit=(d,t)=>{const k=n*d+t;return (possible[k>>3]>>(k&7))&1;};
 for(let f=0;f<inside.length;f++){const L=inside[f];for(let i=2;i<L.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  const a=L[i],b=L[j],c=L[k],t=add(a,add(b,c));counts.physical_triples++;
  if(bit(rep[sub(a,b)],t)&&bit(rep[sub(a,c)],t)&&bit(rep[sub(b,c)],t))continue;
  counts.noncollinear++;const anchors=[a,b,c];const keys=[];
  for(let u=0;u<3;u++){const x=sub(anchors[(u+1)%3],anchors[u]),y=sub(anchors[(u+2)%3],anchors[u]);keys.push(n*Math.min(x,y)+Math.max(x,y));}
  const key=Math.min(...keys);
  for(let u=0;u<3;u++)if(keys[u]===key){const tag=f*n+anchors[u];if(!classes.has(key))classes.set(key,[tag]);else classes.get(key).push(tag);counts.canonical_occurrences++;}
 }}
 for(const [signature,occ]of classes){if(occ.length<2)continue;counts.shared_orbits++;const first=occ[0],f=first/n|0,a=first%n;
  for(let i=1;i<occ.length;i++){const next=occ[i],h=next/n|0,b=next%n;let u=f,v=h,shift=sub(b,a);
   if(u>v){[u,v]=[v,u];shift=g.opp[shift];}if(u===v){shift=rep[shift];if(!shift)continue;}
   const id=(u*3481+v)*n+shift;
   if(!edges.has(id))edges.set(id,{from:u,to:v,shift,signature,anchor_from:u===f?a:b,anchor_to:u===f?b:a});else counts.redundant_origin_identities++;
  }}
 return {edges:[...edges.values()],counts};
}

export function applyTranslatedIdentities(g,inside,physical,edges) {
 const {n,sub,add,opp}=g,F=inside.length,graph=Array.from({length:F},()=>[]),which=new Int32Array(F).fill(-1),shift=new Int16Array(F);
 for(const e of edges){graph[e.from].push([e.to,e.shift]);graph[e.to].push([e.from,opp[e.shift]]);}
 const out={},changed=[],components=[];let periods=0;
 for(let seed=0;seed<F;seed++)if(which[seed]===-1){
  const q=[seed],pids=new Set([0]);which[seed]=seed;for(let i=0;i<q.length;i++){const f=q[i];for(const [h,s]of graph[f]){
   const delta=add(shift[f],s);if(which[h]===-1){which[h]=seed;shift[h]=delta;q.push(h);}
   else{if(which[h]!==seed)throw Error('graph corruption');pids.add(sub(delta,shift[h]));}
  }}
  let period=0;for(const v of pids)if(v){if(!period)period=v;else if(v!==period&&v!==opp[period])return {conflict:{kind:'two independent periods of nonvector plane',seed,component:q,periods:[period,v]}};}
  if(period)periods++;if(!period&&q.length===1)continue;
  const stable=period?[0,period,opp[period]]:[0],inCommon=new Map(),outCommon=new Map();
  for(const f of q){const offset=f*n;for(let x=0;x<n;x++){const flag=physical[offset+x];if(!flag)continue;const base=sub(x,shift[f]);for(const s of stable){const p=add(base,s);if(flag===1){if(outCommon.has(p))return {conflict:{kind:'translated positive equals an exterior point',seed,point:p,positive:[f,x,s],exterior:outCommon.get(p)}};if(!inCommon.has(p))inCommon.set(p,[f,x,s]);}else{if(inCommon.has(p))return {conflict:{kind:'translated positive equals an exterior point',seed,point:p,positive:inCommon.get(p),exterior:[f,x,s]}};if(!outCommon.has(p))outCommon.set(p,[f,x,s]);}}}}
  if(inCommon.size>27)return {conflict:{kind:'capacity of merged translated nonvector planes',seed,component:q,points:[...inCommon.keys()]}};
  components.push([q.length,period,inCommon.size,outCommon.size]);
  for(const f of q){for(const [values,flag]of [[inCommon,1],[outCommon,2]])for(const p of values.keys()){const x=add(p,shift[f]),k=f*n+x;if(!physical[k]){physical[k]=flag;changed.push([f,x,flag]);}}}
 }
 return {components,changed,periods};
}
