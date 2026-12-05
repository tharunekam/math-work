// Arc consistency for all 36 compulsory natives. Quotient signed rows only
// by their exact projective subspace and exact set of four local short points.
export function buildNativeArcs(g,pools,globallyShort=[1]) {
 const {n,rep,add,sub}=g,equiv=[[38,85],[119,1310],[314,1260],[423,460],[870,884]],rows=[],groups=Array.from({length:36},()=>new Map()),supportBits=Array(36).fill(0n);
 const byH=new Map(),byLong=new Map(),byShort=new Map(),bySecant=new Map(),byPair=new Map();
 const posting=(index,k,b)=>index.set(k,(index.get(k)||0n)|b),key=(x,y)=>x<y?x*n+y:y*n+x;
 function close(values){const s=new Set(values);for(const[a,b]of equiv)if(s.has(a)||s.has(b)){s.add(a);s.add(b);}return [...s].sort((a,b)=>a-b);}
 function secants(S){const b=new Set();for(let j=1;j<S.length;j++)for(let i=0;i<j;i++){b.add(rep[add(S[j],S[i])]);b.add(rep[sub(S[j],S[i])]);}return b;}
 for(let s=0;s<36;s++)for(const m of pools[s]){
  const shape=m.space.join(',')+'/'+m.short.join(',');if(groups[s].has(shape)){rows[groups[s].get(shape)].signed.push(m.id);continue;}
  const index=rows.length,bit=1n<<BigInt(index),S=close([...globallyShort,...m.short]),sec=secants(S),L=m.cells.filter(o=>o[1]).map(o=>o[0]),H=m.space.slice();
  const viable=!S.some(x=>sec.has(x)||L.includes(x));
  rows.push({s,index,bit,H,L,S,sec,signed:[m.id],viable});groups[s].set(shape,index);if(!viable)continue;
  supportBits[s]|=bit;for(const d of H)posting(byH,d,bit);for(const d of L)posting(byLong,d,bit);for(const d of S)posting(byShort,d,bit);for(const d of sec)posting(bySecant,d,bit);
  for(let j=1;j<H.length;j++)for(let i=0;i<j;i++)posting(byPair,key(H[i],H[j]),bit);
 }
 for(const r of rows){
  let bad=0n;for(const d of r.L)bad|=byH.get(d)||0n;for(const d of r.H)bad|=byLong.get(d)||0n;
  for(const d of r.S){bad|=bySecant.get(d)||0n;bad|=byLong.get(d)||0n;}
  for(const d of r.sec)bad|=byShort.get(d)||0n;for(const d of r.L)bad|=byShort.get(d)||0n;
  for(let j=1;j<r.H.length;j++)for(let i=0;i<j;i++)bad|=byPair.get(key(r.H[i],r.H[j]))||0n;
  r.compatible=~bad;
 }
 return {rows,supportBits,groups,byShort};
}

export function pruneNativeArcs(graph,allowedSigned) {
 const {rows}=graph,sets=allowedSigned.map(s=>new Set(s)),active=Array(36).fill(0n),entered=Array(36).fill(0);
 for(const r of rows){if(!r.viable)continue;const n=r.signed.filter(i=>sets[r.s].has(i)).length;if(n){active[r.s]|=r.bit;entered[r.s]+=n;}}
 const steps=[];for(let iteration=0;iteration<=rows.length;iteration++){
  if(active.some(v=>!v))return {empty:active.findIndex(v=>!v),steps,original_rows:entered};
  const next=active.slice(),byReason=new Map();let removed=0;
  for(const r of rows)if(active[r.s]&r.bit){for(let s=0;s<36;s++)if(s!==r.s&&!(active[s]&r.compatible)){
   next[r.s]&=~r.bit;removed++;const key=r.s*36+s;byReason.set(key,(byReason.get(key)||0)+1);break;
  }}
  steps.push({lost_geometry_count:removed,first_failing_supports:[...byReason].map(([k,n])=>[k/36|0,k%36,n])});
  if(!removed){const keep=Array.from({length:36},()=>[]);for(const r of rows)if(active[r.s]&r.bit)for(const id of r.signed)if(sets[r.s].has(id))keep[r.s].push(id);return {original_rows:entered,steps,keep:keep.map(d=>d.sort((a,b)=>a-b))};}
  for(let s=0;s<36;s++)active[s]=next[s];
 }
 throw Error('finite arc reduction did not terminate');
}
