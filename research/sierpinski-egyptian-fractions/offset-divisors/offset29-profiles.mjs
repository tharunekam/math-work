export function generate() {
  const q=29, S=[1,2,3,6], mask=6588774n;
  const rows=Array.from({length:q},(_,i)=>i).filter(r=>Boolean(mask>>BigInt(r)&1n));
  function extend(ds,a){return [...new Set(ds.concat(ds.map(d=>a*d%q)))].sort((x,y)=>x-y)}
  function pair(ds,r) {
    for(let i=0;i<S.length;i++)for(let j=0;j<S.length;j++)for(const a of ds)for(const b of ds)
      if((S[i]*a+r*S[j]*b)%q===0)return {a,b,i,j};
  }
  const states=[], ix=new Map();
  function get(ds,r,k){const key=[r,k,...ds].join();if(!ix.has(key)){ix.set(key,states.length);states.push({ds,r,k,steps:[]})}return ix.get(key)}
  get([1],1,0);
  for(let idx=0;idx<states.length;idx++){
    const st=states[idx];
    for(let a=0;a<q;a++){
      const next=extend(st.ds,a), found=pair(next,1);
      if(found){st.steps.push(found);continue}
      if(a!==1&&next.length===st.ds.length)throw Error("unexpected stable obstruction");
      st.steps.push(get(next,st.r*a%q,st.k+(a===1?0:1)));
    }
  }
  const limits=Object.fromEntries(rows.map(r=>[r,0]));
  for(const st of states) {
    if(!rows.includes(st.r))continue;
    st.weighted=pair(st.ds,st.r);
    if(!st.weighted)limits[st.r]=Math.max(limits[st.r],st.k);
  }
  return {q,rows,scales:S,limits,states};
}
export function profiles(){
  const q=29, mask=6588774n, scales=[1,2,3,6];
  const fail=(ds,r)=>{const s=new Set(ds.flatMap(d=>scales.map(a=>a*d%q)));return [...s].every(d=>!s.has(q-d)&&!s.has(q-r*d%q))};
  const result=[],levels=[];
  function walk(rs,ds,r,start){
    levels[rs.length]=(levels[rs.length]??0)+1;
    if((mask>>BigInt(r)&1n)&&fail(ds,r))result.push({row:r,residues:rs});
    for(let a=start;a<q;a++){
      const nd=[...new Set(ds.concat(ds.map(v=>v*a%q)))].sort((x,y)=>x-y);
      if(!fail(nd,1))continue;
      if(nd.length===ds.length)throw Error("unbounded nonidentity cycle");
      walk([...rs,a],nd,r*a%q,a);
    }
  }
  walk([],[1],1,2);
  return {levels,profiles:result};
}
if(typeof process!=="undefined"&&import.meta.url.endsWith(process.argv[1])) {
  const c=generate(),r=profiles();
  console.log(JSON.stringify({modulus:29,scales:c.scales,rows:c.rows,row_caps:c.limits,
    reachable_states:c.states.length,transitions:c.states.length*29,
    accepted_transitions:c.states.flatMap(s=>s.steps).filter(t=>typeof t==="number").length,
    hereditary_multisets_by_size:r.levels,exceptional_profiles:r.profiles},null,2));
}
