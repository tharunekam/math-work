import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
function verify(data,rep,later) {
  const need=(x,s)=>{if(!x)throw Error(s)};
  const E=rep.registered_edges;
  function orientations(mask,edges) {
    const ns=Array.from({length:16},()=>[]);
    for(const [u,v] of edges) if((mask>>u&1)&&(mask>>v&1)){ns[u].push(v);ns[v].push(u)}
    const order=Array.from({length:16},(_,i)=>i).filter(i=>mask>>i&1),c=Array(16).fill(-1);
    let colorings=0,cyclic=0;
    function assign(t) {
      if(t<order.length){
        const u=order[t];
        for(let k=0;k<3;k++) if(ns[u].every(v=>c[v]!==k)){c[u]=k;assign(t+1);c[u]=-1}
        return;
      }
      colorings++;
      const seen=Array(16).fill(0);
      function cycle(u) {
        if(seen[u]) return seen[u]===1;
        seen[u]=1;
        for(const v of ns[u]) if((c[u]+1)%3===c[v]&&cycle(v))return true;
        seen[u]=2;
        return false;
      }
      if(order.some(cycle))cyclic++;
    }
    assign(0);
    return {colorings,cyclic};
  }
  const ok=new Uint8Array(65536),excluded=new Uint8Array(65536);
  for(const {mask,map} of data.positive_maxima){
    for(let i=0;i<16;i++) need((mask>>i&1)?(Number.isInteger(map[i])&&map[i]>=0&&map[i]<50):map[i]===-1,"map vertex");
    for(const [u,v] of E) if((mask>>u&1)&&(mask>>v&1)){
      const gap=Math.abs(map[u]-map[v]);need(17<=gap&&gap<=33,"edge gap");
    }
    for(let s=mask;s;s=(s-1)&mask)ok[s]=1;
  }
  let proper=0;
  for(const mask of data.negative_minima) {
    const z=orientations(mask,E);
    need(z.colorings===z.cyclic,"acyclic cyclic-order coloring");
    proper+=z.colorings;
    const free=65535^mask;
    for(let s=free;;s=(s-1)&free){excluded[mask|s]=1;if(!s)break}
  }
  const other=new Set(later.residual);
  let yes=0,no=0,eligible=0,extra=0;
  for(let m=1;m<65536;m++){
    need(ok[m]+excluded[m]===1,"overlap or missing support");
    if(ok[m]){yes++; if([[8,9],[11,12],[9,14],[12,15]].every(([i,j])=>!!(m&(1<<i|1<<j))))eligible++;need(!other.has(m),"older theorem escaped later certificate")}
    else {no++;if(!other.has(m))extra++}
  }
  for(const m of data.negative_minima)for(let i=0;i<16;i++)if(m>>i&1)need(ok[m^(1<<i)],"not minimal");
  for(const {mask} of data.positive_maxima)for(let i=0;i<16;i++)if(!(mask>>i&1))need(excluded[mask|(1<<i)],"not maximal");
  const representatives=rep.templates.map(g=>({representative:g.representative,...orientations(1023,g.edges)}));
  for(const r of representatives)need(r.colorings===r.cyclic,"unexpected representative");
  return {positive_maps:data.positive_maxima.length,minimal_obstructions:data.negative_minima.length,obstruction_proper_colorings:proper,andrasfai_supports:yes,no_andrasfai_target:no,positive_pair_eligible_andrasfai:eligible,additional_vega_deletion_supports:extra,remaining_after_both:other.size,representatives};
}
const result=verify(read('./andrasfai-certificate.json'),read('./both-representatives.json'),read('./original-support-deletions.json'));
assert.deepEqual(result,read('./andrasfai-replay.json'));
console.log(JSON.stringify(result));
