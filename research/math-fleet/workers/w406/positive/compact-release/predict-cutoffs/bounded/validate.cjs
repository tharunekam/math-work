"use strict";
function verifyOf(source,plan,ranks) {
 const region=source.slice(source.lastIndexOf('namespace MathFleet.W114.Branch47Upper'));
 const regex=/^private def a(\d+) := ([CM]) 0x([0-9a-f]+) \[([^\]]*)\](?: \[([^\]]*)\])?$/gm, ft=region.match(/private def factors : Array ℕ := #\[([\d,]+)\]/)[1].split(',');
 if(ft.join()!==plan.factors.join())throw Error('factor dictionary mismatch');
 const lookup=new Map(ranks.selected);let count=0,positive=0,represented=0;
 for(const m of region.matchAll(regex)){
  const i=Number(m[1]),r=plan.cuts[i];let hex=BigInt('0x'+m[3]);
  const nat=()=>{let o=0n,t=1n;for(let k=0;k<32;k++){const b=hex%256n;hex/=256n;o+=t*(b%128n);if(b<128n)return o;t*=128n}throw Error('Invalid ULEB128');};
  const l=Number(nat()),c=Number(nat()),e=nat(),k=Number(nat()),xs=Array.from({length:k},()=>ft[Number(nat())]);
  const prior=nat(),offset=Number(nat()),index=Number(nat()),nx=Number(nat()),dO=Number(nat()),dI=Number(nat()),dn=Number(nat());
  const at=(n,d)=>d===0?-1:n+d-1;
  const incoming=[offset,index,at(index,nx)],outgoing=[offset+dO,index+dI,at(index+dI,dn)];
  const ref=s=>s?s.split(',').map(n=>Number(n.slice(1))):[],z=ref(m[4]),p=ref(m[5]);
  if(i!==count++||l!==r.level||c!==r.c||String(1n<<e)!==r.D||xs.join()!==r.xs.join()||
    xs.map(BigInt).reduce((a,v)=>a>v?a:v,0n)!==BigInt(r.b)||hex||prior!==BigInt(lookup.get(r.before[2])===2?r.prior:0)||
    incoming.join()!==r.before.slice(1).join()||outgoing.join()!==r.after.slice(1).join()||(c?'M':'C')!==m[2]||
    z.join()!==r.deps.filter(j=>!plan.cuts[j].c).join()||p.join()!==r.deps.filter(j=>plan.cuts[j].c).join()||r.deps.some(j=>j>=i))throw Error('Invalid decoded cut '+i);
  if(c)positive++;represented+=r.size;
 }
 if(count!==plan.cuts.length||represented!==369516||!source.includes('have h := a'+(count-1)+'.proof')||/\b(sorry|admit|axiom|native_decide)\b/.test(source))throw Error('Invalid complete target');
 return {decisions:count,positive_decisions:positive,zero_decisions:count-positive,mixed_states:represented,priced_rows:plan.priced,local_bound:plan.bound,max_local_states:plan.max,mixed_edges:plan.edges,boundary_order_verified:count,source_bytes:unescape(encodeURIComponent(source)).length};
}
module.exports={verifyOf};
