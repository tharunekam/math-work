"use strict";
const fs=require("node:fs"),lib=require("./high_horizon.cjs"),{Reader}=require("./47-replay.cjs"),{check}=require("./high47.cjs");
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function checkCutCursors(packet,manifest) {
  let candidates=[];
  const reader=new Reader(packet,null,(s,h)=>(candidates=lib.primeRows(s,h)));
  function restore(p){reader.bit=p.bit;reader.byte=p.byte;reader.index=p.index;reader.next=p.next;}
  let total=0,skips=0;const workloads=[];
  for(const chunk of manifest.chunks){
    const deps=new Map(chunk.deps.map(id=>[manifest.chunks[id].preorder,manifest.chunks[id]]));
    let preorder=chunk.preorder,done=0,scanned=0,positive=0,maxBits=0;
    restore(chunk.begin);
    function visit(st,parentZ,native){
      const dep=deps.get(preorder);
      if(dep){
        if(!eq(st,dep.state)||!eq(native,dep.native_xs)||!eq(parentZ,dep.parentZ)||!eq(reader.position(),dep.begin))throw Error("Misaligned cut "+dep.id);
        restore(dep.end);preorder+=dep.subtree_rows;deps.delete(dep.preorder);++skips;return;
      }
      ++preorder;++done;if(st.c)++positive;
      const w=reader.step(st,parentZ);
      if(!check(st,w))throw Error("Invalid cut-local witness "+preorder);
      if(!w.terminal){scanned+=candidates.length;maxBits=Math.max(maxBits,BigInt(w.H).toString(2).length);}
      for(const child of w.children){
        const nativeChild=st.c?child.X.slice():[child.b,...native.filter(p=>String(p)!==String(child.b)&&child.X.some(x=>String(x)===String(p))).reverse()];
        visit(child,w.z,nativeChild);
      }
    }
    visit(chunk.state,chunk.parentZ,chunk.native_xs);
    if(done!==chunk.own_rows||deps.size||preorder!==chunk.preorder+chunk.subtree_rows||!eq(reader.position(),chunk.end))throw Error("Incomplete chunk "+chunk.id);
    total+=done;workloads.push({id:chunk.id,positive,checked:done,retained_horizon_candidates:scanned,max_horizon_bits:maxBits});
  }
  if(total!==manifest.visited||skips!==manifest.chunk_count-1)throw Error("Global coverage");
  const heavy=workloads.slice().sort((a,b)=>b.retained_horizon_candidates-a.retained_horizon_candidates).slice(0,8);
  const mixed=workloads.filter(x=>x.positive).sort((a,b)=>b.positive-a.positive).slice(0,5);
  const large=workloads.slice().sort((a,b)=>b.max_horizon_bits-a.max_horizon_bits).slice(0,5);
  return {verified_states:total,verified_skips:skips,chunks:workloads.length,heaviest_by_prime_table:heavy,
    most_positive:mixed,largest_arithmetic:large,qualification:"These numerical counts are workload proxies. Lean kernel timings require actual compilation."};
}
module.exports={checkCutCursors};
if(require.main===module){
  const [packet,manifest,receipt]=process.argv.slice(2);
  const result=checkCutCursors(JSON.parse(fs.readFileSync(packet)),JSON.parse(fs.readFileSync(manifest)));
  if(receipt)fs.writeFileSync(receipt,JSON.stringify(result)+"\n");
  console.log(JSON.stringify(result));
}
