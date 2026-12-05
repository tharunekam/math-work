"use strict";
const fs=require("node:fs"),{Reader}=require("./47-replay.cjs");
const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
function globalCuts(reader,limit=1050){
  if(!Number.isSafeInteger(limit)||limit<64)throw Error("Invalid chunk capacity");
  let visited=0,positive=0;const chunks=[];
  function save(p){
    const id=chunks.length;
    if(p.deps.some(d=>d>=id))throw Error("Cut ordering");
    chunks.push({id,...p.root,local_rows:p.local,own_rows:p.local-p.deps.length,deps:p.deps});
    return id;
  }
  function visit(state,parentZ,native){
    const preorder=visited++,begin=reader.position(),witness=reader.step(state,parentZ);
    if(state.c>0)++positive;
    const parts=[];
    for(const child of witness.children){
      let childNative;
      if(state.c>0)childNative=child.X.slice();
      else {
        const retained=new Set(child.X.map(String));
        childNative=[child.b,...native.filter(x=>String(x)!==String(child.b)&&retained.has(String(x))).reverse()];
      }
      if(childNative.length!==child.X.length||new Set(childNative.map(String)).size!==child.X.length)throw Error("Lost a native factor");
      parts.push(visit(child,witness.z,childNative));
    }
    const root={preorder,state,native_xs:native,parentZ,begin,end:reader.position(),subtree_rows:visited-preorder};
    let local=1+parts.reduce((sum,p)=>sum+p.local,0);
    const cut=new Set();
    if(local>limit){
      const largest=parts.map((p,i)=>[p.local,i]).sort((a,b)=>b[0]-a[0]||a[1]-b[1]);
      for(const [size,index] of largest){
        if(local<=limit)break;
        if(size>1){cut.add(index);local-=size-1;}
      }
    }
    if(local>limit)throw Error("Fanout above local capacity");
    const deps=[];
    parts.forEach((p,i)=>{if(cut.has(i))deps.push(save(p));else deps.push(...p.deps);});
    return {root,local,deps};
  }
  const root=save(visit(start,null,start.X.slice()));
  if(visited!==369516||chunks.reduce((s,c)=>s+c.own_rows,0)!==visited)throw Error("Incomplete partition");
  const parents=Array(chunks.length).fill(0);for(const c of chunks)for(const d of c.deps)++parents[d];
  if(parents.some((p,i)=>p!==(i===root?0:1)))throw Error("Non-tree cuts");
  const sizes=chunks.map(c=>c.local_rows).sort((a,b)=>a-b);
  return {format:"W114-47-GLOBAL-1",root,limit,visited,positive,chunk_count:chunks.length,
    sizes:{min:sizes[0],median:sizes[Math.floor(sizes.length/2)],max:sizes.at(-1),mean:sizes.reduce((s,k)=>s+k,0)/sizes.length},
    final_cursor:reader.position(),chunks};
}
module.exports={globalCuts};
if(require.main===module){
  const [policy,output,lim]=process.argv.slice(2),packet=JSON.parse(fs.readFileSync(policy,"utf8"));
  const m=globalCuts(new Reader(packet),Number(lim||1050));
  fs.writeFileSync(output,JSON.stringify(m)+"\n");
  console.log(JSON.stringify({rows:m.visited,chunks:m.chunk_count,root:m.root,sizes:m.sizes,file_bytes:fs.statSync(output).size}));
}
