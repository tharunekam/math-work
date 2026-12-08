"use strict";
function makeIndex(pairs,rank) {
  const buckets = new Map();
  const pop = n => { let k=0; while(n){ n &= n-1; k++; } return k; };
  for (const [core,proof] of pairs) {
    const mask=core%32768, suffix=Math.floor(core/32768), size=pop(mask)+pop(suffix);
    if(size>rank)continue;
    if(!buckets.has(mask))buckets.set(mask,[]);
    buckets.get(mask).push({core,suffix,size,cost:proof.length});
  }
  for(const arr of buckets.values())arr.sort((a,b)=>a.cost-b.cost||a.core-b.core);
  return word=>{
    const low=word%32768, high=Math.floor(word/32768);
    let sub=low;
    for(;;) {
      const xs=buckets.get(sub);
      if(xs)for(const c of xs)if((c.suffix&high)===c.suffix)return c;
      if(sub===0)break;
      sub=(sub-1)&low;
    }
    return null;
  };
}
function auditOverlap(rank,cores,enumerate,sha) {
  const index=makeIndex(cores,rank),cap=Array.from({length:46},(_,i)=>i);
  const digest=sha(),sizes={},perCore=new Map(),firstMatches=[],firstMisses=[];
  let known=0,uncovered=0;
  const scan=enumerate(45,rank,cap,w=>{
    const c=index(w);
    if(c){
      if((Math.floor(w/32768)&Math.floor(c.core/32768))!==Math.floor(c.core/32768)||
         ((w%32768)&(c.core%32768))!==c.core%32768)throw Error("invalid inherited occupancy");
      known++;sizes[c.size]=(sizes[c.size]||0)+1;
      perCore.set(c.core,(perCore.get(c.core)||0)+1);
      if(firstMatches.length<8)firstMatches.push([w,c.core]);
    }else {uncovered++;if(firstMisses.length<8)firstMisses.push(w);}
    digest.update(w+" "+(c?c.core:0)+"\n");
  });
  if(known+uncovered!==scan.count)throw Error("rank census mismatch");
  return {rank,consequence:"physical opposite occupancy at most 17 wherever a recorded core is contained",
    scan,covered:known,uncovered,counts_by_core_rank:sizes,used_core_count:perCore.size,
    largest_support:[...perCore.entries()].sort((a,b)=>b[1]-a[1]).slice(0,16),
    normalized_assignment_sha256:digest.hex(),first_matches:firstMatches,first_uncovered:firstMisses};
}
module.exports={makeIndex,auditOverlap};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const [coreDir,rank,out]=process.argv.slice(2);
  const pages=fs.readdirSync(coreDir).filter(f=>/^page-\d+\.jsonl$/.test(f)).sort();
  const seen=pages.flatMap(f=>fs.readFileSync(path.join(coreDir,f),"utf8").trim().split("\n").map(JSON.parse));
  if(seen.length!==2170||new Set(seen.map(x=>x[0])).size!==2170)throw Error("incomplete core archive");
  const r=auditOverlap(Number(rank),seen,require("../../../enumerate-free-halves.cjs").fastEnumerateHalf,require("../sha256-ascii.cjs").sha256Ascii);
  fs.writeFileSync(out,JSON.stringify(r,null,2)+"\n");console.log(JSON.stringify(r));
}