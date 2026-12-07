"use strict";
const fs=require("node:fs");
const path=require("node:path");
const [source,originals,candidates,out]=process.argv.slice(2);
function addRecordedHints(source,exceptions,scored,maxBytes){
  const start=source.indexOf("private abbrev rankWord := Bytes.word");
  const end=source.indexOf("private def firstAdmissible",start);
  if(start<0||end<0)throw Error("Missing original rank table");
  const byPriority=[...scored].sort((a,b)=>b[2]-a[2]||b[3]-a[3]||a[0]-b[0]);
  const size=s=>encodeURIComponent(s).replace(/%[0-9a-f]{2}/gi,"_").length;
  function assemble(count){
    const selected=[...exceptions,...byPriority.slice(0,count).map(r=>r.slice(0,2))].sort((a,b)=>a[0]-b[0]);
    const pages=Array(1088).fill(0n);let last=278368;
    for(let i=selected.length-1;i>=0;i--){
      const [index,tag]=selected[i];
      if(index>=last||index<0||tag<0||tag>61)throw Error("Invalid recorded rank");
      const page=Math.floor(index/256);
      pages[page]=(pages[page]<<14n)+BigInt((tag+1)*256+index%256);
      last=index;
    }
    const literals=pages.map(w=>w===0n?"0":"0x"+w.toString(16));
    const lines=[];for(let i=0;i<literals.length;i+=8)lines.push("  "+literals.slice(i,i+8).join(","));
    const helper=`/-- Original cutoff symbols grouped into 256-row pages. Each entry contains
its row offset and the positive encoding of the original Huffman symbol. -/
private def rankPages : Array ℕ := #[\n`+lines.join(",\n")+`]

private def searchRank (word offset : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if hi ≤ lo then 0 else
      let m := (lo+hi)/2
      let entry := (word >>> (14*m)) % 16384
      let key := entry % 256
      if offset=key then entry/256
      else if key<offset then searchRank word offset fuel (m+1) hi
      else searchRank word offset fuel lo m

private def recordedRank (i : ℕ) : ℕ :=
  let word := (rankPages[i/256]?).getD 0
  if word=0 then 0 else searchRank word (i%256) 9 0 (word.log2/14+1)

`;
    return {source:source.slice(0,start)+helper+source.slice(end),pages,selected};
  }
  let lo=0,hi=byPriority.length;const priorSize=size(source);
  while(lo<hi){let mid=Math.ceil((lo+hi)/2);if(size(assemble(mid).source)<=maxBytes)lo=mid;else hi=mid-1;}
  const result=assemble(lo), selected=new Map(result.selected);
  let totalLookups=0,maxLookups=0;
  for(let i=0;i<278368;i++){
    const word=result.pages[Math.floor(i/256)],offset=i%256;
    let n=word===0n?0:Math.floor((word.toString(2).length-1)/14)+1;
    let low=0,high=n,actual=0,steps=0;
    while(low<high){steps++;if(steps>9)throw Error("Unexpected binary-search depth");
      const m=Math.floor((low+high)/2),v=Number((word>>BigInt(14*m))%16384n),key=v%256;
      if(key===offset){actual=Math.floor(v/256);break}
      if(key<offset)low=m+1;else high=m;
    }
    totalLookups+=steps;maxLookups=Math.max(maxLookups,steps);
    if(actual!==(selected.has(i)?selected.get(i)+1:0))throw Error("Wrong original cutoff lookup at "+i);
  }
  const added=byPriority.slice(0,lo);
  const stats={bytes:size(result.source),original_bytes:priorSize,old_recorded:exceptions.length,added_recorded:lo,final_recorded:result.selected.length,all_queried_row_indices:278368,max_binary_probes:maxLookups,total_binary_probes:totalLookups,avoided_rejected_price_reconstructions:added.reduce((a,r)=>a+r[2],0),avoided_rank_budget_tests:added.reduce((a,r)=>a+r[2]+1,0),avoided_sorts_of_initial_candidates:added.reduce((a,r)=>a+r[2]-(r[1]>=3?1:0),0),added_by_degree:{}};
  for(const r of added)stats.added_by_degree[r[2]]=(stats.added_by_degree[r[2]]||0)+1;
  return {source:result.source,stats,added:added.map(r=>r.slice(0,3))};
}
if(require.main===module){
  const result=addRecordedHints(fs.readFileSync(source,"utf8"),JSON.parse(fs.readFileSync(originals,"utf8")).selected,JSON.parse(fs.readFileSync(candidates,"utf8")),524240);
  fs.writeFileSync(out,result.source);
  process.stdout.write(JSON.stringify(result.stats)+"\n");
}
module.exports={addRecordedHints};
