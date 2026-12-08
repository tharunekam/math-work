"use strict";
const {fastEnumerateHalf}=require("../../enumerate-free-halves.cjs");
const {makeOmissionSearch}=require("../omission-search.cjs");
const {checkFirstOmission}=require("../first-omission.cjs");
const {encodeTree,decodeTree}=require("../packed-tree.cjs");
const {verifyOmissionTree}=require("../verify-omissions.cjs");

/** Use the tautological cap n on n left sites. The 15-site table inside the
 * enumerator is computed by splitting all four deletions from a present AP.
 * The right-side proof uses all 45 physical sites and no interval capacity.
 */
function runPart(rank,goal,group) {
  const bounds=Array.from({length:46},(_,i)=>i);
  const solver=makeOmissionSearch(),outer={a:0,n:0,cap:0};
  const result={part:group.part,rank,goal,words:0,nodes:0,physical_progressions:0,
    physical_sites:0,worst_nodes:0,max_depth:0,one_node:0,states:0};
  const pages=[],traversals=[];
  let page="";
  for(const prefix of group.prefixes){
    const t=fastEnumerateHalf(45,rank,bounds,word=>{
      const r=checkFirstOmission(solver.geometry(word),[0,0],0,goal);
      if(!r.tree)throw Error("physical counterexample to the proposed bound at left mask "+word);
      const encoded=encodeTree(r.tree);
      const checked=verifyOmissionTree(word,goal,outer,decodeTree(encoded),bounds);
      if(r.states!==checked.nodes||word%256!==prefix)throw Error("independent data inconsistency");
      result.words++;result.nodes+=checked.nodes;result.physical_progressions+=checked.physical_progressions;
      result.physical_sites+=checked.physical_sites;result.max_depth=Math.max(result.max_depth,checked.max_depth);
      result.worst_nodes=Math.max(result.worst_nodes,checked.nodes);
      if(checked.nodes===1)result.one_node++;
      const line=JSON.stringify([word,encoded])+"\n";
      if(page.length+line.length>630000){pages.push(page);page="";}
      page+=line;
    },{prefixWidth:8,prefixBits:prefix});
    result.states+=t.states;traversals.push({prefix,words:t.count,states:t.states});
  }
  if(page)pages.push(page);
  if(result.words!==group.count)throw Error("independent complete prefix census disagrees");
  const bytes=pages.reduce((a,s)=>a+s.length,0);
  return {report:{...result,interval_capacity_used:false,left_arbitrary_capacity_used:false,
    pages:pages.length,encoded_jsonl_bytes:bytes,traversals},pages};
}

module.exports={runPart};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const [rank,goal,manifest,part,output]=process.argv.slice(2);
  const groups=JSON.parse(fs.readFileSync(manifest,"utf8")).groups;
  const chosen=groups.find(g=>g.part===Number(part));
  if(!chosen)throw Error("unknown enumerator part");
  const {report,pages}=runPart(Number(rank),Number(goal),chosen);
  fs.mkdirSync(output,{recursive:true});
  pages.forEach((page,i)=>fs.writeFileSync(path.join(output,"page-"+i+".jsonl"),page));
  fs.writeFileSync(path.join(output,"receipt.json"),JSON.stringify(report,null,2)+"\n");
  console.log(JSON.stringify(report));
}