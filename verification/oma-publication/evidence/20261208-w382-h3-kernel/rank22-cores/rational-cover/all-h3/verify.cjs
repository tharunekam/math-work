"use strict";
const fs=require("node:fs");
const path=require("node:path");
const {verifyPacked}=require("../verify-integer-tree.cjs");
const {fastEnumerateHalf}=require("../../enumerate-free-halves.cjs");
const summary=require("./result.json");
const caps=[...summary.capacity_table_through_29];
// Above length 29 use only sums of already certified contiguous blocks.
for(let n=30;n<=45;n++){
  let least=n;
  for(let j=1;j<=29;j++)least=Math.min(least,caps[j]+caps[n-j]);
  caps.push(least);
}
const roots=new Map();
for(let i=0;i<6;i++){
  const text=fs.readFileSync(path.join(__dirname,"page-"+i+".jsonl"),"utf8").trim();
  for(const line of text.split("\n")){
    const [word,root]=JSON.parse(line);
    if(roots.has(word))throw Error("duplicate left half");
    roots.set(word,root);
  }
}
const total={left_patterns:0,nodes:0,leaves:0,integral_constraint_rows:0,maximum_branch_depth:0,largest_used_affine_interval:0,maximum_tree_nodes:0};
const enumeration=fastEnumerateHalf(45,23,caps,word=>{
  if(!roots.has(word))throw Error("missing admissible left half "+word);
  const v=verifyPacked(word,roots.get(word),caps,17,29);
  roots.delete(word);
  total.left_patterns++;total.nodes+=v.nodes;total.leaves+=v.leaves;total.integral_constraint_rows+=v.rows;
  total.maximum_branch_depth=Math.max(total.maximum_branch_depth,v.depth);
  total.largest_used_affine_interval=Math.max(total.largest_used_affine_interval,v.largestWindow);
  total.maximum_tree_nodes=Math.max(total.maximum_tree_nodes,v.nodes);
});
if(roots.size!==0)throw Error("extra certificates outside the admissible left halves");
for(const [k,v] of Object.entries(total))if(summary[k]!==v)throw Error("summary differs at "+k);
if(JSON.stringify(enumeration)!==JSON.stringify(summary.enumeration.count))throw Error("enumeration receipt differs");
console.log(JSON.stringify(total,null,2));
