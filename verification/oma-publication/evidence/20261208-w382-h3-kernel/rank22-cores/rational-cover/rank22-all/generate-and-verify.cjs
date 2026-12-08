"use strict";
// Generate and verify one exact class at a time. Completed classes are retained independently.
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const assert = require("node:assert/strict");
const {fastEnumerateHalf} = require("../../enumerate-free-halves.cjs");
const {solveWord,verifyConditionalTree} = require("../conditional-certificates.cjs");
const {verifyPacked} = require("../verify-integer-tree.cjs");
const plan = require("./plan.json");

function addStats(stats, node) {
  stats.boards++;
  stats.nodes+=node.nodes;
  stats.leaves+=node.leaves;
  stats.integer_rows+=node.rows;
  stats.largest_depth=Math.max(stats.largest_depth,node.depth);
  stats.largest_tree=Math.max(stats.largest_tree,node.nodes);
  stats.maximum_window=Math.max(stats.maximum_window,node.largestWindow);
}
function empty() {
  return {boards:0,nodes:0,leaves:0,integer_rows:0,largest_depth:0,largest_tree:0,maximum_window:0};
}
function name(mask) {
  return "prefix-"+String(mask).padStart(3,"0");
}
function makeGroup(mask, expected, output) {
  const rows=[], failed=[], statistics=empty();
  const traversal=fastEnumerateHalf(45,plan.rank,plan.cap,word=>{
    try {
      let tree;
      try {
        tree=solveWord(word,plan.cap,1600,plan.target,plan.maximum_window);
      } catch (error) {
        if (error.message!=="search node limit") throw error;
        tree=solveWord(word,plan.cap,16384,plan.target,plan.maximum_window);
      }
      const packed=verifyConditionalTree(tree,plan.cap,plan.rank,plan.target,plan.maximum_window);
      assert.equal(packed[0],word);
      const validated=verifyPacked(word,packed[1],plan.cap,plan.target,plan.maximum_window,plan.rank);
      addStats(statistics,validated);
      rows.push(JSON.stringify(packed));
    } catch(error) {
      failed.push({word,error:String(error.message)});
    }
  },{prefixWidth:plan.prefix_width,prefixBits:mask});
  assert.equal(traversal.count,expected);
  assert.equal(rows.length+failed.length,expected);
  const compressed=zlib.gzipSync(rows.join("\n")+"\n",{level:6});
  fs.writeFileSync(path.join(output,name(mask)+".jsonl.gz"),compressed);
  const receipt={mask,expected,traversal,statistics,failed};
  fs.writeFileSync(path.join(output,name(mask)+".json"),JSON.stringify(receipt)+"\n");
  console.log(JSON.stringify({mask,expected,proved:statistics.boards,failures:failed.length,bytes:compressed.length}));
  return receipt;
}
function replayGroup(mask,output) {
  const receipt=JSON.parse(fs.readFileSync(path.join(output,name(mask)+".json"),"utf8"));
  const bytes=zlib.gunzipSync(fs.readFileSync(path.join(output,name(mask)+".jsonl.gz")));
  const rows=new Map();
  for(const line of bytes.toString("utf8").trim().split("\n").filter(Boolean)){
    const [word,tree]=JSON.parse(line);
    assert(!rows.has(word));rows.set(word,tree);
  }
  const failures=new Set(receipt.failed.map(entry=>entry.word));
  const statistics=empty();
  const traversal=fastEnumerateHalf(45,plan.rank,plan.cap,word=>{
    if(failures.delete(word)) return;
    assert(rows.has(word));
    addStats(statistics,verifyPacked(word,rows.get(word),plan.cap,plan.target,plan.maximum_window,plan.rank));
    rows.delete(word);
  },{prefixWidth:plan.prefix_width,prefixBits:mask});
  assert.equal(rows.size,0);assert.equal(failures.size,0);
  assert.deepEqual(statistics,receipt.statistics);assert.deepEqual(traversal,receipt.traversal);
  return receipt;
}
function main() {
  const shard=Number(process.argv[2]),mode=process.argv[3],output=process.argv[4];
  assert(Number.isInteger(shard)&&shard>=0&&shard<plan.shards.length&&output);
  assert(mode==="prove"||mode==="replay");
  fs.mkdirSync(output,{recursive:true});
  const batch=plan.shards[shard],summary={shard,mode,expected:batch.count,proved:0,failures:0,classes:[]};
  for(const [mask,expected] of batch.prefixes){
    const receipt=mode==="prove"?makeGroup(mask,expected,output):replayGroup(mask,output);
    assert.equal(receipt.expected,expected);
    summary.proved+=receipt.statistics.boards;summary.failures+=receipt.failed.length;
    summary.classes.push([mask,receipt.statistics.boards,receipt.failed.length]);
    fs.writeFileSync(path.join(output,mode+"-summary.json"),JSON.stringify(summary,null,2)+"\n");
  }
  assert.equal(summary.proved+summary.failures,batch.count);
  if(summary.failures)process.exitCode=1;
}
if(require.main===module)main();
module.exports={makeGroup,replayGroup};
