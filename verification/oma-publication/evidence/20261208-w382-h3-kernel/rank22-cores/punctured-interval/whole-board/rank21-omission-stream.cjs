"use strict";
const {fastEnumerateHalf}=require("../../enumerate-free-halves.cjs");
const {makeOmissionSearch}=require("../omission-search.cjs");
const {checkFirstOmission}=require("../first-omission.cjs");
const {encodeTree,decodeTree}=require("../packed-tree.cjs");
const {verifyOmissionTree}=require("../verify-omissions.cjs");
const {sha256Ascii}=require("./sha256-ascii.cjs");
const {counterexample}=require("./counterexample.cjs");

/** Regenerate every rank-21 certificate in a deterministic prefix class.
 * The verifier decodes the serialized tree before testing its APs.
 * Passing onLine lets a CLI replay retain the complete byte-for-byte stream.
 */
function runPrefix(prefix,width,shared,onLine) {
  const bounds=Array.from({length:46},(_,i)=>i),outer={a:0,n:0,cap:0},hash=sha256Ascii();
  const res={prefix,prefix_width:width,words:0,nodes:0,physical_progressions:0,physical_sites:0,
    largest_nodes:0,largest_depth:0,single_node:0,stream_bytes:0};
  let first=null,hardest=null;
  const census=fastEnumerateHalf(45,21,bounds,word=>{
    const tree=checkFirstOmission(shared.geometry(word),[0,0],0,19);
    if(!tree.tree)throw Error("physical counterexample: "+JSON.stringify(counterexample(word,19)));
    const encoded=encodeTree(tree.tree),data=verifyOmissionTree(word,19,outer,decodeTree(encoded),bounds);
    if(tree.states!==data.nodes||word%(2**width)!==prefix)throw Error("case changed during independent verification");
    const line=JSON.stringify([word,encoded])+"\n";
    hash.update(line);if(onLine)onLine(line);
    res.words++;res.nodes+=data.nodes;res.physical_progressions+=data.physical_progressions;
    res.physical_sites+=data.physical_sites;res.largest_depth=Math.max(res.largest_depth,data.max_depth);
    res.stream_bytes+=line.length;if(data.nodes===1)res.single_node++;
    if(!first)first=[word,encoded];
    if(data.nodes>res.largest_nodes){res.largest_nodes=data.nodes;hardest=[word,encoded];}
  },{prefixWidth:width,prefixBits:prefix});
  if(census.count!==res.words)throw Error("enumeration accounting mismatch");
  res.enumeration_states=census.states;res.sha256=hash.hex();
  res.first=first;res.hardest=hardest;
  return res;
}
function runGroup(group,width,onPrefix,onLine) {
  const shared=makeOmissionSearch(),parts=[];
  let words=0;
  for(const prefix of group.prefixes){
    const evidence=runPrefix(prefix,width,shared,onLine);
    parts.push(evidence);words+=evidence.words;
    if(onPrefix)onPrefix(evidence);
  }
  if(words!==group.count)throw Error("expected "+group.count+" rank-21 masks, saw "+words);
  return {part:group.part,rank:21,goal:19,words,prefixes:parts};
}
module.exports={runGroup,runPrefix};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
  const [manifestFile,partText,out,streamFile]=process.argv.slice(2);
  const manifest=JSON.parse(fs.readFileSync(manifestFile,"utf8"));
  const group=manifest.groups.find(g=>g.part===Number(partText));
  if(!group)throw Error("unknown group");
  fs.mkdirSync(out,{recursive:true});
  const fd=streamFile?fs.openSync(streamFile,"w"):null;
  let native=crypto.createHash("sha256");
  try{
    const res=runGroup(group,manifest.prefix_width,p=>{
      const independent=native.digest("hex");
      if(independent!==p.sha256)throw Error("standard SHA-256 mismatch at prefix "+p.prefix);
      native=crypto.createHash("sha256");
      fs.writeFileSync(path.join(out,"prefix-"+p.prefix+".json"),JSON.stringify(p)+"\n");
    },line=>{native.update(line,"ascii");if(fd!==null)fs.writeSync(fd,line,null,"ascii");});
    fs.writeFileSync(path.join(out,"group-"+res.part+".json"),JSON.stringify(res)+"\n");
    console.log(JSON.stringify({part:res.part,words:res.words,prefixes:res.prefixes.length}));
  }finally{if(fd!==null)fs.closeSync(fd);}
}