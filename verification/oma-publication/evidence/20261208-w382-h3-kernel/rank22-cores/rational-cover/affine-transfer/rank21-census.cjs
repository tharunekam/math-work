"use strict";
const {fastEnumerateHalf}=require("../../enumerate-free-halves.cjs");
const {makeFastMatcher}=require("../../pair-cover/all-rank-prefix-matching.cjs");
const {makeCoreSearch}=require("../hereditary/build-and-index.cjs");
const {translatedFamilies,translatedWitness}=require("../hereditary/translated/translated-families.cjs");
const {constrainedPrefixes,positiveFamilies}=require("../hereditary/translated/constrained-prefixes.cjs");
const {makeMovingWindow}=require("../hereditary/translated/moving-window.cjs");
const {affineTemplates,availableRight,blocks}=require("./transfer.cjs");
const {makeTemplateIndex}=require("./transposed-index.cjs");
const {verifyTransfers}=require("./verify-physical.cjs");

function censusSelectedSystems(cap, archive, catalogue, selected, prefixes) {
  const lookup=new Map(archive);
  const templates=selected.map(row=>{
    let leaf=lookup.get(row.word);
    if(!leaf)throw Error("unknown source word "+row.word);
    for(const next of row.path) {
      if(leaf[0]!==1||!["0","1"].includes(next))throw Error("bad source path");
      leaf=leaf[2+Number(next)];
    }
    if(leaf[0]!==0)throw Error("expected unconditioned affine leaf");
    const [system]=affineTemplates([[row.word,leaf]],cap);
    return system;
  });
  const index=makeTemplateIndex(templates,[]),live=availableRight(),direct=makeFastMatcher();
  const goal=19,indices=Object.fromEntries([17,18,19].map(n=>[n,makeCoreSearch(catalogue[n])]));
  const old=translatedFamilies(catalogue,cap,goal,makeCoreSearch);
  const pos=positiveFamilies(catalogue,goal,makeCoreSearch);
  const exact=constrainedPrefixes(Math.max(...pos.map(f=>f.shift)));
  const split=makeMovingWindow(5,direct,indices);
  const stats={admissible:0,previous_unshifted:0,affine_after_unshifted:0,also_simple:0,also_conditioned:0,also_moving:0,new_beyond_all:0};
  const witnesses=[];
  const traversals=[];
  for(const prefix of prefixes){
    const traversal=fastEnumerateHalf(45,21,cap,word=>{
      stats.admissible++;
      if(indices[goal].find(word)||direct(word,goal)>=0){stats.previous_unshifted++;return;}
      const transfer=index.find(blocks(word),blocks(live(word)),goal);
      if(!transfer)return;
      stats.affine_after_unshifted++;
      if(translatedWitness(old,word)){stats.also_simple++;return;}
      for(const f of pos)if(f.index.find(word)&&f.limit+exact(word,f.shift)<=goal){stats.also_conditioned++;return;}
      if(split.prove(word,goal)){stats.also_moving++;return;}
      stats.new_beyond_all++;
      const [id,margin]=transfer;
      witnesses.push([word,selected[id].word,selected[id].path,margin]);
    },{prefixWidth:8,prefixBits:prefix});
    traversals.push({prefix,count:traversal.count,states:traversal.states});
  }
  const independent=verifyTransfers(witnesses,archive,cap,21,19);
  if(independent.left_halves!==stats.new_beyond_all)throw Error("witness count mismatch");
  return {stats,independent,traversals,witnesses};
}
module.exports={censusSelectedSystems};
