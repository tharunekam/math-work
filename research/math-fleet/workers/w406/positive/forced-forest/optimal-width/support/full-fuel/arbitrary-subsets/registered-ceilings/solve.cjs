"use strict";
const {createHash}=require("node:crypto");
const {zeroGraph}=require("./zero-graph.cjs");
const {verifyClosure}=require("./check-closure.cjs");
const {cheapestAtEachLength}=require("../nonterminal-depths.cjs");
const {checkAllMinima}=require("../verify-nonterminal-depths.cjs");
const original=require("../registered-four-children.json");

const limits=[6511422029821,8795010891703,35184094183423];
const discover=process.argv[2]==="--discover";
const cap=Number(process.argv[3] || 100000000000000);
const results=[];
for(let index=0;index<limits.length;index++){
  const root=original[index+1].root;
  const graph=zeroGraph(root,discover ? cap : limits[index]);
  const raw=[...graph.nodes].map(([p,r])=>[p,r.k,r.j,r.parents]);
  let threshold=limits[index];
  if(discover){
    let lo=0,hi=raw.length-1;
    if(cheapestAtEachLength(graph,root,raw[hi][0]).nonterminalMaximum<41) {
      throw Error("Discovery ceiling does not attain depth 41");
    }
    while(hi-lo>1){
      const m=Math.floor((hi+lo)/2);
      if(cheapestAtEachLength(graph,root,raw[m][0]).nonterminalMaximum>=41)hi=m;
      else lo=m;
    }
    threshold=raw[hi][0];
  }
  const rawThreshold=raw.filter(([p])=>p<=threshold);
  const at=cheapestAtEachLength(graph,root,threshold);
  const below=cheapestAtEachLength(graph,root,threshold-1);
  if(below.nonterminalMaximum!==40||at.nonterminalMaximum!==41||
     at.minima[41].word[40]!==threshold)throw Error("Unexpected sharp endpoint");
  results.push({
    root,threshold,
    sortedGeneratorCatalogueSHA256:createHash("sha256").update(JSON.stringify(rawThreshold)+"\n").digest("hex"),
    closure:verifyClosure(rawThreshold,root,threshold),
    below:checkAllMinima(rawThreshold,below),attained:checkAllMinima(rawThreshold,at),
    exactFortyOneBefore:below.minima[41] || null,
    exactFortyBefore:below.minima[40],exactFortyOneAt:at.minima[41]
  });
}
process.stdout.write(JSON.stringify(results,null,2)+"\n");
