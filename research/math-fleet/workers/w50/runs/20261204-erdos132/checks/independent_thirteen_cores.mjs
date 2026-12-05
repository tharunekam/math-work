import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { makeCandidates } from "./independent_field_candidates.mjs";

function enumerateCore(pattern, solution) {
  const {candidates:cand, anchors, old, d2, embeddings:d, baseEdges} =
    makeCandidates(pattern, solution, 10, false);
  const edges=cand.map((x,i)=>cand.slice(0,i).map(y=>d2(x.p,y.p)));
  const profiles={};let spectra={};
  for(let i=0;i<cand.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    const present=new Set([...old,...cand[i].more,...cand[j].more,...cand[k].more,edges[i][j],edges[i][k],edges[j][k]]);
    if(present.size>7)continue;
    const hist=new Map();
    for(const e of [...baseEdges,...cand[i].row,...cand[j].row,...cand[k].row,edges[i][j],edges[i][k],edges[j][k]])hist.set(e,1+(hist.get(e)||0));
    const counts=[...hist.values()].sort((u,v)=>u-v),name=counts.join(",");
    if(counts.reduce((u,v)=>u+v,0)!==78)throw Error("edge budget");
    const agg=profiles[name]||(profiles[name]={n:0,example:[k,j,i]});agg.n++;
    const col=counts.length;spectra[col]=(spectra[col]||0)+1;
  }
  return {embeddings:d,candidates:cand.length,anchors:anchors.length,profiles,spectra};
}

function census(data, solutions) {
  const profiles = {};
  const totals = {};
  const rows = [];
  let embeddings = 0;
  for (const [index, pattern] of data.patterns.entries()) {
    for (const [variant, solution] of solutions[index].entries()) {
      const row = enumerateCore(pattern, solution);
      embeddings += row.embeddings;
      rows.push([index, variant, row.embeddings, row.anchors, row.candidates,
        row.spectra[6] || 0, row.spectra[7] || 0]);
      for (const [key, bucket] of Object.entries(row.profiles)) {
        const counts = profiles[key] || (profiles[key] = {
          count: 0, embeddings: 0, witness: [index, variant, bucket.example]
        });
        counts.count += bucket.n;
        counts.embeddings += bucket.n * row.embeddings;
        const colours = key.split(",").length;
        totals[colours] = (totals[colours] || 0) + bucket.n;
      }
    }
  }
  const minimum = {};
  for (const key of Object.keys(profiles)) {
    const counts = key.split(",").map(Number);
    const rare = counts.filter(count => count <= 13).length;
    minimum[counts.length] = Math.min(minimum[counts.length] ?? Infinity, rare);
  }
  return {emb: embeddings, totals, minimum_rare: minimum, profiles, rows};
}

const [root, destination] = process.argv.slice(2);
const read = path => JSON.parse(readFileSync(join(root, "data", path), "utf8"));
const result = census(read("L10.json"), read("solutions.json"));
if (result.emb !== 282 || result.totals[6] !== 50) {
  throw Error("Pinned catalogue or six-distance cross-check disagreed");
}
writeFileSync(destination, JSON.stringify(result, null, 2) + "\n");
console.log(JSON.stringify({embeddings: result.emb, extensions: result.totals, minimum: result.minimum_rare}));
