import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { makeCandidates } from "./independent_field_candidates.mjs";

function criticalNine(pattern, solution) {
  const {candidates:cand, anchors, old, d2, embeddings:d, baseEdges} =
    makeCandidates(pattern, solution, 9, true);
  const targets=new Map();
  cand.forEach((z,i)=>{
    for(const label of z.more){
      if(z.row.filter(x=>x===label).length!==1)continue;
      if(!targets.has(label))targets.set(label,[]);
      targets.get(label).push(i);
    }
  });
  let tried=0,legal=0,maximum=0; const hits=[];
  for(const [missing,group] of targets){
    maximum=Math.max(maximum,group.length);
    for(let a=0;a<group.length;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let e=0;e<c;e++){
      const ids=[group[e],group[c],group[b],group[a]],rows=ids.map(i=>cand[i]);
      tried++;
      if(new Set(rows.map(z=>z.row.indexOf(missing))).size!==4)continue;
      const complete=[...baseEdges,...rows.flatMap(z=>z.row)];
      for(let i=0;i<4;i++)for(let j=0;j<i;j++)complete.push(d2(rows[i].p,rows[j].p));
      if(complete.length!==78)throw Error("thirteen-site edge total");
      const hist=new Map();for(const value of complete)hist.set(value,1+(hist.get(value)||0));
      if(hist.size!==7||hist.get(missing)!==4)continue;
      legal++;
      if([...hist.values()].sort((x,y)=>x-y).join(",")==="4,4,14,14,14,14,14")
        hits.push({ids,histogram:[...hist.values()]});
    }
  }
  return {embeddings:d,candidates:cand.length,anchors:anchors.length,targetCount:targets.size,maximum,tried,legal,hits};
}

function checkMatchings() {
  const first = [[0,1], [2,3], [4,5], [6,7]];
  const covers = Array.from({length:16}, (_,choice) =>
    first.reduce((mask, pair, i) => mask | (1 << pair[(choice >> i) & 1]), 0));
  const edges = [];
  for (let i=0; i<13; i++) for (let j=i+1; j<13; j++) {
    if (first.some(([a,b]) => a === i && b === j)) continue;
    edges.push((1 << i) | (1 << j));
  }
  let checked = 0;
  const witnesses = Array(16).fill(0);
  function choose(start, used, second) {
    if (second.length === 4) {
      const answer = covers.findIndex(cover => {
        const remaining = second.filter(edge => !(edge & cover)).length;
        return remaining === 1 || remaining === 2;
      });
      if (answer < 0) throw Error("missing transveral for a disjoint pair of colour classes");
      witnesses[answer]++;
      checked++;
      return;
    }
    for (let i=start; i<edges.length; i++) {
      if (!(used & edges[i])) choose(i+1, used | edges[i], [...second, edges[i]]);
    }
  }
  choose(0, 0, []);
  return {first, matchings:checked, lexicographic_witness_counts:witnesses};
}

function hasSmallMatching(pattern) {
  const classes = new Map();
  let t = 0;
  for (let a=0; a<9; a++) for (let b=a+1; b<9; b++) {
    const colour = pattern[t++];
    if (!classes.has(colour)) classes.set(colour, []);
    classes.get(colour).push([a,b]);
  }
  return Array.from(classes.values()).some(edges => edges.length <= 2 &&
    new Set(edges.flat()).size === 2*edges.length);
}
function censusMatching(data, solutions) {
  const rows = [];
  for (const [index, pattern] of data.patterns.entries()) {
    if (!hasSmallMatching(pattern)) continue;
    const family = solutions.by_pattern[index];
    if (family.flexible) throw Error("a flexible pattern passed the small-matching filter");
    for (const [variant, candidate] of family.solutions.entries())
      rows.push({pattern:index, solution:variant, ...criticalNine(pattern,candidate)});
  }
  return rows;
}

const [root,destination] = process.argv.slice(2);
const read = p => JSON.parse(readFileSync(join(root,p),"utf8"));
const data = read("certificates/L9.json");
const solutions = read("fifteen/solutions9.json");
const rows = censusMatching(data,solutions);
const result = {matching_check:checkMatchings(), rows};
writeFileSync(destination, JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({
  patterns:data.patterns.filter(hasSmallMatching).length,
  orbits:rows.length,
  candidate_choices:rows.reduce((n,x)=>n+x.tried,0),
  legal_choices:rows.reduce((n,x)=>n+x.legal,0),
  hits:rows.flatMap(x=>x.hits).length
}));
