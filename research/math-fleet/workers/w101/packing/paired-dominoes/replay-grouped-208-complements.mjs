import {readFileSync} from "node:fs";
import {solveAnchoredProfile} from "./replay-one-pair-at-51.mjs";

function groupedComplement208(input, releases) {
  const pool=new Set(input.complement.labels),keep=new Set(releases),parts=[],groups={};
  for(const k of input.complement.labels) {
    if(!pool.has(k))continue;
    if(k%2 && pool.has(k+1) && !keep.has(k)) {
      const id=-(1000+k);
      parts.push([id,k+1,2*(k+1)]);
      groups[id]=[k,k+1];pool.delete(k+1);
    } else {parts.push([-k,k,k+1]);groups[-k]=[k];}
    pool.delete(k);
  }
  parts.sort((a,b)=>b[1]*b[2]-a[1]*a[2] || a[0]-b[0]);
  if(parts.reduce((n,p)=>n+p[1]*p[2],0)!==input.complement.side**2)throw Error("wrong grouped area");
  return {parts,groups};
}

const cases = JSON.parse(readFileSync(new URL("./two-boards-with-208.json", import.meta.url), "utf8"));
const exhaustive = [];
for (const input of cases) {
  const releases = input.prefix === 63 ? [[], [49]] : [[]];
  for (const release of releases) {
    const {parts} = groupedComplement208(input, release);
    const budget = release.length ? 850000 : 3200000;
    const r = solveAnchoredProfile(parts, input.complement.side, {budget, cache: 90000});
    if (r.capped || r.solution) throw Error("Unexpected disposition on a previously exhausted case");
    exhaustive.push({prefix: input.prefix, release, boardSide: input.complement.side, parts: parts.length, nodes: r.nodes, cacheHits: r.cacheHits});
  }
}
console.log(JSON.stringify(exhaustive, null, 2));
