import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";
import { makeCandidates } from "./independent_field_candidates.mjs";

const [root, priorPath, dest] = process.argv.slice(2);
const read = p => JSON.parse(readFileSync(p, "utf8"));
const prior = read(priorPath);
const terms = new Map(), rows = [], families = [], keys = new Map(), uses = [];
for (const n of [9, 10]) {
  const data = read(join(root, n === 9 ? "certificates/L9.json" : "data/L10.json"));
  const solutions = read(join(root, n === 9 ? "fifteen/solutions9.json" : "data/solutions.json"));
  for (const q of n === 9 ? prior.nine : prior.ten) {
    const pattern = data.patterns[q.pattern];
    const sol = n === 9 ? solutions.by_pattern[q.pattern].solutions[q.orbit] : solutions[q.pattern][q.orbit];
    const geometry = makeCandidates(pattern, sol, n, n === 9);
    const threshold = n - 2 * (7-geometry.old.size) + Number(n === 9);
    const side = (i,j) => sol.lengths[pattern[i*(2*n-i-1)/2+j-i-1]];
    const anchors = geometry.anchors.map(({i,j,k,mask}) => {
      const lengths = [side(i,j),side(i,k),side(j,k)].sort((a,b) => JSON.stringify(a).localeCompare(JSON.stringify(b), "en-US"));
      const key = JSON.stringify([sol.f,lengths]);
      if (!terms.has(key)) terms.set(key,terms.size);
      return [i,j,k,mask,terms.get(key)];
    });
    rows.push({n,pattern:q.pattern,orbit:q.orbit,threshold,anchors});
    const key = JSON.stringify([n,threshold,anchors.map(a => a[3])]);
    if (!keys.has(key)) {
      const id = families.length;
      let large_subsets=0, minimal_subsets=0;
      for(let mask=0;mask<2**n;mask++){
        const size=mask.toString(2).replaceAll("0","").length;
        if(size<threshold)continue;
        if(!anchors.some(a=>(mask&a[3])===a[3]))throw Error("uncovered subset");
        large_subsets++;
        if(size===threshold)minimal_subsets++;
      }
      families.push({id,n,threshold,triangles:anchors.map(a=>a.slice(0,3)),large_subsets,minimal_subsets});
      keys.set(key,id);
    }
    uses.push([n,q.pattern,q.orbit,keys.get(key),anchors.map(a=>a[4])]);
  }
}
if(rows.length!==699 || terms.size!==322 || families.length!==28)throw Error("census mismatch");
mkdirSync(dest,{recursive:true});
for(const [name,value] of [["thirteen-anchor-input-terms",[...terms.keys()].map(t=>JSON.parse(t))],
  ["thirteen-core-anchor-triples",rows],["thirteen-anchor-cover-families",families],["thirteen-anchor-orbit-lookup",uses]]){
  writeFileSync(join(dest,name+".json"),JSON.stringify(value)+"\n");
}
console.log(JSON.stringify({orbits:rows.length,anchorOccurrences:rows.reduce((a,r)=>a+r.anchors.length,0),
  areaTerms:terms.size,distinctCovers:families.length,checkedSubsets:families.reduce((a,r)=>a+r.large_subsets,0)}));
