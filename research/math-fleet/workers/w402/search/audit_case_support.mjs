import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { auditSubset } from "./audit_subset_source.mjs";

function graphView(n, text) {
  const raw = BigInt("0x"+text), adj = Array(n).fill(0);
  for (let v=1, shift=0; v<n; v++) for (let u=0; u<v; u++,shift++) if (((raw>>BigInt(shift))&1n)!==0n) {
    adj[u] |= 1<<v; adj[v] |= 1<<u;
  }
  const neighbors=adj.map(mask=>{const vs=[];for(let m=mask;m;m&=m-1)vs.push(31-Math.clz32(m&-m));return vs;});
  let color = Array.from({length:n},(_,i)=>Math.min(i,2)), classes=3;
  for (let it=0; it<n; it++) {
    const desc=color.map((c,v)=>c+"|"+neighbors[v].map(u=>color[u]).sort((a,b)=>a-b).join(","));
    const sorted=[...new Set(desc)].sort(), rank=new Map(sorted.map((v,i)=>[v,i]));color=desc.map(x=>rank.get(x));
    if(sorted.length===classes)break;
    classes=sorted.length;
  }
  const cells=Array.from({length:classes},()=>[]);for(let v=0;v<n;v++)cells[color[v]].push(v);
  const signature=[n,color[0],color[1],...cells.map(vs=>vs.length+":"+neighbors[vs[0]].map(v=>color[v]).sort((a,b)=>a-b).join(","))].join(";");
  return {adj,color,cells,signature};
}
function isomorphism(left,right) {
  const n=left.adj.length, perm=Array(n).fill(-1), used=Array(n).fill(false);
  function search(leftN) {
    if(!leftN)return true;
    let at=-1,best=null;
    for(let u=0;u<n;u++) if(perm[u]<0) {
      const poss=right.cells[left.color[u]].filter(v=>!used[v] && (u>1 || u===v) && (v>1 || u===v) &&
        perm.every((image,prior)=>image<0 || ((left.adj[u]>>prior)&1)===((right.adj[v]>>image)&1)));
      if(!poss.length)return false;
      if(best===null||poss.length<best.length){at=u;best=poss;if(poss.length===1)break;}
    }
    for(const v of best){perm[at]=v;used[v]=true;if(search(leftN-1))return true;used[v]=false;perm[at]=-1;}
    return false;
  }
  return search(n)?perm:null;
}

// Compare the support of each verified finite case at different order caps. For
// every row, propagate the shortest-distance hypothesis actually used by its
// own witnesses and by any earlier row reached through an embedding.
const [manifestPath, ...filenames] = process.argv.slice(2);
if (filenames.length !== 8) throw Error("expected the manifest and eight original numerical source files");
const manifest = JSON.parse(readFileSync(manifestPath, "utf8"));
const cases = [], groups = new Map(), labelled = new Set(), matches = [];
let discrete = 0, signaturesWithMultipleClasses = 0, total = 0;
for (const [slot, filename] of filenames.entries()) {
  const distance = slot+2, source = readFileSync(filename, "utf8");
  const expected = manifest.numerical_sources.find(x => x.distance === distance).original_sha256;
  if (createHash("sha256").update(source).digest("hex") !== expected) throw Error("original case bytes differ");
  const count = manifest.targets.find(x => x.distance === distance).rows;
  const dependencies = Array.from({length: count}, () => []);
  const needed = Array(count).fill(0), orders = [], histogram = {};
  const info = auditSubset(source, distance, {
    sharedLayers: true,
    onReference(index, child, placed) {
      dependencies[index].push([child, placed]);
      needed[index] = Math.max(needed[index], needed[child]);
    },
    onShorterPath(index, vertices) {
      needed[index] = Math.max(needed[index], vertices);
    },
    onState(index, n, graph) {
      orders[index] = n;
      const required = needed[index], mask = graph.toString(16);
      if (required > distance) throw Error("row needs a stronger metric hypothesis");
      histogram[required] = (histogram[required] ?? 0)+1;
      labelled.add(n + "/" + mask);
      const view = graphView(n, mask), bucket = groups.get(view.signature) ?? [];
      if (view.cells.length === n) discrete++;
      let equal = false;
      for (const earlier of bucket) {
        const perm = isomorphism(view, graphView(earlier.n, earlier.mask));
        if (perm) {
          matches.push({distance, index, required, prior_distance:earlier.distance,
            prior_index:earlier.index, prior_required:earlier.required, permutation:perm});
          equal = true;
          break;
        }
      }
      if (!equal) {
        if (bucket.length) signaturesWithMultipleClasses++;
        bucket.push({n, mask, required, distance, index});
        groups.set(view.signature, bucket);
      }
    }
  });
  const caps = {};
  for (let bound=14; bound<=21; bound++) {
    const reached = new Set([info.root]);
    for (let i=info.root; i>=0; i--) if (reached.has(i)) {
      if (orders[i] > bound) throw Error("child exceeds the parent order cap");
      for (const [child, placed] of dependencies[i]) if (placed <= bound) reached.add(child);
    }
    caps[bound] = reached.size;
  }
  if (caps[21] !== count) throw Error("full root does not reach all registered rows");
  cases.push({distance, rows:count, cap:caps, required:histogram, root_need:needed[info.root]});
  total += count;
}
console.log(JSON.stringify({cases, total, distinct_labelled:labelled.size, discrete,
  equitable_signatures:groups.size, nonisomorphic_collisions:signaturesWithMultipleClasses,
  distinct_isomorphism_classes:total-matches.length, matches},null,2));
