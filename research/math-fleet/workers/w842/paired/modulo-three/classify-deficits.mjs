// Enumerate literal edge-colorings up to renaming colors, independently of the design model.
function check(condition, message) {
  if (!condition) throw Error(message);
}

function enumerate(n, modulus) {
  const edges = [], ids = Array.from({length:n}, () => Array(n).fill(-1));
  for (let v = 1; v < n; v++) for (let u = 0; u < v; u++) {
    ids[u][v] = ids[v][u] = edges.length;
    edges.push([u, v]);
  }
  const colors = Array(edges.length).fill(-1);
  const incident = Array.from({length:n}, () => new Set());
  const finished = edges.map(() => []), touched = edges.map(() => []);
  for (let mask = 0; mask < 2**n; mask++) {
    const vertices = Array.from({length:n}, (_,i)=>i).filter(i=>mask & 2**i);
    if (vertices.length < 3) continue;
    const sub = [];
    for (const [i,v] of vertices.entries()) for (const u of vertices.slice(0,i)) sub.push(ids[u][v]);
    finished[Math.max(...sub)].push(sub);
    if (vertices.length !== 4) continue;
    const [a,b,c,d] = vertices;
    const pairs = [[ids[a][b],ids[c][d]], [ids[a][c],ids[b][d]], [ids[a][d],ids[b][c]]];
    for (const edge of sub) touched[edge].push(pairs);
  }
  let nodes = 0, valid = 0;
  const byBlocks = {};
  function compatible(index) {
    for (const pairs of touched[index]) {
      let equal = false, different = false;
      for (const [i,j] of pairs) {
        if (colors[i] < 0 || colors[j] < 0) continue;
        if (colors[i] === colors[j]) equal = true;
        else different = true;
      }
      // In a proper coloring the three opposite-pair comparisons determine
      // the deficit of a four-set. It must be zero or exactly the modulus.
      if (equal && (different || modulus >= 4)) return false;
    }
    for (const sub of finished[index]) {
      const palette = new Set(sub.map(i => colors[i]));
      if ((sub.length - palette.size) % modulus !== 0) return false;
    }
    return true;
  }
  function visit(index, used) {
    nodes++;
    if (index === edges.length) {
      const counts = new Map();
      for (const color of colors) counts.set(color, (counts.get(color) ?? 0)+1);
      check([...counts.values()].every(count=>count<=2), "A color appears at least three times");
      const doubled = [...counts.values()].filter(count=>count===2).length;
      check(doubled%3===0, "Double classes do not split into whole blocks");
      const blocks = doubled/3;
      byBlocks[blocks] = (byBlocks[blocks] ?? 0) + 1;
      valid++;
      return;
    }
    const [u,v] = edges[index];
    // Every triangle must be rainbow. The next unseen name is fixed by
    // first occurrence, so one representative survives per color renaming.
    for (let color=0; color<=used; color++) {
      if (incident[u].has(color) || incident[v].has(color)) continue;
      colors[index] = color;
      incident[u].add(color);
      incident[v].add(color);
      if (compatible(index)) visit(index+1, Math.max(used,color+1));
      incident[u].delete(color);
      incident[v].delete(color);
      colors[index] = -1;
    }
  }
  visit(0,0);
  return {n,modulus,nodes,valid,byBlocks};
}

// Generate every family of four-sets meeting pairwise in at most one point.
function countDesigns(n) {
  const blocks = [];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)
    blocks.push([a,b,c,d]);
  const result = {}, chosen = [];
  function visit(start) {
    result[chosen.length] = (result[chosen.length] ?? 0)+1;
    for (let i=start;i<blocks.length;i++) {
      const block=blocks[i];
      if (chosen.some(old=>old.filter(v=>block.includes(v)).length>=2)) continue;
      chosen.push(block);
      visit(i+1);
      chosen.pop();
    }
  }
  visit(0);
  return result;
}

export function verifyClassification() {
  const reports = [];
  for (const n of [4,5,6,7,8]) {
    const three=enumerate(n,3), four=enumerate(n,4), designs=countDesigns(n);
    check(JSON.stringify(three.byBlocks) === JSON.stringify(designs), "Design/color count mismatch");
    check(four.valid === 1, "Unexpected nonrainbow coloring at modulus four");
    reports.push({n,designs,three,four});
  }
  return reports;
}
console.log(JSON.stringify(verifyClassification(),null,2));
