function verifyCompact(proof) {
  if (proof.schema !== "four-cover-ground-v1") throw Error("Unknown compact proof format.");
  const edges = [[0,1],[0,2],[1,2],[0,3],[1,3],[2,3]];
  const graphCount = 64, labels = Array.from({length: graphCount}, (_, i) => i);
  function countBits(mask) {
    let count = 0;
    for (; mask; mask &= mask - 1) count++;
    return count;
  }
  const edgeCount = labels.map(countBits);
  const coverNumber = labels.map(graph => {
    let alpha = 0;
    for (let vertices = 0; vertices < 16; vertices++) {
      if (edges.every(([u,v], i) =>
        !(graph & (1 << i)) || !(vertices & (1 << u)) || !(vertices & (1 << v))))
        alpha = Math.max(alpha, countBits(vertices));
    }
    return 4 - alpha;
  });
  const matrix = labels.map(g => labels.map(h =>
    BigInt(14 * coverNumber[g & h] - edgeCount[g] * edgeCount[h])));
  // Mask zero has an all-zero row and column. Every other diagonal is positive.
  if (matrix[0].some(z => z !== 0n) || labels.slice(1).some(g => matrix[g][g] <= 0n))
    throw Error("Bad zero-mask reduction or diagonal.");
  const flag = g => 1n << BigInt(g - 1);
  const permutations = [];
  function extend(partial) {
    if (partial.length === 4) { permutations.push(partial); return; }
    for (let u = 0; u < 4; u++)
      if (!partial.includes(u)) extend([...partial, u]);
  }
  extend([]);
  const relabelings = permutations.map(p => labels.map(g => {
    let image = 0;
    edges.forEach(([u,v], i) => {
      if (!(g & (1 << i))) return;
      const a = p[u], b = p[v];
      const j = edges.findIndex(([x,y]) => (x===a && y===b) || (x===b && y===a));
      image |= 1 << j;
    });
    return image;
  }));

  const action = (mask,code) => {
    if (!Number.isInteger(code) || code<0 || code>=24) throw Error("Permutation out of range.");
    let result=0n;
    for (const v of labels.slice(1))
      if (mask & flag(v)) result |= flag(relabelings[code][v]);
    return result;
  };
  const adjacency=labels.map(g=>g===0?0n:labels.slice(1).reduce((mask,h)=>{
    const z=matrix[g][h];
    return g===h || z<=0n || z*z < matrix[g][g]*matrix[h][h] ? mask|flag(h) : mask;
  },0n));
  for (const p of relabelings)
    for (const g of labels) for (const h of labels)
      if (matrix[p[g]][p[h]] !== matrix[g][h]) throw Error("Invalid graph permutation.");
  const positive=[],cover=[];
  let termCount=0;
  const child = (rows,id) => {
    if (!Number.isSafeInteger(id) || id<0 || id>=rows.length) throw Error("Non-earlier premise.");
    return rows[id];
  };
  for (const [hex,y,faces] of proof.positive) {
    const support=BigInt("0x"+hex), w=y.map(([g,m])=>[g,BigInt(m)]);
    if (w.length!==faces.length || (!support)!==(!w.length)) throw Error("Zero/nonzero direction.");
    for (const [g,m] of w)
      if (g<1 || g>63 || !(flag(g)&support) || m<=0n) throw Error("Invalid support of a direction.");
    for (const g of labels.slice(1))
      if ((flag(g)&support) && w.reduce((s,[h,m])=>s+m*matrix[g][h],0n)<0n)
        throw Error("Uncertified integer dot product.");
    for (let i=0;i<w.length;i++) {
      const [target,p]=faces[i];
      if (action(support & ~flag(w[i][0]),p)!==child(positive,target)) throw Error("Wrong positive face.");
    }
    positive.push(support);
    termCount+=w.length;
  }
  let leaves=0;
  for (const row of proof.coverage) {
    const [hex,pivot]=row, support=BigInt("0x"+hex);
    if (!pivot) {
      if (row.length!==3 || child(positive,row[2])!==support) throw Error("Unproved cone.");
      leaves++;
    } else {
      if (row.length!==6 || pivot<1 || pivot>63 || !(support&flag(pivot))) throw Error("Illegal branch.");
      const left=action(support & ~flag(pivot),row[3]),right=action(support & adjacency[pivot],row[5]);
      if (child(cover,row[2])!==left || child(cover,row[4])!==right) throw Error("Wrong branch.");
    }
    cover.push(support);
  }
  if (child(cover,proof.root)!==(1n<<63n)-1n) throw Error("Incomplete root.");
  return {schema:"four-cover-compact-replay-v1",positive_cones:positive.length,
    cover_nodes:cover.length,terminal_cones:leaves,positive_terms:termCount,
    graph_permutations:relabelings.length,root:proof.root,unresolved:0};
}

module.exports={verifyCompact};
