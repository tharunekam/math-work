function verifyNineColourTemplate() {
  const outRows = [7, 11, 25, 448, 388, 262, 224, 112, 56];
  const colours = outRows.map((_, i) => i);
  const groups = [[0,3,8],[1,4,7],[2,5,6]];
  const partitions = [
    [[0,1,2],[3,4,5],[6,7,8]],
    [[0,1,6],[2,3,4],[5,7,8]],
    [[0,6,7],[1,2,3],[4,5,8]]
  ];
  const arc = (i, j) => (outRows[i] >> (8 - j)) & 1;
  function good(i, j, k) {
    return !(arc(i,j) && arc(i,k)) && (arc(i,j) || arc(j,i) || arc(i,k) || arc(k,i));
  }
  const edge = (i,j,k) => Boolean(good(i,j,k) && good(j,k,i) && good(k,i,j));
  function assert(p, message) { if (!p) throw new Error(message); }
  function multisetTuples(vertices, n, start = 0) {
    if (n === 0) return [[]];
    return vertices.slice(start).flatMap((v, k) =>
      multisetTuples(vertices, n-1, start+k).map(suffix => [v, ...suffix]));
  }
  const triples = multisetTuples(colours, 3);
  const quadruples = multisetTuples(colours, 4);
  const key = triple => triple.join("");
  const faces = quadruple => quadruple.map((_, i) => quadruple.filter((_, j) => i !== j));
  const accept = new Set(triples.filter(t => edge(...t)).map(key));
  function blockedVertices(vertices, permits) {
    return multisetTuples(vertices, 4).find(q => faces(q).every(t => permits(key(t))));
  }
  const slices = colours.map(i => colours.reduce((total,j) =>
    total + colours.filter(k => edge(i,j,k)).length, 0));
  const distinct = colours.map(i => colours.flatMap(j => colours.map(k => Number(edge(i,j,k)))).join(""));
  assert(new Set(distinct).size === 9 && slices.every(n => n === 45), "slices");
  assert(accept.size === 81 && !blockedVertices(colours, word => accept.has(word)), "model");
  for (const i of colours) for (const j of colours) for (const k of colours) {
    assert(edge(i,j,k) === edge(j,i,k) && edge(i,j,k) === edge(k,j,i), "symmetry");
  }
  const quotientWitnesses = [];
  for (const a of colours) for (const b of colours.filter(c => a < c)) {
    const quotient = new Set([...accept].map(word =>
      [...word].map(s => +s === b ? a : +s).sort((x,y) => x-y).join("")));
    const obstruction = blockedVertices(colours.filter(c => c !== b), s => quotient.has(s));
    assert(obstruction, "pair identification");
    quotientWitnesses.push({a,b,obstruction});
  }
  const insertionWitnesses = [];
  for (const triple of triples.filter(t => t[0] !== t[2] && !accept.has(key(t)))) {
    const word = key(triple);
    const obstruction = quadruples.find(q => faces(q).every(t => key(t) === word || accept.has(key(t))));
    assert(obstruction, "extra allowed word");
    insertionWitnesses.push({triple,obstruction});
  }
  assert(insertionWitnesses.length === 75, "number of nonmonochromatic omissions");
  const flatPartition = partition => partition.flatMap(B => B).sort((a,b) => a-b).join("");
  assert([groups, ...partitions].every(p => flatPartition(p) === "012345678"), "partitions");
  const rootedCounts = colours.map(i => groups.map(U => groups.map(V =>
    U.reduce((t,j) => t + V.filter(k => edge(i,j,k)).length, 0))));
  const blockCounts = groups.map(T => groups.map((_,u) => groups.map((_,v) =>
    T.reduce((t,i) => t + rootedCounts[i][u][v], 0))));
  assert(rootedCounts.flat(2).every(x => x === 5), "rooted block size");
  assert(blockCounts.flat(2).every(x => x === 15), "block size");
  for (const [t,G] of groups.entries()) for (const i of colours) for (const j of colours) {
    const same = partitions[t].some(B => B.includes(i) && B.includes(j));
    assert(G.filter(k => edge(i,j,k)).length === (same ? 1 : 2), "link partition");
  }
  const residualColumns = groups.flatMap(G => G.slice(0,2).map(p =>
    colours.map(i => Number(i === p) - Number(i === G[2]))));
  const matrix = residualColumns.map(x => residualColumns.map(y =>
    2 * partitions.flat().reduce((v,B) => v + B.reduce((s,i) => s + x[i],0) *
       B.reduce((s,i) => s + y[i],0),0) - x.reduce((s,a,i) => s + a*y[i],0)));
  function determinant(A) {
    if (!A.length) return 1;
    return A[0].reduce((v,x,j) => v + (j%2 ? -1 : 1)*x*determinant(
      A.slice(1).map(row => row.filter((_, k) => k !== j))),0);
  }
  const minors = matrix.map((_,k) => determinant(matrix.slice(0,k+1).map(row => row.slice(0,k+1))));
  assert(minors.join(",") === "10,75,390,1521,3978,7803", "transverse Hessian");
  return {
    transverse_matrix: matrix, positive_principal_minors: minors,
    source_tree: "9300240273a68156b67ebfd3fc203c5ff4ee9035",
    outRows, symmetric: true, accepted_unordered_word_count: accept.size,
    accepted_ordered_triple_count: slices.reduce((a,b) => a+b), rooted_slices: slices,
    unordered_four_multisets_checked: quadruples.length, groups, partitions,
    rooted_counts_of_five: rootedCounts.flat(2).length,
    block_counts_of_fifteen: blockCounts.flat(2).length,
    entries_of_three_averaged_links_checked: 3*9*9,
    quotientWitnesses, insertionWitnesses
  };
}

console.log(JSON.stringify(verifyNineColourTemplate(), null, 2));
