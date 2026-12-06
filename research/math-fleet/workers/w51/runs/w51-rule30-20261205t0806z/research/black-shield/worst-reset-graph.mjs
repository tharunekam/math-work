async function checkWorstResets() {
  const width = 18;
  const size = 2 ** width;
  const mask = size - 1;
  function tick(word) {
    return (((word << 1) | 1) ^ (word | (word >>> 1))) >>> 0;
  }
  function waitingTime(word) {
    let delay = 0;
    while ((word & 3) !== 2 && delay < 9) {
      word = tick(word);
      delay++;
    }
    if ((word & 3) !== 2) throw Error("The nine-tick pair deadline failed");
    return delay;
  }
  function advance(word) {
    for (let tickNumber = 0; tickNumber < 9; tickNumber++) word = tick(word);
    return (word >>> 2) & mask;
  }
  const worst = new Uint8Array(128);
  for (let word = 0; word < 128; word++) worst[word] = Number(waitingTime(word) === 9);
  for (let word = 0; word < 2048; word++) {
    if ((waitingTime(word) === 9) !== Boolean(worst[word & 127])) {
      throw Error("The seven-bit criterion failed");
    }
  }
  const states = [];
  const index = new Int32Array(size);
  index.fill(-1);
  for (let word = 0; word < size; word++) {
    if (worst[word & 127] && worst[advance(word) & 127]) {
      index[word] = states.length;
      states.push(word);
    }
  }
  const edges = [];
  for (const word of states) {
    const successors = new Set();
    for (let exterior = 0; exterior < 2048; exterior++) {
      const next = advance(word + size * exterior);
      if (index[next] >= 0) successors.add(index[next]);
    }
    edges.push([...successors]);
  }
  const marks = new Uint8Array(states.length);
  const heights = new Int32Array(states.length);
  function height(vertex) {
    if (marks[vertex] === 1) throw Error("The graph has a cycle");
    if (marks[vertex] === 2) return heights[vertex];
    marks[vertex] = 1;
    let value = 0;
    for (const next of edges[vertex]) value = Math.max(value, 1 + height(next));
    marks[vertex] = 2;
    heights[vertex] = value;
    return value;
  }
  for (let vertex = 0; vertex < states.length; vertex++) height(vertex);
  const histogram = {};
  for (const value of heights) histogram[value] = (histogram[value] ?? 0) + 1;

  // Recompute every membership and every transition using unbounded integers.
  function integerAdvance(value) {
    for (let tickNumber = 0; tickNumber < 9; tickNumber++) {
      value = (2n * value + 1n) ^ (value | (value / 2n));
    }
    return Number((value / 4n) % 262144n);
  }
  for (let word = 0; word < size; word++) {
    const member = Boolean(worst[word % 128] && worst[integerAdvance(BigInt(word)) % 128]);
    if (member !== (index[word] >= 0)) throw Error("Integer membership disagreed");
    if (word % 16384 === 16383) await new Promise(resolve => setTimeout(resolve, 0));
  }
  let transitions = 0;
  for (let vertex = 0; vertex < states.length; vertex++) {
    const word = BigInt(states[vertex]);
    const successors = new Set();
    for (let exterior = 0; exterior < 2048; exterior++) {
      const next = integerAdvance(word + 262144n * BigInt(exterior));
      transitions++;
      if (index[next] >= 0) {
        if (heights[index[next]] >= heights[vertex]) throw Error("The rank failed");
        successors.add(index[next]);
      }
    }
    const actual = [...successors].sort((a, b) => a - b);
    const expected = [...edges[vertex]].sort((a, b) => a - b);
    if (JSON.stringify(actual) !== JSON.stringify(expected)) throw Error("Successor sets disagreed");
    if (vertex % 32 === 31) await new Promise(resolve => setTimeout(resolve, 0));
  }
  return {width, worst7: [...worst].flatMap((yes, word) => yes ? [word] : []),
    states, edges, heights: [...heights], histogram,
    state_count: states.length, edge_count: edges.reduce((sum, next) => sum + next.length, 0),
    maximum_edges: Math.max(...heights), complete_raw_transitions: transitions,
    criterion_compared_completions: 2048, integer_membership_words: size,
    integer_successor_sets_match: true, kernel_verified: false, root_proved: false};
}
console.log(JSON.stringify(await checkWorstResets(), null, 2));
