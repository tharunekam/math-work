(async function replayGuarded(source, onProgress = async () => {}) {
  function assert(condition, message) {
    if (!condition) throw new Error(message);
  }
  function metadata(name) {
    const match = source.match(new RegExp("def " + name + " : Nat := ([0-9]+)"));
    assert(match, "missing data field " + name);
    return Number(match[1]);
  }
  const chunkBytes = metadata("chunkBytes");
  function bytesOf(name, nextName, length) {
    const start = source.indexOf("noncomputable def " + name + " ");
    const stop = source.indexOf("noncomputable def " + nextName, start + 1);
    assert(start >= 0 && stop > start, "missing word table " + name);
    const values = [...source.slice(start, stop).matchAll(/0x([0-9a-f]+)/g)]
      .map(match => BigInt("0x" + match[1]));
    assert(values.length === Math.ceil(length / chunkBytes), "word count differs " + name);
    const bytes = new Uint8Array(length);
    for (let position = 0; position < length; position++) {
      bytes[position] = Number((values[Math.floor(position / chunkBytes)] >> BigInt(8 * (position % chunkBytes))) & 255n);
    }
    return bytes;
  }
  const pivots = bytesOf("pivotWord", "referenceWord", metadata("pivotBytes"));
  const references = bytesOf("referenceWord", "retainedMask", metadata("referenceBytes"));
  const retainedLiteral = source.match(/noncomputable def retainedMask : Nat := (0x[0-9a-f]+)/);
  assert(retainedLiteral, "missing retained mask");
  const retainedBinary = BigInt(retainedLiteral[1]).toString(2);
  const retained = new Set();
  for (let index = 0; index < retainedBinary.length; index++) {
    if (retainedBinary[retainedBinary.length - 1 - index] === "1") retained.add(index);
  }
  let referenceByte = 0;
  function varint() {
    let value = 0n;
    let shift = 0n;
    for (let fuel = 0; fuel < 10; fuel++) {
      assert(referenceByte < references.length, "truncated reference");
      const digit = references[referenceByte++];
      value += BigInt(digit & 127) << shift;
      if (digit < 128) return value;
      shift += 7n;
    }
    throw new Error("reference varint exceeds the checked reader fuel");
  }
  const referenceCount = Number(varint());
  assert(referenceByte === 2, "unexpected original header length");
  const aliases = new Map();
  const wanted = new Set();
  let position = 0;
  for (let index = 0; index < referenceCount; index++) {
    position += Number(varint());
    const previous = position - Number(varint());
    const size = Number(varint());
    let rank = varint();
    const digits = [];
    for (let base = 1; base < size - 1; base++) {
      digits.push(Number(rank % BigInt(base)));
      rank /= BigInt(base);
    }
    assert(rank === 0n && 2 <= size && size <= 21, "invalid permutation rank or size");
    const available = Array.from({length: size - 2}, (_, index) => index + 2);
    const image = [0, 1];
    for (const digit of digits.reverse()) {
      assert(digit < available.length, "invalid factoradic digit");
      image.push(available.splice(digit, 1)[0]);
    }
    assert(previous >= 0 && previous < position && !aliases.has(position), "invalid reference position");
    aliases.set(position, {previous, image, afterByte: referenceByte});
    wanted.add(previous);
  }
  assert(referenceByte === references.length, "unused reference bytes");
  assert(wanted.size === retained.size && [...wanted].every(index => retained.has(index)),
    "retained mask differs from the completed references");

  function popcount(value) {
    value -= (value >>> 1) & 0x55555555;
    value = (value & 0x33333333) + ((value >>> 2) & 0x33333333);
    return (((value + (value >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
  }
  function grow(graph, pivot, target) {
    const next = graph.slice();
    if (target === next.length) next.push(0);
    assert(target < next.length && pivot !== target && !(next[pivot] & (1 << target)),
      "expected a fresh positive edge");
    next[pivot] |= 1 << target;
    next[target] |= 1 << pivot;
    return next;
  }
  let pruningCalls = 0;
  const wordStats = {invocations:0, scans:0, oneEdge:0, erased:0, mismatches:0, maxQueue:0};
  function prune(graph, start, targets) {
    wordStats.invocations++;
    function walk(vertex, used, remaining) {
      pruningCalls++;
      const neighbors = graph[vertex] & ~used;
      if (remaining === 1) {
        wordStats.oneEdge++;
        const next = targets & ~neighbors;
        if (targets !== next) wordStats.erased++;
        targets = next;
        return;
      }
      let work = neighbors;
      let scans = 0;
      while (work && targets && scans < 22) {
        const next = 31 - Math.clz32(work);
        const mask = 1 << next;
        work ^= mask;
        scans++;
        wordStats.scans++;
        walk(next, used | mask, remaining-1);
      }
      wordStats.maxQueue = Math.max(wordStats.maxQueue, scans);
      assert(!work || !targets, "bounded neighbor sweep missed a real child");
    }
    for (const depth of [3, 7, 15]) {
      if (!targets) break;
      walk(start, 1 << start, depth);
    }
    return targets;
  }
  function groupRows(graph, labels) {
    const groups = [];
    let remaining = labels.slice();
    while (remaining.length) {
      const key = graph[remaining[0]];
      groups.push(remaining.filter(vertex => graph[vertex] === key));
      remaining = remaining.filter(vertex => graph[vertex] !== key);
    }
    return groups;
  }
  const tape = new Uint8Array(metadata("nodeCount"));
  const cache = new Map();
  const stats = {nodes: 0, expanded: 0, shortage: 0, adjacentHigh: 0, copies: 0,
    checkedAdjacencies: 0, maxDepth: 0, checkedOldEdges: 0, rejectedBatches: 0};
  let pivotBit = 0;
  let lastReference = 0;
  let lastReferenceByte = 2;
  let guardFailures = 0;
  async function visit(graph, depth) {
    const start = stats.nodes++;
    assert(start < tape.length, "too many graph nodes");
    stats.maxDepth = Math.max(stats.maxDepth, depth);
    if (start > 0 && start % 2000 === 0) {
      await onProgress({nodes: start, pivotBit, copies: stats.copies, pruningCalls});
    }
    const alias = aliases.get(start);
    if (alias) {
      tape[start] = 25;
      const old = cache.get(alias.previous);
      assert(old, "reference precedes completion at " + start);
      assert(old.length === graph.length && alias.image.length === graph.length,
        "reference order differs at " + start);
      for (let i = 0; i < old.length; i++) {
        for (let j = 0; j < old.length; j++) {
          assert(((old[i] >>> j) & 1) === ((graph[alias.image[i]] >>> alias.image[j]) & 1),
            "reference edge differs at " + start);
          stats.checkedAdjacencies++;
        }
      }
      stats.copies++;
      lastReference = start;
      lastReferenceByte = alias.afterByte;
    } else {
      const size = graph.length;
      const degrees = graph.map(popcount);
      let high = 0;
      for (let vertex = 0; vertex < size; vertex++) {
        if (degrees[vertex] >= 4) high |= 1 << vertex;
      }
      let closed = false;
      for (let vertex = 0; vertex < size; vertex++) {
        if (degrees[vertex] >= 4) {
          assert(!(graph[vertex] & 3), "unexpected marked-neighbor terminal at " + start);
          if (graph[vertex] & high) closed = true;
        }
      }
      if (closed) {
        tape[start] = 22;
        stats.adjacentHigh++;
      } else {
        const eligible = [];
        for (let vertex = 0; vertex < size; vertex++) {
          if (degrees[vertex] < (vertex < 2 ? 2 : 3)) eligible.push(vertex);
        }
        assert(eligible.length, "unexpected full-degree terminal at " + start);
        const width = eligible.length <= 1 ? 0 : 32 - Math.clz32(eligible.length - 1);
        assert(pivotBit + width <= 8 * pivots.length, "truncated pivot bits");
        const offset = Math.floor(pivotBit / 8);
        const word = pivots[offset] + ((pivots[offset + 1] || 0) << 8);
        const rank = (word >>> (pivotBit % 8)) & ((1 << width) - 1);
        pivotBit += width;
        assert(rank < eligible.length, "pivot rank exceeds eligible labels at " + start);
        const pivot = eligible[rank];
        tape[start] = pivot;
        if (pivot >= 2 && (degrees[0] < 2 || degrees[1] < 2)) guardFailures++;
        assert(pivot < 2 || (degrees[0] >= 2 && degrees[1] >= 2),
          "marksReady guard rejects the original pivot at " + start);
        const needed = (pivot < 2 ? 2 : 3) - degrees[pivot];
        const capacity = 21 - size;
        let candidates = 0;
        for (let target = 2; target < size; target++) {
          const saturated = degrees[target] >= 3 && (graph[target] & (3 | high));
          if (target !== pivot && !(graph[pivot] & (1 << target)) && !saturated) {
            candidates |= 1 << target;
          }
        }
        candidates = prune(graph, pivot, candidates);
        const labels = [];
        for (let target = 2; target < size; target++) {
          if (candidates & (1 << target)) labels.push(target);
        }
        const groups = groupRows(graph, labels);
        if (labels.length + capacity < needed) stats.shortage++;
        else stats.expanded++;
        async function choose(groupIndex, old, remaining) {
          if (groupIndex === groups.length) {
            if (remaining > capacity) return;
            let next = graph;
            for (const target of old) {
              stats.checkedOldEdges++;
              if (!(prune(next, pivot, 1 << target) & (1 << target))) {
                stats.rejectedBatches++;
                return;
              }
              next = grow(next, pivot, target);
            }
            for (let fresh = 0; fresh < remaining; fresh++) next = grow(next, pivot, next.length);
            await visit(next, depth + 1);
            return;
          }
          const group = groups[groupIndex];
          for (let count = 0; count <= Math.min(group.length, remaining); count++) {
            await choose(groupIndex + 1, old.concat(group.slice(0, count)), remaining - count);
          }
        }
        await choose(0, [], needed);
      }
    }
    if (retained.has(start)) cache.set(start, graph.slice());
  }
  await visit([0, 0], 1);
  assert(stats.nodes === tape.length, "node count differs");
  assert(stats.copies === referenceCount, "unused back-reference");
  assert(cache.size === retained.size, "some retained graph was never completed");
  assert(Math.ceil(pivotBit / 8) === pivots.length, "unused pivot bytes");
  assert(!(pivotBit % 8) || (pivots[pivots.length - 1] >>> (pivotBit % 8)) === 0,
    "nonzero pivot padding");
  const finalOffset = BigInt(pivotBit) + (BigInt(lastReferenceByte - 2) << 20n)
    + (BigInt(lastReference) << 40n);
  return {wordStats, report: {...stats, pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
})
