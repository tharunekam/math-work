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
  function prune(graph, start, targets) {
    function walk(vertex, used, remaining) {
      pruningCalls++;
      if (remaining === 0) {
        targets &= ~(1 << vertex);
        return;
      }
      let neighbors = graph[vertex] & ~used;
      while (neighbors && targets) {
        const flag = neighbors & -neighbors;
        const next = 31 - Math.clz32(flag);
        neighbors ^= flag;
        walk(next, used | flag, remaining - 1);
      }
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

  function readerByte(words, position) {
    return position < words.length ? BigInt(words[position]) : 0n;
  }
  function readerVarint(words, fuel, position) {
    if (!fuel) return null;
    const digit = readerByte(words, position);
    if (digit < 128n) return [digit, position + 1];
    const next = readerVarint(words, fuel - 1, position + 1);
    return next && [digit % 128n + 128n * next[0], next[1]];
  }
  function factorial(n) {
    let out = 1n;
    for (let i = 1; i <= n; i++) out *= BigInt(i);
    return out;
  }
  function readerImage(size, rank) {
    const available = Array.from({length: size - 2}, (_, v) => v + 2);
    let scale = factorial(size - 2);
    let shift = 10n;
    let packed = 32n;
    for (let fuel = size - 2; fuel > 0; fuel--) {
      const divisor = scale / BigInt(fuel);
      const chosen = Number(rank / divisor);
      if (chosen >= available.length) return null;
      const [vertex] = available.splice(chosen, 1);
      packed += BigInt(vertex) << shift;
      rank %= divisor;
      scale = divisor;
      shift += 5n;
    }
    return Array.from({length:size}, (_, v) => Number((packed >> BigInt(5 * v)) & 31n));
  }
  const readerAudit = {positions:0, aliases:0, ranks:0, cursorRoundtrips:0, maxPivotBits:0,
    maxReferenceOffset:0, maxPrevious:0, maxGraphOrder:0, absentAliasAfterEnd:0};
  function auditDecode(position, graph, alias) {
    const referenceOffset = lastReferenceByte - 2;
    const packed = BigInt(pivotBit) + (BigInt(referenceOffset) << 20n) + (BigInt(lastReference) << 40n);
    assert(Number(packed & 1048575n) === pivotBit &&
      Number((packed >> 20n) & 1048575n) === referenceOffset &&
      Number(packed >> 40n) === lastReference, "packed cursor roundtrip differs at "+position);
    readerAudit.cursorRoundtrips++;
    readerAudit.maxPivotBits=Math.max(readerAudit.maxPivotBits,pivotBit);
    readerAudit.maxReferenceOffset=Math.max(readerAudit.maxReferenceOffset,referenceOffset);
    readerAudit.maxPrevious=Math.max(readerAudit.maxPrevious,lastReference);
    readerAudit.maxGraphOrder=Math.max(readerAudit.maxGraphOrder,graph.length);
    const d=readerVarint(references,10,referenceOffset+2);
    assert(d, "actual Lean delta decoder would reject at "+position);
    const tagged=BigInt(position)===BigInt(lastReference)+d[0];
    assert(tagged===Boolean(alias),"actual Lean reference tag differs at "+position);
    if(referenceOffset+2>=references.length)readerAudit.absentAliasAfterEnd++;
    readerAudit.positions++;
    if (tagged) {
      const dist=readerVarint(references,10,d[1]);
      const size=dist&&readerVarint(references,10,dist[1]);
      const rank=size&&readerVarint(references,10,size[1]);
      assert(rank && size[0]<=21n, "actual Lean reference metadata rejects at "+position);
      const image=readerImage(Number(size[0]),rank[0]);
      assert(image && JSON.stringify(image)===JSON.stringify(alias.image) && Number(BigInt(position)-dist[0])===alias.previous && rank[1]===alias.afterByte,
        "actual Lean reference source, image, or cursor differs at "+position);
      readerAudit.aliases++;
    }
  }

  async function visit(graph, depth) {
    const start = stats.nodes++;
    assert(start < tape.length, "too many graph nodes");
    stats.maxDepth = Math.max(stats.maxDepth, depth);
    if (start > 0 && start % 2000 === 0) {
      await onProgress({nodes: start, pivotBit, copies: stats.copies, pruningCalls});
    }
    const alias = aliases.get(start);
    auditDecode(start, graph, alias);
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
        const pivotWidth = eligible.length<=1?0:Math.floor(Math.log2(eligible.length-1))+1;
        const readerBits=readerByte(pivots,offset)+(readerByte(pivots,offset+1)<<8n);
        const checkedRank=Number((readerBits>>BigInt((pivotBit-width)%8))&((1n<<BigInt(pivotWidth))-1n));
        assert(pivotWidth===width && checkedRank===rank, "actual Lean pivot reader differs");
        readerAudit.ranks++;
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
  return {readerAudit, report: {...stats, pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
})
