import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

async function replaySeed(source, root, onProgress = async () => {}) {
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
  const referenceCount = metadata("referenceCount");assert(varint()===0n,"reserved two-byte header");
  assert(referenceByte === 2, "unexpected original header length");
  const aliases = new Map();
  const wanted = new Set();
  let position = 0;
  for (let index = 0; index < referenceCount; index++) {
    position += Number(varint());
    const previous = position - Number(varint());
    const orientedRank=varint();
    assert(previous >= 0 && previous < position && !aliases.has(position), "invalid reference position");
    aliases.set(position, {previous, orientedRank, afterByte: referenceByte});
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
  let pruningCalls=0; let currentNode=0;
  let denseRowTests=0; let sparseRowEntries=0; let expandedRows=0;
  const hint = source.match(/noncomputable def longMask : Nat := 0x([0-9a-f]+)/);
  assert(hint, "missing path-depth advice");
  const byteHints=[];
  for (let i=hint[1].length; i>0; i-=2) byteHints.push(parseInt(hint[1].slice(Math.max(0,i-2),i),16));
  function prune(graph, start, targets, allowedStart = null) {
    function walk(vertex, used, remaining) {
      pruningCalls++;
      if (remaining === 0) {
        targets &= ~(1 << vertex);
        return;
      }
      expandedRows++; denseRowTests+=graph.length; sparseRowEntries+=popcount(graph[vertex]);
      const labels = [];
      let mask = graph[vertex] & ((1 << graph.length)-1);
      for (let fuel = graph.length; mask && fuel; fuel--) {
        const top = 31 - Math.clz32(mask);
        if (!(mask & (1 << top))) throw Error("log2 did not name a positive row bit");
        labels.push(top);
        mask ^= 1 << top;
      }
      if (mask) throw Error("row traversal ran out of fuel");
      for (let index = labels.length-1; index >= 0 && targets; index--) {
        const next = labels[index];
        const flag = 1 << next;
        if (!(used & flag) && !(vertex === start && allowedStart !== null && !(allowedStart & flag))) {
          walk(next, used | flag, remaining-1);
        }
      }
    }
    for (const depth of [3, 7, 15]) {
      if (!targets) break;
      if (depth===15 && !(byteHints[Math.floor(currentNode/8)] & (1 << (currentNode%8)))) continue;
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
  const stats = {imageInsertions:0,sparseCopyEdges:0,sparseCopyRows:0,nodes: 0, expanded: 0, shortage: 0, adjacentHigh: 0, copies: 0,
    checkedAdjacencies: 0, maxDepth: 0, checkedOldEdges: 0, rejectedBatches: 0};
  let pivotBit = 0;
  let lastReference = 0;
  let lastReferenceByte = 2;
  let guardFailures = 0;
  let firstGuardSkips = 0;
  let residualGuards = 0;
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
      const size=graph.length, digits=[];
      let rank=alias.orientedRank/2n;
      for(let radix=1;radix<size-1;radix++){digits.push(Number(rank%BigInt(radix)));rank/=BigInt(radix);}
      assert(rank===0n,"permutation rank outside current board");
      const left=Array.from({length:size-2},(_,k)=>k+2);
      alias.image=alias.orientedRank%2n===1n?[1,0]:[0,1];
      for(const digit of digits.reverse()){assert(digit<left.length,"invalid digit");alias.image.push(left.splice(digit,1)[0]);}
      assert(old.length === graph.length && alias.image.length === graph.length,
        "reference order differs at " + start);
      for (let i = 0; i < old.length; i++) {
        for (let j = 0; j < old.length; j++) {
          assert(((old[i] >>> j) & 1) === ((graph[alias.image[i]] >>> alias.image[j]) & 1),
            "reference edge differs at " + start);
          stats.checkedAdjacencies++;
        }
      }
      let seenImages = 0;
      for (let i=0; i<old.length; i++) {
        const named = alias.image[i];
        assert(Number.isInteger(named) && named >= 0 && named < graph.length, "image outside board");
        assert(!(seenImages & (1 << named)), "image repeated");
        seenImages |= 1 << named;
        stats.imageInsertions++;
      }
      for(let i=0; i<22; i++) {
        let row = old[i] || 0;
        let fuel=22;
        while(row && fuel>0) {
          const j=31-Math.clz32(row);
          assert(i<old.length && j<old.length && (graph[alias.image[i]] & (1<<alias.image[j])),
            "positive sparse edge was not preserved");
          row &= ~(1 << j);
          fuel--;
          stats.sparseCopyEdges++;
        }
        assert(row===0,"positive row exceeded fuel");
        stats.sparseCopyRows++;
      }
      assert((alias.image[0]===0 && alias.image[1]===1) || (alias.image[0]===1 && alias.image[1]===0),
        "marked image is neither permitted orientation");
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
        currentNode=start; candidates = prune(graph, pivot, candidates);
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
            let previous = 0;
            for (let index=0;index<old.length;index++) {
              const target=old[index];
              stats.checkedOldEdges++;
              if(index===0)firstGuardSkips++;else residualGuards++;
              currentNode=start; if (index!==0 && !(prune(next, pivot, 1 << target, previous) & (1 << target))) {
                stats.rejectedBatches++;
                return;
              }
              previous |= 1 << target;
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
  await visit(root.slice(), 1);
  assert(stats.nodes === tape.length, "node count differs");
  assert(stats.copies === referenceCount, "unused back-reference");
  assert(cache.size === retained.size, "some retained graph was never completed");
  assert(Math.ceil(pivotBit / 8) === pivots.length, "unused pivot bytes");
  assert(!(pivotBit % 8) || (pivots[pivots.length - 1] >>> (pivotBit % 8)) === 0,
    "nonzero pivot padding");
  const finalOffset = BigInt(pivotBit) + (BigInt(lastReferenceByte - 2) << 20n)
    + (BigInt(lastReference) << 40n);
  return {firstGuardSkips,residualGuards,expandedRows,denseRowTests,sparseRowEntries,report: {...stats, pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
}

const sha = value => createHash("sha256").update(value).digest("hex");
const source = readFileSync(new URL("../GraphMemoData.lean", import.meta.url), "utf8");
const expected = JSON.parse(readFileSync(new URL("./positive-copies.json", import.meta.url), "utf8"));
if (sha(source) !== expected.data_sha256) throw Error("graph source identity changed");
const checked = await replaySeed(source, [0,0]);
for (const [name, value] of Object.entries(expected.report)) {
  if (checked.report[name] !== value) throw Error("physical graph replay differs at " + name);
}
if (sha(Array.from(checked.tape).join(",")) !== expected.tape_sha256) throw Error("preorder differs");
console.log(JSON.stringify(checked.report));
