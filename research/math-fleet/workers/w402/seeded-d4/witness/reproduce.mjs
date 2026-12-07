import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function makeData(g){const chunks=[];for(let i=0;i<g.pivotBytes.length;i+=1024){chunks.push("0x"+g.pivotBytes.slice(i,i+1024).reverse().map(b=>b.toString(16).padStart(2,"0")).join(""))}return ["def chunkBytes : Nat := 1024","def pivotBytes : Nat := "+g.pivotBytes.length,"def referenceBytes : Nat := 2","def nodeCount : Nat := "+g.stats.nodes,"noncomputable def pivotWord (i : Nat) : Nat := "+chunks.join("\n"),"noncomputable def referenceWord (_ : Nat) : Nat := 0x0080","noncomputable def retainedMask : Nat := 0x0"].join("\n")}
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
  const records=[]; let active=0;
  let pruningCalls = 0;
  function prune(graph, start, targets, allowedStart = null) {
    const found=[];
    function walk(vertex, used, remaining,path) {
      pruningCalls++;
      if (remaining === 0) {
        if(targets & (1<<vertex))found.push({target:vertex,path:path.slice()});
        targets &= ~(1 << vertex);
        return;
      }
      let neighbors = (vertex === start && allowedStart !== null ? graph[vertex] & allowedStart : graph[vertex]) & ~used;
      while (neighbors && targets) {
        const flag = neighbors & -neighbors;
        const next = 31 - Math.clz32(flag);
        neighbors ^= flag;
        walk(next, used | flag, remaining - 1,path.concat(next));
      }
    }
    for (const depth of [3, 7, 15]) {
      if (!targets) break;
      walk(start, 1 << start, depth,[start]);
    }
    const phase=allowedStart===null?0:32-Math.clz32(allowedStart);
    if(allowedStart!==null&&((allowedStart-1)&allowedStart))throw Error('multiple previous labels');
    records.push({position:active,phase,start,rows:graph.slice(),found});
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
  let firstGuardSkips = 0;
  let residualGuards = 0;
  async function visit(graph, depth) {
    const start = stats.nodes++; active=start;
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
          if (groupIndex === groups.length) {active=start;
            if (remaining > capacity) return;
            let next = graph;
            let previous = 0;
            for (let index=0;index<old.length;index++) {
              const target=old[index];
              stats.checkedOldEdges++;
              if(index===0)firstGuardSkips++;else residualGuards++;
              if (index!==0 && !(prune(next, pivot, 1 << target, previous) & (1 << target))) {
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
  return {records,firstGuardSkips,residualGuards,report: {...stats, pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
}

function pack(records,n){const nodes=Array.from({length:n},()=>new Map());for(const q of records){const phases=nodes[q.position];if(!phases.has(q.phase))phases.set(q.phase,new Map());const targets=phases.get(q.phase);for(const row of q.found){const old=targets.get(row.target);if(old&&JSON.stringify(old)!==JSON.stringify(row.path))throw Error("inconsistent shared witness");targets.set(row.target,row.path)}}
const offsets=[],bytes=[];let unique=0;for(const groups of nodes){const o=bytes.length;offsets.push(o&255,o>>>8&255,o>>>16&255);
for(const [phase,targets]of [...groups.entries()].sort((a,b)=>a[0]-b[0])){if(!targets.size)continue;const chunk=[];for(const [target,path]of [...targets.entries()].sort((a,b)=>a[0]-b[0])){const int=path.slice(1,-1),h=[4,8,16].indexOf(path.length);if(h<0)throw Error("bad length");chunk.push(32*h+target);let code=0n;for(let i=0;i<int.length;i++)code|=BigInt(int[i])<<BigInt(5*i);for(let i=0;i<Math.ceil(int.length*5/8);i++){chunk.push(Number(code&255n));code>>=8n}unique++}if(chunk.length>255)throw Error("phase block overflow "+chunk.length);bytes.push(phase,chunk.length,...chunk)}bytes.push(255)}return {offsets,bytes,unique}}
const chunkTable = (name,bytes)=>{const arr=[];for(let i=0;i<bytes.length;i+=1024)arr.push("0x"+bytes.slice(i,i+1024).reverse().map(v=>v.toString(16).padStart(2,"0")).join(""));function code(i,j,sp){if(j-i===1)return arr[i];const m=Math.floor((i+j)/2);return "if index < "+m+" then\n"+sp+"  "+code(i,m,sp+"  ")+"\n"+sp+"else\n"+sp+"  "+code(m,j,sp+"  ")}return `def ${name} (index : Nat) : Nat :=\n  if index < ${arr.length} then\n    `+code(0,arr.length,"    ")+"\n  else 0\n"};
async function replayCertified(source, root, offsets, bytes, onProgress = async () => {}) {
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
  let pruningCalls=0; let active=0; let pathEdges=0,validatedPaths=0,witnessQueries=0,scannedEntries=0;
  function lookup(node,phase,target,pivot){
    const o=node*3;let pos=offsets[o]+256*offsets[o+1]+65536*offsets[o+2];
    for(let remaining=23;remaining>0;remaining--){
      const kind=bytes[pos];if(kind===255||kind>phase)return null;
      const len=bytes[pos+1];if(kind!==phase){pos+=2+len;continue;}
      let i=pos+2, end=i+len;
      while(i<end){
        scannedEntries++;const tag=bytes[i++],label=tag%32,r=tag>>5;
        const inner=[2,6,14][r],size=Math.ceil(5*inner/8);
        if(label>target)return null;
        if(label===target){let packed=0n;for(let k=size-1;k>=0;k--)packed=256n*packed+BigInt(bytes[i+k]);
          const path=[pivot];for(let k=0;k<inner;k++){path.push(Number(packed%32n));packed/=32n;}path.push(target);return path;}
        i+=size;
      }
      return null;
    }
    throw Error("too many phase records");
  }
  function prune(graph,pivot,targets,prior=null){
    const phase=prior===null?0:32-Math.clz32(prior);const original=targets;
    let q=original;while(q){const bit=q&-q;q^=bit;const target=31-Math.clz32(bit);witnessQueries++;
      const path=lookup(active,phase,target,pivot);if(!path)continue;
      if(![4,8,16].includes(path.length)||new Set(path).size!==path.length||path.some(x=>x<0||x>=graph.length))continue;
      let okay=true;for(let i=1;i<path.length;i++){pathEdges++;if(!(graph[path[i-1]]&(1<<path[i])))okay=false;}
      if(okay){targets&=~bit;validatedPaths++;}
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
  let firstGuardSkips = 0;
  let residualGuards = 0;
  async function visit(graph, depth) {
    const start = stats.nodes++; active=start;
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
          if (groupIndex === groups.length) { active=start;
            if (remaining > capacity) return;
            let next = graph;
            let previous = 0;
            for (let index=0;index<old.length;index++) {
              const target=old[index];
              stats.checkedOldEdges++;
              if(index===0)firstGuardSkips++;else residualGuards++;
              if (index!==0 && !(prune(next, pivot, 1 << target, previous) & (1 << target))) {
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
  return {firstGuardSkips,residualGuards,report: {...stats,pathEdges,validatedPaths,witnessQueries,scannedEntries,pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
}


const certificate = JSON.parse(readFileSync(new URL("../diagram2139.json",import.meta.url),"utf8"));
const guideInput = makeData({pivotBytes:certificate.pivotBytes,stats:certificate.statistics});
const physical = await replaySeed(guideInput,certificate.root);
if (!certificate.expectedTape.every((op,i)=>op===physical.tape[i])) throw Error("physical tape differs");
for (const query of physical.records) {
  for(const witness of query.found){
    const labels=witness.path;
    if(![4,8,16].includes(labels.length)||labels[0]!==query.start||labels.at(-1)!==witness.target
        ||new Set(labels).size!==labels.length || labels.some(v=>v<0||v>=query.rows.length))throw Error("invalid simple ring");
    for(let i=1;i<labels.length;i++)if(!(query.rows[labels[i-1]] & (1<<labels[i])))throw Error("missing physical edge");
  }
}
const data = pack(physical.records,1434);
const table = "import WitnessBytes\n\n/-! Packed positive simple-path witnesses for the original 1,434-node diagram. -/\nnamespace W402.WitnessBytes.Diagram2139\n\n"+chunkTable("offsetsWord",data.offsets)+"\n"+chunkTable("dataWord",data.bytes)+"\nend W402.WitnessBytes.Diagram2139\n";
if(table!==readFileSync(new URL("WitnessData2139.lean",import.meta.url),"utf8"))throw Error("Lean certificate words differ");
const checked=await replayCertified(guideInput,certificate.root,data.offsets,data.bytes);
if (!certificate.expectedTape.every((op,i)=>op===checked.tape[i]) || checked.report.nodes!==1434 || checked.report.finalOffset!=="4164")throw Error("positive-witness tree differs");
console.log(JSON.stringify({certificateSHA256:createHash("sha256").update(table).digest("hex"),offsetBytes:data.offsets.length,dataBytes:data.bytes.length,originalPathSearchCalls:physical.report.pruningCalls,...checked.report}));
