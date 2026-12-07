import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

const read = path => readFileSync(new URL(path, import.meta.url),"utf8");
const hash = value => createHash("sha256").update(value).digest("hex");
const receipt = JSON.parse(read("results.json"));
const original = read("../masked/replay.mjs");
const data = read("../adaptive/GraphMemoData.lean");
if (hash(original) !== receipt.original_replayer_sha256 || hash(data) !== receipt.data_sha256) throw Error("original inputs changed");

function meetSearch(g,u,initial,past,depths,policy,metrics){
 let targets=initial;
 function rows(v,used){let row=g[v]&~used;if(v===u&&past!==null)row&=past;return row;}
 for(const len of depths){
   if(!targets)break;
   const back=len===3?policy[0]:len===7?policy[1]:policy[2];
   const cache=Array.from({length:g.length},()=>[]);
   if(back>0){
     let tmp=targets&~(1<<u);
     while(tmp){const bit=tmp&-tmp;tmp^=bit;const t=31-Math.clz32(bit);
       function backwards(v,used,left){
         metrics.reverseVisits++;
         const choices=g[v]&~used&~(1<<u);
         if(left===1){let w=choices;while(w){const b=w&-w;w^=b;cache[31-Math.clz32(b)].push([used,bit]);metrics.entries++;}return;}
         let w=choices;while(w){const b=w&-w;w^=b;backwards(31-Math.clz32(b),used|b,left-1);}
       }
       backwards(t,bit,back);
     }
   }
   function forwards(v,used,left){
     metrics.pathVisits++;
     let row=rows(v,used);if(left===1){
       if(back===0){targets&=~row;return;}
       while(row&&targets){const b=row&-row;row^=b;for(const [seen,t] of cache[31-Math.clz32(b)]){metrics.pairTests++;if(!(seen&(used|b)))targets&=~t;if(!targets)break;}}
       return;
     }
     while(row&&targets){const b=1<<(31-Math.clz32(row));row^=b;forwards(31-Math.clz32(b),used|b,left-1);}
   }
   forwards(u,1<<u,len-back);
 }
 return targets;
}

function bidirectionalSearch(graph,start,targets,past,depths,policy,metrics){
  function count(x){x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return ((((x+(x>>>4))&0x0f0f0f0f)*0x1010101)>>>24);}
  function row(v){return v===start&&past!==null?graph[v]&past:graph[v];}
  function twice(left,right,used,d){
    metrics.pairVisits++;
    if(d===1)return !!(row(left)&(1<<right))&&!!(row(right)&(1<<left));
    let a=row(left)&~used,b=row(right)&~used;
    if(!a||!b)return false;
    if(d===2)return !!(a&b);
    if(d===3){
      let scan=count(a)<=count(b)?a:b,other=scan===a?b:a;
      while(scan){const bit=scan&-scan;scan^=bit;metrics.terminalReads++;if(graph[31-Math.clz32(bit)]&other)return true;}return false;
    }
    const n=count(a),m=count(b),swap=m<n;
    let choices=swap?b:a;
    while(choices){const bit=1<<(31-Math.clz32(choices));choices^=bit;const x=31-Math.clz32(bit);
      if(swap?twice(left,x,used|bit,d-1):twice(x,right,used|bit,d-1))return true;
    }
    return false;
  }
  function singles(v,used,left){
    metrics.forwardVisits++;
    let available=row(v)&~used;
    if(left===1){targets&=~available;return;}
    while(available&&targets){const b=1<<(31-Math.clz32(available));available^=b;singles(31-Math.clz32(b),used|b,left-1);}
  }
  for(const d of depths){
    if(!targets)break;
    if(d<policy.min||(past===null&&count(targets)>policy.max)){singles(start,1<<start,d);continue;}
    let tmp=targets&~(1<<start);
    while(tmp){const bit=1<<(31-Math.clz32(tmp));tmp^=bit;const t=31-Math.clz32(bit);metrics.pairCalls++;
      if(twice(start,t,bit|(1<<start),d))targets^=bit;
    }
  }
  return targets;
}

function twinsSearch(graph,start,targets,past,depths,policy,metrics){
  function count(x){x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return ((((x+(x>>>4))&0x0f0f0f0f)*0x1010101)>>>24);}
  function row(v){return v===start&&past!==null?graph[v]&past:graph[v];}
  function twice(left,right,used,d){
    metrics.pairVisits++;
    if(d===1)return !!(row(left)&(1<<right))&&!!(row(right)&(1<<left));
    let a=row(left)&~used,b=row(right)&~used;
    if(!a||!b)return false;
    if(d===2)return !!(a&b);
    if(d===3){
      let scan=count(a)<=count(b)?a:b,other=scan===a?b:a;
      while(scan){const bit=scan&-scan;scan^=bit;metrics.terminalReads++;if(graph[31-Math.clz32(bit)]&other)return true;}return false;
    }
    const n=count(a),m=count(b),swap=m<n;
    let choices=swap?b:a;const seen=[];
    while(choices){const bit=1<<(31-Math.clz32(choices));choices^=bit;const x=31-Math.clz32(bit);
      if(policy.inner&&seen.includes(graph[x])){metrics.twins++;continue;}seen.push(graph[x]);
      if(swap?twice(left,x,used|bit,d-1):twice(x,right,used|bit,d-1))return true;
    }
    return false;
  }
  function singles(v,used,left){
    metrics.forwardVisits++;
    let available=row(v)&~used;
    if(left===1){targets&=~available;return;}
    while(available&&targets){const b=1<<(31-Math.clz32(available));available^=b;singles(31-Math.clz32(b),used|b,left-1);}
  }
  for(const d of depths){
    if(!targets)break;
    if(d<policy.min||(past===null&&count(targets)>policy.max)){singles(start,1<<start,d);continue;}
    let tmp=targets&~(1<<start);
    while(tmp){const bit=1<<(31-Math.clz32(tmp));tmp^=bit;const t=31-Math.clz32(bit);metrics.pairCalls++;
      let same=bit;if(policy.outer&&past===null){let rest=tmp;while(rest){const z=rest&-rest;rest^=z;if(graph[t]===graph[31-Math.clz32(z)]){same|=z;tmp^=z;metrics.outerTwins++;}}}
      if(twice(start,t,bit|(1<<start),d))targets^=same;
    }
  }
  return targets;
}

function interiorSearch(g,start,targets,past,depths,policy,metrics){
  const count=v=>{v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xf0f0f0f)*0x1010101>>>24;};
  let initial=0;for(let i=0;i<g.length;i++){const r=g[i];if(r&(r-1))initial|=1<<i;}
  function walk(v,used,d,interior){
    metrics.visits++;
    let row=g[v]&~used;if(v===start&&past!==null)row&=past;
    if(d===1){targets&=~row;return;}
    if(policy.capacity&&d>=policy.minimum&&count(interior)<d-1){metrics.capacityStops++;return;}
    if(policy.ban)row&=interior;
    let nextMask=interior;
    if(policy.tight&&d>=policy.minimum){
      // On expansion, v ceases to be usable even as the current endpoint.
      // Every previously interior-eligible neighbor may now have fewer than two remaining edges.
      let check=g[v]&nextMask;
      while(check){const b=check&-check;check^=b;const w=31-Math.clz32(b),remaining=g[w]&~used;metrics.updates++;
        if(!(remaining&(remaining-1)))nextMask^=b;}
    }
    while(row&&targets){const b=1<<(31-Math.clz32(row));row^=b;walk(31-Math.clz32(b),used|b,d-1,nextMask&~b);}
  }
  for(const d of depths)if(targets)walk(start,1<<start,d,initial&~(1<<start));
  return targets;
}

function orderingSearch(g,u,targets,past,depths,policy,stats){
  let dense=0,interior=0;for(let i=0;i<g.length;i++){const r=g[i],q=r&(r-1);if(q)interior|=1<<i;if(q&(q-1))dense|=1<<i;}
  function walk(v,used,depth){
    stats.visits++;
    let row=g[v]&~used;if(v===u&&past!==null)row&=past;
    if(depth===1){targets&=~row;return;}
    if(policy.trim)row&=interior;
    const high=policy.preference?row&dense:0;
    let blocks=high?[high,row&~high]:[row];
    for(let k=0;k<blocks.length;k++){row=blocks[k];while(row&&targets){
      const low=policy.order===1||(policy.order===2&&depth%2===0)||(policy.order===3&&depth%2!==0);
      const b=low?row&-row:1<<(31-Math.clz32(row));row^=b;walk(31-Math.clz32(b),used|b,depth-1);
    }}
  }
  for(const d of depths)if(targets)walk(u,1<<u,d);return targets;
}

function corridorSearch(graph,start,targets,past,depths,policy,metrics){
  function count(x){x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return ((((x+(x>>>4))&0x0f0f0f0f)*0x1010101)>>>24);}
  function row(v){return v===start&&past!==null?graph[v]&past:graph[v];}
  let support=0;
  function twice(left,right,used,d){
    metrics.pairVisits++;
    if(d===1)return !!(row(left)&(1<<right))&&!!(row(right)&(1<<left));
    let good=support&~used; if(policy.dynamic&&d>=policy.threshold){let live=good|(1<<left)|(1<<right),q=good;while(q){const bit=q&-q;q^=bit;const v=31-Math.clz32(bit),neighbors=graph[v]&live;metrics.trimTests++;if(!(neighbors&(neighbors-1))){live^=bit;good^=bit;q|=neighbors&good;}}if(count(good)<d-1){metrics.capacityStops++;return false;}}
    let a=row(left)&good,b=row(right)&good;
    if(!a||!b)return false;
    if(d===2)return !!(a&b);
    if(d===3){
      let scan=count(a)<=count(b)?a:b,other=scan===a?b:a;
      while(scan){const bit=scan&-scan;scan^=bit;metrics.terminalReads++;if(graph[31-Math.clz32(bit)]&other)return true;}return false;
    }
    const n=count(a),m=count(b),swap=m<n;
    let choices=swap?b:a;const seen=[];
    while(choices){const bit=1<<(31-Math.clz32(choices));choices^=bit;const x=31-Math.clz32(bit);
      if(policy.inner&&seen.includes(graph[x])){metrics.twins++;continue;}seen.push(graph[x]);
      if(swap?twice(left,x,used|bit,d-1):twice(x,right,used|bit,d-1))return true;
    }
    return false;
  }
  function singles(v,used,left){
    metrics.forwardVisits++;
    let available=row(v)&~used;
    if(left===1){targets&=~available;return;}
    while(available&&targets){const b=1<<(31-Math.clz32(available));available^=b;singles(31-Math.clz32(b),used|b,left-1);}
  }
  for(const d of depths){
    if(!targets)break;
    if(d<policy.min||(past===null&&count(targets)>policy.max)){singles(start,1<<start,d);continue;}
    let tmp=targets&~(1<<start);
    while(tmp){const bit=1<<(31-Math.clz32(tmp));tmp^=bit;const t=31-Math.clz32(bit);metrics.pairCalls++;
      let same=bit;if(policy.outer&&past===null){let rest=tmp;while(rest){const z=rest&-rest;rest^=z;if(graph[t]===graph[31-Math.clz32(z)]){same|=z;tmp^=z;metrics.outerTwins++;}}}
      support=(1<<graph.length)-1;if(policy.peel&&d>=policy.threshold){let q=support&~(bit|(1<<start));while(q){const b=q&-q;q^=b;const v=31-Math.clz32(b),near=graph[v]&support;metrics.trimTests++;if(!(near&(near-1))){support^=b;q|=near&support&~(bit|(1<<start));}}if(count(support)<d+1){metrics.capacityStops++;continue;}}
      if(twice(start,t,bit|(1<<start),d))targets^=same;
    }
  }
  return targets;
}

async function replaySeed(source, root, algorithm, policy, metrics, onProgress = async () => {}) {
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
  let directRows=0; let pruningCalls=0; let currentNode=0;
  let denseRowTests=0; let sparseRowEntries=0; let expandedRows=0;
  const hint = source.match(/noncomputable def longMask : Nat := 0x([0-9a-f]+)/);
  assert(hint, "missing path-depth advice");
  const byteHints=[];
  for (let i=hint[1].length; i>0; i-=2) byteHints.push(parseInt(hint[1].slice(Math.max(0,i-2),i),16));
  function prune(graph,start,targets,allowedStart=null) {
    const long=(byteHints[Math.floor(currentNode/8)] & (1 << (currentNode%8)))!==0;
    return algorithm(graph,start,targets,allowedStart,long?[3,7,15]:[3,7],policy,metrics);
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
  return {directRows,firstGuardSkips,residualGuards,expandedRows,denseRowTests,sparseRowEntries,report: {...stats, pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
}


const algorithms={meet:meetSearch,bidirectional:bidirectionalSearch,twins:twinsSearch,interior:interiorSearch,ordering:orderingSearch,corridor:corridorSearch};
const selection=process.argv[2];
if(selection && !(selection in algorithms))throw Error("unknown search strategy");
const rows=receipt.variants.filter(row=>!selection||row.method===selection);
for(const row of rows){
  const counters=Object.fromEntries(Object.keys(row.counters).map(key=>[key,0]));
  const actual=await replaySeed(data,[0,0],algorithms[row.method],row.policy,counters);
  const digest=hash([...actual.tape].join(","));
  if(digest!==receipt.tape_sha256||actual.report.finalOffset!==receipt.final_offset||actual.report.nodes!==receipt.nodes)throw Error("complete physical traversal differs");
  for(const [key,value] of Object.entries(row.counters))if(counters[key]!==value)throw Error(row.method+" changed "+key);
  console.log(JSON.stringify({method:row.method,policy:row.policy,counters,distinct_nodes:actual.report.nodes,physical_tape_sha256:digest}));
}
