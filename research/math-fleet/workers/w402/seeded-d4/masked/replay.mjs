import { readFileSync } from "node:fs";
const seed=JSON.parse(readFileSync(new URL("../diagram2139.json",import.meta.url),"utf8"));
function solveSeed(pattern,options={}){
 const limit=options.maxNodes??250000,method=options.method??"narrow",maxVertices=21,clipped=options.cap??Infinity;
 const pop=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 const firstBit=x=>31-Math.clz32(x&-x);
 const root=Array(pattern.order).fill(0);
 for(const [u,v] of pattern.edges){if(!(v>=0&&v<u&&u<root.length)||root[u]&(1<<v))throw Error("invalid seed edge");root[u]|=1<<v;root[v]|=1<<u;}
 const grow=(g,u,v)=>{const n=g.slice();if(v===n.length)n.push(0);n[u]|=1<<v;n[v]|=1<<u;return n;};
 const stats={nodes:0,expanded:0,highPair:0,shortage:0,pruneCalls:0,rejectedPairs:0,maxDepth:0,maxBranch:0,pivots:0,positiveFull:0};
 const bits=[],tape=[],increment=[];
 let prev=0,byte=0,shift=0;
 const tick=(rank,width)=>{for(let i=0;i<width;i++){byte|=((rank>>>i)&1)<<shift;if(++shift===8){bits.push(byte);byte=0;shift=0;}}};
 function prune(g,u,targets,previous=null){
  function walk(v,used,rem){
   stats.pruneCalls++;
   if(rem===0){targets &= ~(1<<v);return;}
   let candidates=(previous!==null&&v===u?g[v]&previous:g[v])&~used;
   while(candidates&&targets){const flag=candidates&-candidates;candidates^=flag;walk(31-Math.clz32(flag),used|flag,rem-1);}
  }
  for(const d of [3,7,15]){if(!targets)break;walk(u,1<<u,d);}
  return targets;
 }
 function domain(g,deg,high,u,exact){
  let eligible=0,unsaturated=0;
  for(let w=2;w<g.length;w++){if(w!==u&&!(g[u]&(1<<w))&&!(deg[w]>=3&&(g[w]&(3|high)))){eligible|=1<<w;unsaturated++;}}
  const allowed=exact?prune(g,u,eligible):eligible;
  const groups=[],byRow=new Map();
  for(let w=2;w<g.length;w++)if(allowed&(1<<w)){
   let group=byRow.get(g[w]);if(!group){group=[];byRow.set(g[w],group);groups.push(group);}group.push(w);
  }
  const need=(u<2?2:3)-deg[u],room=maxVertices-g.length;
  let ways=[1,...new Array(need).fill(0)];
  for(const group of groups){
   const next=new Array(need+1).fill(0);
   for(let i=0;i<=need;i++)for(let k=0;k<=Math.min(group.length,need-i);k++)next[i+k]+=ways[i];
   ways=next;
  }
  let estimated=0;
  for(let k=Math.max(0,need-room);k<=need;k++)estimated+=ways[k];
  return {u,need,room,groups,allowed,estimated,unsaturated};
 }
 const caches=Array.from({length:(options.horizon??2)+1},()=>new Map());
 function least(g,depth,cutoff){
  if(depth===0)return 1;
  const cache=caches[depth],key=g.join(",");if(cache.has(key))return cache.get(key);
  const degrees=g.map(pop);let high=0;
  for(let i=0;i<g.length;i++)if(degrees[i]>=4)high|=1<<i;
  if(g.some((row,i)=>degrees[i]>=4&&(row&high)))return 1;
  const choices=[];for(let i=0;i<g.length;i++)if(degrees[i]<(i<2?2:3)&&(i<2||(degrees[0]>=2&&degrees[1]>=2)))choices.push(domain(g,degrees,high,i,true));
  choices.sort((a,b)=>a.estimated-b.estimated||a.u-b.u);
  let best=cutoff;
  for(const d of choices){const found=1+assess(g,d,depth-1,best-1);if(found<best){best=found;if(best===1)break;}}
  if(best<cutoff)cache.set(key,best);
  return best;
 }
 function assess(g,d,depth,cutoff){
  let score=0;
  function expand(i,old,remaining){
   if(score>=cutoff)return;
   if(i<d.groups.length){
    const group=d.groups[i];for(let k=0;k<=Math.min(group.length,remaining);k++)expand(i+1,old.concat(group.slice(0,k)),remaining-k);
   }else if(remaining<=d.room){
    let next=g,past=0;for(const v of old){if(past&&!prune(next,d.u,1<<v,past))return;next=grow(next,d.u,v);past|=1<<v;}
    for(let i=0;i<remaining;i++)next=grow(next,d.u,next.length);
    score+=least(next,depth,cutoff-score);
   }
  }
  expand(0,[],d.need);return score;
 }
 function visit(g,depth){
  if(++stats.nodes>limit)throw Error("node budget");
  stats.maxDepth=Math.max(stats.maxDepth,depth);
  const deg=g.map(pop);
  let high=0;
  for(let i=0;i<g.length;i++)if(deg[i]>=4)high|=1<<i;
  if(g.some((row,i)=>deg[i]>=4&&(row&high))){stats.highPair++;tape.push(22);return;}
  const eligible=[];
  for(let i=0;i<g.length;i++)if(deg[i]<(i<2?2:3))eligible.push(i);
  if(!eligible.length){stats.positiveFull++;throw Error("surviving graph "+JSON.stringify(g));}
  const permitted=eligible.filter(v=>v<2||(deg[0]>=2&&deg[1]>=2));
  const choices = permitted.map(u=>domain(g,deg,high,u,true)).sort((a,b)=>a.estimated-b.estimated||a.u-b.u);
  let selected=null,best=Infinity;
  const horizon=options.horizon??2;
  for (const d of choices){
    const value=assess(g,d,horizon-1,best);
    if(value<best){best=value;selected=d;if(!best)break;}
  }
  if(!selected)throw Error("missing pivot");
  const {u,need,room,groups}=selected;
  tape.push(u);stats.pivots++;
  const x=eligible.indexOf(u),w=eligible.length<=1?0:32-Math.clz32(eligible.length-1);
  tick(x,w);increment.push(w);
  let children=0;
  function choose(index,old,remaining){
   if(index===groups.length){
    if(remaining>room)return;
    let next=g,past=0;
    for(const target of old){
     if(past&&!prune(next,u,1<<target,past)){stats.rejectedPairs++;return;}
     next=grow(next,u,target);past|=1<<target;
    }
    for(let fresh=0;fresh<remaining;fresh++)next=grow(next,u,next.length);
    if(++children>clipped)throw Error("branch budget");
    visit(next,depth+1);
    return;
   }
   const group=groups[index];
   for(let k=0;k<=Math.min(group.length,remaining);k++)choose(index+1,old.concat(group.slice(0,k)),remaining-k);
  }
  choose(0,[],need);
  if(children){stats.expanded++;stats.maxBranch=Math.max(stats.maxBranch,children);}else stats.shortage++;
 }
 let failure=null;
 try{visit(root,1);}catch(e){failure=String(e);}
 const pivotBits=bits.length*8+shift;if(shift)bits.push(byte);
 return {pattern,method,stats,pivotBits,pivotBytes:bits,tape,success:failure===null,failure,root};
}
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
  const helpful=new Set(); let currentNode=0; let directRows=0,expandedRows=0,sparseRowEntries=0; let pruningCalls = 0;
  function prune(graph, start, targets, allowedStart = null) {
    function walk(vertex,used,remaining) {
      pruningCalls++;
      if(remaining===0){targets &= ~(1<<vertex);return;}
      let row=graph[vertex];
      if(vertex===start && allowedStart!==null)row &= allowedStart;
      row ^= (row&used);
      expandedRows++;
      if(remaining===1){targets ^= (targets & row);directRows++;return;}
      for(let fuel=22;row&&targets&&fuel;fuel--){
        const next=31-Math.clz32(row), bit=1<<next;
        if(!(row&bit))throw Error("log2 named a missing bit");
        row ^= bit;
        sparseRowEntries++;
        walk(next,used|bit,remaining-1);
      }
    }
    for (const depth of [3, 7, 15]) {
      if (!targets) break;
      if(depth===15 && !((0x3f041c1f7c00e00020000006e9efffc170e0f0000298000148202067800043e73c0098567503e8123f6bbfffe6f7fffbff7fffe3ef801fef7fbb7f9a4f00f1e9dffbfbdffe7ffdbdfffeffdffff9d4dfdf0fe7e401fb727be9ffbf7ddb7f669f7ef2feb81ec110070007a1804f6114002200445190b123247e7006440450b41e3ffbbfd7e6431aff4e14782d4f3a82084903be4c35ff1db7084a804840076dc705d81c963110041b896200a344877600a410400n>>BigInt(currentNode))&1n))continue;
      const before=targets;walk(start,1<<start,depth);if(depth===15 && before!==targets)helpful.add(currentNode);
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
  return {helpful,directRows,expandedRows,sparseRowEntries,firstGuardSkips,residualGuards,report: {...stats, pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
}

function makeData(g){const chunks=[];for(let i=0;i<g.pivotBytes.length;i+=1024){chunks.push("0x"+g.pivotBytes.slice(i,i+1024).reverse().map(b=>b.toString(16).padStart(2,"0")).join(""))}return ["def chunkBytes : Nat := 1024","def pivotBytes : Nat := "+g.pivotBytes.length,"def referenceBytes : Nat := 2","def nodeCount : Nat := "+g.stats.nodes,"noncomputable def pivotWord (i : Nat) : Nat := "+chunks.join("\n"),"noncomputable def referenceWord (_ : Nat) : Nat := 0x0080","noncomputable def retainedMask : Nat := 0x0"].join("\n")}
const generated=solveSeed(seed.pattern,{horizon:3, method:"lookahead-3"});
if (!generated.success || JSON.stringify(generated.root)!==JSON.stringify(seed.root) || JSON.stringify(generated.pivotBytes)!==JSON.stringify(seed.pivotBytes) || generated.pivotBits!==seed.pivotBits || JSON.stringify(generated.tape)!==JSON.stringify(seed.expectedTape)) throw Error("the original rooted solver differs from the saved certificate");
const frozen=await replaySeed(makeData(generated),seed.root);
const expected=JSON.parse(readFileSync(new URL("./manifest.json", import.meta.url), "utf8")).numerical;
const actual={...frozen.report, direct_rows:frozen.directRows, recursive_child_edges:frozen.sparseRowEntries, positions_needing_length_fifteen:frozen.helpful.size};
if (!generated.tape.every((op,i)=>frozen.tape[i]===op)) throw Error("the original 1434-step preorder changed");
for (const [key,value] of Object.entries(expected)) if (actual[key] !== value) throw Error("numerical replay changed "+key);
console.log(JSON.stringify(actual));
