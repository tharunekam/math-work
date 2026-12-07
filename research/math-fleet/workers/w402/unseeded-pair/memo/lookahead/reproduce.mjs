import {createHash} from "node:crypto";
import {readFileSync,writeFileSync} from "node:fs";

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
 const closedGraphs=new Map(), aliases=[];
 function canon(rows){
   const n=rows.length;
   let colors=rows.map((row,i)=>i<2?i+117:pop(row)+1);
   for(let depth=0;depth<6;depth++){
    const next=[];
    for(let u=0;u<n;u++){
     let set=rows[u],total=0,second=0;
     while(set){const bit=set&-set;set^=bit;const c=colors[31-Math.clz32(bit)];total=(total+c)|0;second=(second+Math.imul(c^0x459,c^0x71f))|0;}
     const x=(Math.imul(colors[u]^depth^0x7db1f6,0x1f123bb5)+Math.imul(total,0x1f123bb5)+Math.imul(second,0x05491391))|0;
     next.push((x^(x>>>16))>>>0);
    }
    colors=next;
   }
   const order=[0,1,...Array.from({length:n-2},(_,i)=>i+2).sort((a,b)=>colors[a]-colors[b]||a-b)];
   const inverse=[];order.forEach((v,i)=>inverse[v]=i);
   const key=order.map(v=>{let row=rows[v],canonRow=0;while(row){const bit=row&-row;row^=bit;canonRow|=1<<inverse[31-Math.clz32(bit)];}return canonRow;}).join(",");
   return {key,order};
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
  const id=stats.nodes-1,canonRow=canon(g),prior=closedGraphs.get(canonRow.key);
  if(prior){const perm=Array(g.length);prior.order.forEach((old,k)=>perm[old]=canonRow.order[k]);aliases.push({position:id,previous:prior.id,image:perm});tape.push(25);return;}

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
  closedGraphs.set(canonRow.key,{order:canonRow.order,id});
  if(children){stats.expanded++;stats.maxBranch=Math.max(stats.maxBranch,children);}else stats.shortage++;
 }
 let failure=null;
 try{visit(root,1);}catch(e){failure=String(e);}
 const pivotBits=bits.length*8+shift;if(shift)bits.push(byte);
 return {pattern,method,aliases,cached:closedGraphs.size,stats,pivotBits,pivotBytes:bits,tape,success:failure===null,failure,root};
}
function encodeMemo(solved,wordFunc){const aliases=solved.aliases,bytes=[],reference=[],positions=new Set();function varint(value){let n=BigInt(value);const a=[];while(n>=128n){a.push(Number(n%128n)+128);n/=128n}a.push(Number(n));return a}let prev=0;reference.push(128,0);for(const a of aliases){if(a.position<=prev||a.previous>=a.position||a.image[0]!==0||a.image[1]!==1)throw Error("invalid alias");positions.add(a.previous);reference.push(...varint(a.position-prev),...varint(a.position-a.previous),...varint(a.image.length));prev=a.position;let rank=0n;const options=Array.from({length:a.image.length-2},(_,k)=>k+2);for(const code of a.image.slice(2)){const digit=options.indexOf(code);if(digit<0)throw Error("invalid permutation");rank=rank*BigInt(options.length)+BigInt(digit);options.splice(digit,1)}reference.push(...varint(rank))}
let mask=0n;for(const idx of positions)mask|=1n<<BigInt(idx);let source="import Init\n\nnamespace W402.MemoData\n\ndef chunkBytes : Nat := 1024\ndef nodeCount : Nat := "+solved.stats.nodes+"\ndef referenceCount : Nat := "+aliases.length+"\ndef pivotBytes : Nat := "+solved.pivotBytes.length+"\ndef referenceBytes : Nat := "+reference.length+"\n\n"+wordFunc("pivotWord",solved.pivotBytes).replace("def ","noncomputable def ")+"\n"+wordFunc("referenceWord",reference).replace("def ","noncomputable def ")+"\nnoncomputable def retainedMask : Nat := 0x"+mask.toString(16)+"\nnoncomputable def retain (position : Nat) : Bool := retainedMask.testBit position\n\nend W402.MemoData\n";return {source,remaining:positions.size,refs:aliases.length,pivotBytes:solved.pivotBytes.length,referenceBytes:reference.length,lastReference:prev,positionLimit:solved.pivotBits<1048576&&reference.length-2<1048576}}
const words=(name,bytes)=>{const arr=[];for(let i=0;i<bytes.length;i+=1024)arr.push("0x"+bytes.slice(i,i+1024).reverse().map(v=>v.toString(16).padStart(2,"0")).join(""));function code(i,j,sp){if(j-i===1)return arr[i];const m=Math.floor((i+j)/2);return "if index < "+m+" then\n"+sp+"  "+code(i,m,sp+"  ")+"\n"+sp+"else\n"+sp+"  "+code(m,j,sp+"  ")}return `def ${name} (index : Nat) : Nat :=\n  if index < ${arr.length} then\n    `+code(0,arr.length,"    ")+"\n  else 0\n"};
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
  function prune(graph, start, targets, allowedStart = null) {
    function walk(vertex, used, remaining) {
      pruningCalls++;
      if (remaining === 0) {
        targets &= ~(1 << vertex);
        return;
      }
      let neighbors = (vertex === start && allowedStart !== null ? graph[vertex] & allowedStart : graph[vertex]) & ~used;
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
  return {firstGuardSkips,residualGuards,report: {...stats, pivotBit, referenceBytes: lastReferenceByte,
    lastReference, finalOffset: finalOffset.toString(), cached: cache.size, pruningCalls, guardFailures},
    pivots, references, tape};
}

const expected=JSON.parse(readFileSync(new URL("one-step.json",import.meta.url),"utf8"));
const result=solveSeed({id:0,order:2,edges:[]},{horizon:1,maxNodes:500000,method:"root with completed canonical physical replay"});
if(!result.success)throw Error(result.failure);
const packed=encodeMemo(result,words);
const digest=s=>createHash("sha256").update(s).digest("hex");
if(!packed.positionLimit||digest(packed.source)!==expected.source_sha256||digest(JSON.stringify(result.tape))!==expected.tape_sha256)throw Error("source or proof instructions differ");
const independent=await replaySeed(packed.source,result.root);
if(!result.tape.every((op,i)=>op===independent.tape[i])||JSON.stringify(independent.report)!==JSON.stringify(expected.numerical))throw Error("independent numerical replay differs");
console.log(JSON.stringify(independent.report));
if(process.argv[2])writeFileSync(process.argv[2],packed.source);
