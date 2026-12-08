import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const [directDir,priorPath,output]=process.argv.slice(2);
if(!output)throw Error('usage: node replay.mjs W402_DIRECT_DIR TWO_ROTATION_LEAN OUTPUT_LEAN');
const base=pathToFileURL(resolve(directDir)+'/');
const {verifyDirect}=await import(new URL('verify.mjs',base));
const {unpackWire}=await import(new URL('packed/wire.mjs',base));
const {expandBank}=await import(new URL('packed/permutations.mjs',base));
const hash=s=>createHash('sha256').update(s).digest('hex');
const profiles=[{"nodes":3},{"nodes":2},{"nodes":5},{"nodes":17},{"nodes":33},{"nodes":47},{"nodes":46},{"nodes":109},{"nodes":197},{"nodes":461},{"nodes":810},{"nodes":1576},{"nodes":3384},{"nodes":5156},{"nodes":6311},{"nodes":11137},{"nodes":16015},{"nodes":35502},{"nodes":51789}];
const input=readFileSync(priorPath,'utf8');
if(hash(input)!=="4612acbe7c1d326e9b83bab71b76cf7418488976f83834c5f4a32ba9c573b71b")throw Error('two-rotation baseline SHA-256');
function readPackets(source, profiles) {
  const out = [];
  const blocks = source.split(/^namespace W402\.LongestPath\.Fixed\.P(\d\d)$/m);
  for (let i = 1; i < blocks.length; i += 2) {
    const order = Number(blocks[i]), block = blocks[i+1];
    const line = block.match(/^private def page [^\n]+\n(?:  let branch[^\n]+\n)?([^\n]+)/m)[1];
    const pages = Array.from(line.matchAll(/(0x[\da-f]+)(?: <<< (\d+))?/g),
      match => BigInt(match[1]) << BigInt(match[2] || 0));
    const trees = block.match(/⟨page, ([^⟩]+)⟩/)[1].split(', ').map(BigInt);
    let offset = 0;
    function bit() {
      const page = pages[Math.floor(offset / 4096)];
      if (page === undefined) throw Error('out-of-range packet read');
      const value = Number((page >> BigInt(4095 - offset % 4096)) & 1n);
      offset++;
      return value;
    }
    function symbol(tree) {
      let node = 0;
      for (let depth = 0; depth < 32; depth++) {
        const child = Number((tree >> BigInt(8 * (2 * node + bit()))) & 255n);
        if (child < 128) return child;
        node = child - 128;
      }
      throw Error('invalid Huffman tree');
    }
    function natural(tree) {
      const width = symbol(tree);
      let value = 1n;
      for (let j = 0; j < width; j++) value = 2n * value + BigInt(bit());
      return value - 1n;
    }
    const events = [];
    for (let e = 0; e < profiles[order - 3].nodes; e++) {
      const op = symbol(trees[0]);
      if (op === 23) events.push({op, old: natural(trees[1]), map: natural(trees[2])});
      else {
        const keep = natural(trees[4]), paths = [];
        if (50 <= op && op < 75) {
          const count = natural(trees[3]);
          paths.push(count);
          for (let p = 0; p < Number(count); p++) paths.push(natural(trees[3]));
        } else if (26 <= op && op < 50) paths.push(natural(trees[3]));
        events.push({op, keep, paths});
      }
    }
    out.push({order, trees, pages, events, end: offset});
  }
  return out;
}

function width(value) {
  return (value + 1n).toString(2).length - 1;
}

function magnitudeTree(values) {
  const frequencies = new Map();
  for (const value of values) {
    const w = width(value);
    frequencies.set(w, (frequencies.get(w) || 0) + 1);
  }
  const queue = [...frequencies].map(([symbol, count]) => ({symbol, count, least: symbol}));
  if (queue.length === 0) return 0n;
  if (queue.length === 1) {
    const only = BigInt(queue[0].symbol);
    return only | (only << 8n);
  }
  while (queue.length > 1) {
    queue.sort((a, b) => a.count - b.count || a.least - b.least);
    const left = queue.shift(), right = queue.shift();
    queue.push({left, right, count: left.count + right.count, least: Math.min(left.least, right.least)});
  }
  const nodes = [queue[0]];
  let tree = 0n;
  for (let pos = 0; pos < nodes.length; pos++) {
    for (let bit = 0; bit < 2; bit++) {
      const child = bit ? nodes[pos].right : nodes[pos].left;
      let value = child.symbol;
      if (value === undefined) {
        value = 128 + nodes.length;
        nodes.push(child);
      }
      if (value >= 256) throw Error('prefix tree too large');
      tree |= BigInt(value) << BigInt(8 * (2 * pos + bit));
    }
  }
  return tree;
}

function prefixCodes(tree) {
  const seen = new Set(), codes = new Map();
  function visit(node, prefix) {
    if (seen.has(node) || prefix.length >= 32) throw Error('invalid prefix tree');
    seen.add(node);
    for (let bit = 0; bit < 2; bit++) {
      const value = Number((tree >> BigInt(8 * (2 * node + bit))) & 255n);
      const code = prefix + bit;
      if (value >= 128) visit(value - 128, code);
      else if (!codes.has(value)) codes.set(value, code);
    }
  }
  visit(0, '');
  return codes;
}

function encodePacket(events, trees) {
  const codes = trees.map(prefixCodes);
  const bytes = [];
  let active = 0, bits = 0, length = 0;
  function bit(value) {
    active = (active << 1) + value;
    bits++; length++;
    if (bits === 8) { bytes.push(active); active = 0; bits = 0; }
  }
  function symbol(index, value) {
    const code = codes[index].get(value);
    if (code === undefined) throw Error('missing symbol ' + value + ' in tree ' + index);
    for (const digit of code) bit(Number(digit));
  }
  function natural(index, value) {
    const w = width(value);
    symbol(index, w);
    for (let pos = w - 1; pos >= 0; pos--) bit(Number(((value + 1n) >> BigInt(pos)) & 1n));
  }
  for (const e of events) {
    symbol(0, e.op);
    if (e.op === 23) {
      natural(1, e.old);
      natural(2, e.map);
    } else {
      natural(4, e.keep);
      for (const route of e.paths) natural(3, route);
    }
  }
  if (bits) bytes.push(active << (8 - bits));
  const pages = [];
  for (let i = 0; i < bytes.length; i += 512) {
    const block = bytes.slice(i, i + 512);
    const raw = block.reduce((n, b) => (n << 8n) + BigInt(b), 0n);
    const shift = 8 * (512 - block.length);
    pages.push({raw, shift, value: raw << BigInt(shift)});
  }
  return {pages, length};
}

function writePageTable(pages) {
  function expression(lo, hi) {
    if (lo + 1 === hi) {
      const p = pages[lo], literal = '0x' + p.raw.toString(16);
      return p.shift ? '(' + literal + ' <<< ' + p.shift + ')' : literal;
    }
    const pivot = Math.floor((lo + hi) / 2);
    return '(branch ' + pivot + ' ' + expression(lo, pivot) + ' ' + expression(pivot, hi) + ')';
  }
  if (pages.length === 1) return 'private def page (_i : Nat) : Nat :=\n  ' + expression(0, 1);
  return 'private def page (i : Nat) : Nat :=\n' +
    '  let branch (cutoff left right : Nat) := if i < cutoff then left else right\n  ' +
    expression(0, pages.length);
}


function readFused(source, profiles) {
  const out = [];
  const blocks = source.split(/^namespace W402\.LongestPath\.Fixed\.P(\d\d)$/m);
  for (let i = 1; i < blocks.length; i += 2) {
    const order = Number(blocks[i]), block = blocks[i+1];
    const line = block.match(/^private def page [^\n]+\n(?:  let branch[^\n]+\n)?([^\n]+)/m)[1];
    const pages = Array.from(line.matchAll(/(0x[\da-f]+)(?: <<< (\d+))?/g),
      match => BigInt(match[1]) << BigInt(match[2] || 0));
    const trees = block.match(/⟨page, ([^⟩]+)⟩/)[1].split(', ').map(BigInt);
    let offset = 0;
    function bit() {
      const page = pages[Math.floor(offset / 4096)];
      if (page === undefined) throw Error('out-of-range packet read');
      const value = Number((page >> BigInt(4095 - offset % 4096)) & 1n);
      offset++;
      return value;
    }
    function symbol(tree) {
      let node = 0;
      for (let depth = 0; depth < 32; depth++) {
        const child = Number((tree >> BigInt(8 * (2 * node + bit()))) & 255n);
        if (child < 128) return child;
        node = child - 128;
      }
      throw Error('invalid Huffman tree');
    }
    function natural(tree) {
      const width = symbol(tree);
      let value = 1n;
      for (let j = 0; j < width; j++) value = 2n * value + BigInt(bit());
      return value - 1n;
    }
    const events = [];
    for (let e = 0; e < profiles[order - 3].nodes; e++) {
      const op = symbol(trees[0]);
      if ([23,24,25,47,48].includes(op) || op >= 96) {
        const old = natural(trees[1]);
        const rank = [25,47,48].includes(op) ? natural(trees[2]) : null;
        events.push({op,old,rank,copy:true});
      }
      else {
        const keep = natural(trees[4]), paths = [];
        if (50 <= op && op < 75) {
          const count = natural(trees[3]);
          paths.push(count);
          for (let p = 0; p < Number(count); p++) paths.push(natural(trees[3]));
        } else if (26 <= op && op < 50) paths.push(natural(trees[3]));
        events.push({op, keep, paths});
      }
    }
    out.push({order, trees, pages, events, end: offset});
  }
  return out;
}

function walkRank(order, rows, image, reverse, policy){
  let previous=-1, direction=1, used=0, rank=0n, multiplier=1n;
  const mask=(1<<order)-1;
  for(let i=0;i<order;i++){
    const goal=image[reverse?order-1-i:i], options=[];
    if(i===0){
      for(let j=0;j<order;j++)options.push(j%2===0?j/2:order-1-Math.floor(j/2));
    } else {
      const bits=rows[previous]&mask&~used;
      const first=previous+direction,second=previous-direction;
      if(first>=0&&first<order&&(bits&(1<<first)))options.push(first);
      if(second>=0&&second<order&&(bits&(1<<second)))options.push(second);
      const rest=[];
      for(let v=0;v<order;v++)if((bits&(1<<v))&&v!==first&&v!==second)rest.push(v);
      if(policy===1)rest.sort((a,b)=>Math.abs(a-previous)-Math.abs(b-previous)||a-b);
      if(policy===2){
        const free=v=>{let t=rows[v]&mask&~used,c=0;for(;t;t&=t-1)c++;return c;};
        rest.sort((a,b)=>free(a)-free(b)||a-b);
      }
      options.push(...rest);
    }
    const chosen=options.indexOf(goal);if(chosen<0)throw Error('archived image is not a path');
    rank+=BigInt(chosen)*multiplier;
    multiplier*=BigInt(options.length);
    if(previous>=0)direction=goal>previous?1:-1;
    used|=1<<goal;previous=goal;
  }
  return rank;
}
function encodeSeparated(events, trees) {
  const codes = trees.map(prefixCodes);
  const bytes = [];
  let active = 0, bits = 0, length = 0;
  function bit(value) {
    active = (active << 1) + value;
    bits++; length++;
    if (bits === 8) { bytes.push(active); active = 0; bits = 0; }
  }
  function symbol(index, value) {
    const code = codes[index].get(value);
    if (code === undefined) throw Error('missing symbol ' + value + ' in tree ' + index);
    for (const digit of code) bit(Number(digit));
  }
  function natural(index, value) {
    const w = width(value);
    symbol(index, w);
    for (let pos = w - 1; pos >= 0; pos--) bit(Number(((value + 1n) >> BigInt(pos)) & 1n));
  }
  for (const e of events) {
    symbol(0, e.op);
    if (e.copy) {
      natural(1, e.old);
      if (e.rank !== null) natural(2, e.rank);
    } else {
      natural(4, e.keep);
      for (const route of e.paths) natural(3, route);
    }
  }
  if (bits) bytes.push(active << (8 - bits));
  const pages = [];
  for (let i = 0; i < bytes.length; i += 512) {
    const block = bytes.slice(i, i + 512);
    const raw = block.reduce((n, b) => (n << 8n) + BigInt(b), 0n);
    const shift = 8 * (512 - block.length);
    pages.push({raw, shift, value: raw << BigInt(shift)});
  }
  return {pages, length};
}


function separatedEvents(packet, codes) {
  return packet.events.map((e,i)=>{
    if(e.op!==23){if([23,24,25,47,48].includes(e.op))throw Error('opcode collision');return e;}
    const word=e.map;
    if(word<2n)return {copy:true,op:23+Number(word),old:e.old,rank:null};
    if(word%2n===0n){const r=(word-2n)/2n;return r<8n?{copy:true,op:96+Number(r),old:e.old,rank:null}:{copy:true,op:25,old:e.old,rank:r};}
    if(word%4n===3n){const r=(word-3n)/4n;return r<22n?{copy:true,op:104+Number(r),old:e.old,rank:null}:{copy:true,op:47,old:e.old,rank:r};}
    if(codes[i]===undefined)throw Error('missing walk rank');
    return {copy:true,op:48,old:e.old,rank:BigInt(codes[i])};
  });
}
function compressWalk(source, profiles, codes){
  const p=readPackets(source,profiles);
  const sections=source.split(/(?=^namespace W402\.LongestPath\.Fixed\.P\d\d$)/m),table=[];
  for(const packet of p){
    const events=separatedEvents(packet,codes[packet.order-3]);
    const before=encodePacket(packet.events,packet.trees);
    if(before.length!==packet.end||before.pages.some((p,i)=>p.value!==packet.pages[i]))throw Error('original round trip');
    const trees=[...packet.trees];
    trees[0]=magnitudeTree(events.map(e=>(1n<<BigInt(e.op))-1n));
    trees[2]=magnitudeTree(events.filter(e=>e.copy&&e.rank!==null).map(e=>e.rank));
    const after=encodeSeparated(events,trees);
    const idx=packet.order-2;
    sections[idx]=sections[idx].replace(/^private def page [^\n]+\n(?:  let branch[^\n]+\n)?  [^\n]+/m,()=>writePageTable(after.pages));
    sections[idx]=sections[idx].replace(/⟨page, [^⟩]+⟩/,()=> '⟨page, '+trees.map(x=>'0x'+x.toString(16)).join(', ')+'⟩');
    table.push({order:packet.order,beforeBits:before.length,afterBits:after.length,afterPages:after.pages.length});
  }
  return{source:sections.join(''),table};}
function decodeWalk(order, graph, word) {
  const reverse = word % 2n === 1n;
  let rank = word / 2n, low = Number(rank % BigInt(order));
  let current = low % 2 === 0 ? low / 2 : order - 1 - Math.floor(low / 2);
  rank /= BigInt(order);
  const sequence = [current], used = new Set(sequence);
  let up = true;
  for (let index = 1; index < order; index++) {
    const options = [];
    const first = current + (up ? 1 : -1), second = 2 * current - first;
    for (const v of [first, second, ...Array.from({length:order}, (_,i)=>i)]) {
      if (v >= 0 && v < order && !used.has(v) && !options.includes(v) && ((graph[current] >> v) & 1)) options.push(v);
    }
    if (!options.length) throw Error('incomplete Hamilton path');
    const next = options[Number(rank % BigInt(options.length))];
    rank /= BigInt(options.length);
    up = next > current;
    current = next;
    sequence.push(next);
    used.add(next);
  }
  if (rank !== 0n) throw Error('noncanonical unused walk digits');
  return reverse ? sequence.reverse() : sequence;
}
function sameRaw(a,b){return a.length===b.length && a.every((x,i)=>x===b[i]);}
function reconstruct(packet, literal, verifyDirect, unpackWire, expandBank, fromBase64, ranks, measured) {
  const order=packet.order;
  const result=verifyDirect(order, unpackWire(fromBase64(literal.wire)), expandBank(order,fromBase64(literal.bank)),{
    reuse(id,_prior,priorGraph,_priorMarks,current,_marks,image){
      const raw=packet.events[id];
      if(raw.op!==23)throw Error('copy alignment');
      if(raw.map<2n || raw.map%2n===0n || raw.map%4n===3n)return;
      const a=walkRank(order,current,image,false,0)*2n, b=walkRank(order,current,image,true,0)*2n+1n;
      const code=a<b?a:b;
      const rebuilt=decodeWalk(order,current,code);
      for(let v=0;v<image.length;v++)if(image[v] !== (v<order?rebuilt[v]:v))throw Error('literal coordinate discrepancy');
      for(let u=0;u<priorGraph.length;u++)for(let v=0;v<priorGraph.length;v++){
        if((priorGraph[u]>>v)&1){
          if(!((current[image[u]]>>image[v])&1))throw Error('missing literal image edge');
          measured.directedEdges++;
        }
      }
      measured.residual++;
      measured.coordinates+=image.length;
      measured.walkEdges+=order-1;
      ranks[id]=code.toString();
    }
  });
  if(result.nodes!==packet.events.length)throw Error('direct archive length');
  return result;
}
function comparePackets(before,after,ranks) {
  if(before.order!==after.order || before.events.length!==after.events.length)throw Error('packet order');
  let pivots=0, copied=0, embedded=0;
  for(let id=0;id<before.events.length;id++){
    const a=before.events[id],b=after.events[id];
    if(a.op!==23){
      if(b.copy || a.op!==b.op || a.keep!==b.keep || !sameRaw(a.paths,b.paths))throw Error('pivot payload changed');
      pivots++;
      continue;
    }
    if(!b.copy || b.old!==a.old)throw Error('copy destination changed');
    copied++;
    if(b.op===48){
      if(a.map<=1n || a.map%4n!==1n || b.rank!==BigInt(ranks[id]))throw Error('walk rank mismatch');
      embedded++;
    } else {
      let map;
      if(b.op===23 || b.op===24)map=BigInt(b.op-23);
      else if(b.op>=104 && b.op<=125)map=3n+4n*BigInt(b.op-104);
      else if(b.op>=96 && b.op<104)map=2n+2n*BigInt(b.op-96);
      else if(b.op===25)map=2n+2n*b.rank;
      else if(b.op===47)map=3n+4n*b.rank;
      else throw Error('unrecognized copy instruction');
      if(map!==a.map)throw Error('rotation code changed');
    }
  }
  return {pivots,copied,embedded};
}
function replaceExactly(source,edits){for(const [before,after] of edits){if(source.split(before).length!==2)throw Error('source anchor: '+before.slice(0,70));source=source.replace(before,()=>after);}return source;}

const original=readPackets(input,profiles),ranks=[],reports=[];
for(const packet of original){
  const code={},order=packet.order;
  const literal=JSON.parse(readFileSync(new URL('packed/order'+String(order).padStart(2,'0')+'.json',base),'utf8'));
  const measured={order,residual:0,coordinates:0,walkEdges:0,directedEdges:0};
  reconstruct(packet,literal,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64'),code,measured);
  ranks.push(code);
  reports.push(measured);
}
const encoded=compressWalk(input,profiles,ranks);
const outputSource=replaceExactly(encoded.source,[
  [
    "def countBits : Nat → Nat → Nat\n  | 0, _ => 0\n  | fuel+1, bits => if bits = 0 then 0 else 1 + countBits fuel (bits &&& (bits-1))\n\ndef SmallGraph.degrees (g : SmallGraph) : List Nat := g.rows.map (countBits 21)\n\ndef SmallGraph.signature (g : SmallGraph) (degrees : List Nat) (u : Nat) : Nat :=\n  (List.range g.rows.length).foldl (fun acc v =>\n    if (g.row u).testBit v then\n      let d := degrees[v]?.getD 0\n      let flags := (if 1 ≤ d then 1 else 0) + (if 2 ≤ d then 64 else 0) +\n        (if 3 ≤ d then 4096 else 0) + (if 4 ≤ d then 262144 else 0) +\n        (if g.marks.testBit v then 16777216 else 0)\n      acc + flags\n    else acc) 0\n\ndef fits (lower upper : Nat) : Bool :=\n  decide (((upper + 0x20820820 - lower) &&& 0x20820820) = 0x20820820)\n\nstructure Domain where\n  vertex : Nat\n  degree : Nat\n  mask : Nat\n  width : Nat\n\nstructure Column where\n  vertex : Nat\n  degree : Nat\n  marked : Bool\n  signature : Nat\n  bit : Nat\n\ndef SmallGraph.domains (s t : SmallGraph) (order : Nat) : List Domain :=\n  let sd := s.degrees\n  let td := t.degrees\n  let xs := List.range s.rows.length\n  let ys := List.range t.rows.length\n  let ss := xs.map (s.signature sd)\n  let ts := ys.map (t.signature td)\n  let cols : List Column := ys.map fun j =>\n    ⟨j, td[j]?.getD 0, t.marks.testBit j, ts[j]?.getD 0, 2^j⟩\n  xs.map fun i =>\n    let degree := sd[i]?.getD 0\n    let marked := s.marks.testBit i\n    let sig := ss[i]?.getD 0\n    let mask := cols.foldl (fun acc col =>\n      if decide ((i < order ↔ col.vertex < order) ∧ degree ≤ col.degree) &&\n          (!marked || col.marked) && fits sig col.signature\n      then acc ||| col.bit else acc) 0\n    ⟨i, degree, mask, countBits 21 mask⟩\n\nprivate def narrower (a b : Domain) : Domain :=\n  if b.width < a.width ∨ (b.width = a.width ∧ a.degree < b.degree) then b else a\n\nprivate def nthBit : Nat → Nat → Nat → Nat → Nat\n  | 0, _, _, _ => 0\n  | fuel+1, mask, rank, offset =>\n    if mask % 2 = 1 then\n      if rank = 0 then offset else nthBit fuel (mask/2) (rank-1) (offset+1)\n    else nthBit fuel (mask/2) rank (offset+1)\n\ndef assignMap (s t : SmallGraph) : Nat → List Domain → Nat → Nat → Nat\n  | 0, _, _, acc => acc\n  | _+1, [], _, acc => acc\n  | fuel+1, a::as, code, acc =>\n    let chosen := as.foldl narrower a\n    let width := chosen.width\n    let j := nthBit 21 chosen.mask (code%width) 0\n    let targets := (a::as).filterMap fun d =>\n      if d.vertex = chosen.vertex then none else\n        let occupied := d.mask.testBit j\n        let available := d.mask - (if occupied then 2^j else 0)\n        let neighbors := if (s.row chosen.vertex).testBit d.vertex then available &&& t.row j else available\n        let width := if neighbors = available then d.width - (if occupied then 1 else 0)\n          else countBits 21 neighbors\n        some {d with mask := neighbors, width := width}\n    assignMap s t fuel targets (code/width) (acc ||| (j <<< (5*chosen.vertex)))\n\ndef imageWord (s t : SmallGraph) (order code : Nat) : Nat :=\n  assignMap s t 21 (s.domains t order) (code-2) 0\n\n",
    "/-- Enumerate set-bit positions in ascending order. All boards have at most 21 vertices. -/\nprivate def walkBits : Nat → Nat → List Nat\n  | 0, _ => []\n  | fuel+1, mask =>\n    if mask = 0 then [] else\n      let rest := mask &&& (mask-1)\n      (mask-rest).log2 :: walkBits fuel rest\n\nprivate def walkOptions (g : SmallGraph) (order prev seen : Nat) (up : Bool) : List Nat :=\n  let row := g.row prev % 2^order\n  let available := row ^^^ (row &&& seen)\n  let first := if up then prev+1 else prev-1\n  let second := if up then prev-1 else prev+1\n  let leading := (if available.testBit first then [first] else []) ++\n    (if available.testBit second then [second] else [])\n  let preferred := 2^first ||| 2^second\n  let others := available ^^^ (available &&& preferred)\n  leading ++ walkBits order others\n\nprivate def walkBuild (g : SmallGraph) (order : Nat) :\n    Nat → Nat → Nat → Bool → Nat → Nat → Nat → Nat\n  | 0, _, _, _, _, _, word => word\n  | fuel+1, step, prev, up, seen, code, word =>\n    let options := walkOptions g order prev seen up\n    let next := options[code % options.length]?.getD 0\n    walkBuild g order fuel (step+1) next (decide (prev < next)) (seen ||| 2^next)\n      (code / options.length) (word ||| (next <<< (5*step)))\n\n/-- Read a completed path embedding using only the recipient board's unvisited neighbors. -/\ndef walkImage (g : SmallGraph) (order code : Nat) : Nat → Nat :=\n  let rank := code/2\n  let k := rank % order\n  let start := if k % 2 = 0 then k/2 else order-1-k/2\n  let word := walkBuild g order (order-1) 1 start true (2^start) (rank/order) start\n  fun i => if i < order then\n    (word >>> (5 * (if code % 2 = 0 then i else order-1-i))) % 32\n    else i\n\n"
  ],
  [
    "def Packet.destination ",
    "private def copyInstruction (op : Nat) : Bool :=\n  decide ((23 ≤ op ∧ op ≤ 25) ∨ op = 47 ∨ op = 48 ∨ 96 ≤ op)\n\ndef Packet.destination "
  ],
  [
    "  if op = 23 then none else",
    "  if copyInstruction op then none else"
  ],
  [
    "  if op = 23 then\n    let (slot,k) := p.natural p.oldTree j\n    let (image,after) := p.natural p.mapTree k\n    (.copy slot image, after)",
    "  if copyInstruction op then\n    let (slot,k) := p.natural p.oldTree j\n    if op = 23 then (.copy slot 0, k)\n    else if op = 24 then (.copy slot 1, k)\n    else if 104 ≤ op then (.copy slot (3+4*(op-104)), k)\n    else if 96 ≤ op then (.copy slot (2+2*(op-96)), k)\n    else\n      let (rank,after) := p.natural p.mapTree k\n      let image := if op = 25 then 2+2*rank else if op = 47 then 3+4*rank else 5+4*rank\n      (.copy slot image, after)"
  ],
  [
    "(SmallGraph imageWord rotationImage",
    "(SmallGraph walkImage rotationImage"
  ],
  [
    "(.reference earlier (fun previous current =>",
    "(.reference earlier (fun _ current =>"
  ],
  [
    "digit 5 (imageWord (fromBoard previous) (fromBoard current) order ((code+3)/4)))",
    "walkImage (fromBoard current) order ((code-5)/4))"
  ],
  [
    "namespace W402.SlotMemo\n",
    "/-! Finite graph certificates for the bounded two-defect dyadic cycle theorem. -/\n\nnamespace W402.SlotMemo\n"
  ],
  [
    "def PackedBoard.bitSurvivors (b : PackedBoard)",
    "/-- Test the side of the longest path before asking for an endpoint witness. -/\nprivate def Diagram.guardedPre (d : Diagram) (order : Nat) (u : Fin d.size)\n    (flag : Nat → Bool) : Nat → Bool :=\n  let atPivot := flag u.val\n  fun j =>\n    if h : j < d.size then\n      let v : Fin d.size := ⟨j, h⟩\n      decide (u ≠ v ∧ d.edge u.val j = false ∧ d.quotaRejects u v = false ∧\n        (j < order ∨ atPivot = false) ∧ (u.val < order ∨ flag j = false))\n    else false\n\nprivate theorem Diagram.guardedPre_eq (d : Diagram) (order : Nat) (u : Fin d.size) (flag : Nat → Bool) :\n    d.guardedPre order u flag = d.precheck order u flag := by\n  funext j\n  by_cases h : j < d.size\n  · simp only [Diagram.guardedPre, Diagram.precheck, Diagram.geometricOld, dif_pos h]\n    cases hp : flag u.val <;> cases hv : flag j <;> simp_all\n  · simp [Diagram.guardedPre, Diagram.precheck, h]\n\n/-- Reuse the exposed-pivot decision in the old-vertex and fresh-vertex branches. -/\nprivate def storedPivot (u : Nat) (flag : Nat → Bool) : Nat → Bool :=\n  let value := flag u\n  fun j => if j = u then value else flag j\n\nprivate theorem storedPivot_eq (u : Nat) (flag : Nat → Bool) : storedPivot u flag = flag := by\n  funext j\n  by_cases h : j = u <;> simp [storedPivot, h]\n\ndef PackedBoard.bitSurvivors (b : PackedBoard)"
  ],
  [
    "    (b.diagram.namedMask (b.diagram.precheck order u flag))",
    "    (b.diagram.namedMask (b.diagram.guardedPre order u flag))"
  ],
  [
    "    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := by\n",
    "    b.bitSurvivors order u flag = b.diagram.cachedSurvivors order u flag := by\n  unfold PackedBoard.bitSurvivors\n  rw [b.diagram.guardedPre_eq]\n"
  ],
  [
    "  let d := b.diagram\n  let flag := fun j => d.exposed order j (fronts j)\n  let keep := b.bitSurvivors",
    "  let d := b.diagram\n  let flag := storedPivot u.val fun j => d.exposed order j (fronts j)\n  let keep := b.bitSurvivors"
  ],
  [
    "    (fronts : Nat → List (List Nat)) : b.fastChildren order u fronts = b.children order u fronts := by\n",
    "    (fronts : Nat → List (List Nat)) : b.fastChildren order u fronts = b.children order u fronts := by\n  unfold PackedBoard.fastChildren PackedBoard.fastChoices\n  rw [storedPivot_eq]\n"
  ],
  [
    "theorem Longest.rotate (symm : ∀ {u v : V}, R u v → R v u)\n    {left middle : List V} {pivot last : V}\n    (longest : Longest R ((left ++ [pivot]) ++ (middle ++ [last])))\n    (chord : R pivot last) :\n    Longest R ((left ++ [pivot]) ++ (middle ++ [last]).reverse) := by\n  have perm := List.Perm.append_left (left ++ [pivot]) (List.reverse_perm (middle ++ [last])).symm\n  have tail : (middle ++ [last]).IsChain (fun a b => R b a) :=\n    longest.chain.right_of_append.imp_of_mem_imp (fun _ _ _ _ h => symm h)\n  refine ⟨perm.nodup longest.simple, ?_, ?_⟩\n  · exact longest.chain.left_of_append.append (List.isChain_reverse.mpr tail) (by simpa using chord)\n  · intro ys distinct linked\n    rw [← perm.length_eq]\n    exact longest.maximal ys distinct linked\n\n",
    ""
  ],
  [
    "namespace W402.SlotMemo\n",
    "namespace W402.PathChecks\n\n/-- Accept a path whose vertices are distinct and avoid the initial occupied mask. -/\ndef scan : Nat → List Nat → Bool\n  | _, [] => true\n  | seen, x :: xs => !(seen.testBit x) && scan (seen ||| 2^x) xs\n\nprivate theorem unused_insert (seen x i : Nat) :\n    (seen ||| 2^x).testBit i = false ↔ seen.testBit i = false ∧ x ≠ i := by\n  by_cases h : x = i\n  · subst i\n    simp [Nat.testBit_or]\n  · have opposite : i ≠ x := Ne.symm h\n    simp_all [Nat.testBit_or, Nat.testBit_two_pow]\n\ntheorem scan_iff (seen : Nat) (xs : List Nat) :\n    scan seen xs = true ↔ xs.Nodup ∧ ∀ i ∈ xs, seen.testBit i = false := by\n  induction xs generalizing seen with\n  | nil => simp [scan]\n  | cons x xs ih =>\n    constructor\n    · intro ok\n      have parts := Bool.and_eq_true_iff.mp ok\n      obtain ⟨distinct, outside⟩ := (ih _).mp parts.2\n      have head : seen.testBit x = false := by\n        cases h : seen.testBit x with\n        | false => rfl\n        | true => simp [h] at parts\n      refine ⟨List.nodup_cons.mpr ⟨?_, distinct⟩, ?_⟩\n      · intro repeated\n        exact ((unused_insert seen x x).mp (outside x repeated)).2 rfl\n      · intro i hi\n        rcases List.mem_cons.mp hi with rfl | hm\n        · exact head\n        · exact ((unused_insert seen x i).mp (outside i hm)).1\n    · rintro ⟨distinct, outside⟩\n      obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct\n      apply Bool.and_eq_true_iff.mpr\n      refine ⟨?_, (ih _).mpr ⟨tail, ?_⟩⟩\n      · have head := outside x (by simp)\n        simp [head]\n      · intro i member\n        refine (unused_insert seen x i).mpr ⟨outside i (List.mem_cons_of_mem _ member), ?_⟩\n        rintro rfl\n        exact absent member\n\ntheorem scan_empty_mask (xs : List Nat) : scan 0 xs = true ↔ xs.Nodup := by\n  simp [scan_iff]\n\nend W402.PathChecks\n\nnamespace W402.SlotMemo\n"
  ],
  [
    "  decide (path.length = order ∧ path.Nodup) &&",
    "  decide (path.length = order ∧ W402.PathChecks.scan 0 path = true) &&"
  ],
  [
    "List.Nodup.map_on injective sizeAndSimple.2",
    "List.Nodup.map_on injective ((W402.PathChecks.scan_empty_mask path).mp sizeAndSimple.2)"
  ]
]);
if(hash(outputSource)!=="2203aaac8624bcfc291ebc2765a67322816185c00909d318fd97f08a35fbfe3e")throw Error('result SHA-256');
const final=readFused(outputSource,profiles);
for(let i=0;i<original.length;i++)Object.assign(reports[i],comparePackets(original[i],final[i],ranks[i]),{bits:final[i].end});
writeFileSync(output,outputSource);
console.log(JSON.stringify({sha256:hash(outputSource),bytes:Buffer.byteLength(outputSource),perOrder:reports},null,2));
