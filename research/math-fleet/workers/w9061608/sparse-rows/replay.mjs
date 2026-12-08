import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
const [directDir,input,output]=process.argv.slice(2);
if(!output)throw Error('usage: node replay.mjs W402_DIRECT_DIR BYTE_DEGREE_LEAN OUTPUT_LEAN');
const base=pathToFileURL(resolve(directDir)+'/');
const {verifyDirect}=await import(new URL('verify.mjs',base));
const {unpackWire}=await import(new URL('packed/wire.mjs',base));
const {expandBank}=await import(new URL('packed/permutations.mjs',base));
const digest=s=>createHash('sha256').update(s).digest('hex');
const source=readFileSync(input,'utf8');
if(digest(source)!=="a8a799c5853831d66899071ee43cb9df306b6c68d1c5b3ebb48342e1ec6000fd")throw Error('unexpected byte-degree proof');
const profiles=[{"nodes":3},{"nodes":2},{"nodes":5},{"nodes":17},{"nodes":33},{"nodes":47},{"nodes":46},{"nodes":109},{"nodes":197},{"nodes":461},{"nodes":810},{"nodes":1576},{"nodes":3384},{"nodes":5156},{"nodes":6311},{"nodes":11137},{"nodes":16015},{"nodes":35502},{"nodes":51789}];
function width(value) {
  return (value + 1n).toString(2).length - 1;
}

function symbolTree(values) {
  const frequencies = new Map();
  for (const value of values) {
    const w = value;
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

function readRankDict(source, profiles) {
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
    function mappedRank(tree,dict) {
      const tag=symbol(tree);
      if(tag<8)return (dict>>BigInt(12*tag)) & 4095n;
      const w=tag-8;
      let value=1n;
      for(let b=0;b<w;b++)value=2n*value+BigInt(bit());
      return value-1n;
    }
    function natural(tree,limit=0) {
      const tag = symbol(tree);
      if(tag<limit)return BigInt(tag);
      const width = tag-limit;
      let value = 1n;
      for (let j = 0; j < width; j++) value = 2n * value + BigInt(bit());
      return value - 1n + BigInt(limit);
    }
    const events = [];
    for (let e = 0; e < profiles[order - 3].nodes; e++) {
      const op = symbol(trees[0]);
      if ([23,24,25,47,48].includes(op) || op >= 96) {
        const old = natural(trees[1],96);
        const rank = [25,47,48].includes(op) ? mappedRank(trees[2],trees[5]) : null;
        events.push({op,old,rank,copy:true});
      }
      else {
        const keep = natural(trees[4]), paths = [];
        if (50 <= op && op < 75) {
          const count = natural(trees[3],24);
          paths.push(count);
          for (let p = 0; p < Number(count); p++) paths.push(natural(trees[3],24));
        } else if (26 <= op && op < 50) paths.push(natural(trees[3],24));
        events.push({op, keep, paths});
      }
    }
    out.push({order, trees, pages, events, end: offset});
  }
  return out;
}
function instructionTree(values) {
  const frequencies = new Map();
  for (const value of values) {
    const w = value;
    frequencies.set(w, (frequencies.get(w) || 0) + 1);
  }
  const queue = [...frequencies].map(([symbol, count]) => ({symbol, count, least: symbol}));
  if (queue.length === 0) return 0n;
  if (queue.length === 1) {
    const only = BigInt(queue[0].symbol);
    return only | (only << 9n);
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
        value = 256 + nodes.length;
        nodes.push(child);
      }
      if (value >= 512) throw Error('prefix tree too large');
      tree |= BigInt(value) << BigInt(9 * (2 * pos + bit));
    }
  }
  return tree;
}

function instructionCodes(tree) {
  const seen = new Set(), codes = new Map();
  function visit(node, prefix) {
    if (seen.has(node) || prefix.length >= 32) throw Error('invalid prefix tree');
    seen.add(node);
    for (let bit = 0; bit < 2; bit++) {
      const value = Number((tree >> BigInt(9 * (2 * node + bit))) & 511n);
      const code = prefix + bit;
      if (value >= 256) visit(value - 256, code);
      else if (!codes.has(value)) codes.set(value, code);
    }
  }
  visit(0, '');
  return codes;
}

function encodeMarked(events, trees, lookup) {
  const codes = trees.slice(0,5).map((tree,i)=>i===0?instructionCodes(tree):prefixCodes(tree));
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
    if(index===2){
      if(lookup.has(value)){symbol(index,lookup.get(value));return;}
      const w=width(value);
      symbol(index,8+w);
      for(let pos=w-1;pos>=0;pos--)bit(Number(((value+1n)>>BigInt(pos))&1n));
      return;
    }
    const limit = index===1?96n:index===3?24n:0n;
    if(value<limit){symbol(index, Number(value));return;}
    value-=limit;
    const w = width(value);
    symbol(index, Number(limit)+w);
    for (let pos = w - 1; pos >= 0; pos--) bit(Number(((value + 1n) >> BigInt(pos)) & 1n));
  }
  for (const e of events) {
    symbol(0, !e.copy && e.keep===0n ? e.op+128 : e.op);
    if (e.copy) {
      natural(1, e.old);
      if (e.rank !== null) natural(2, e.rank);
    } else {
      if(e.keep>0n)natural(4, e.keep-1n);
      for (const route of e.paths) natural(3, route);
    }
  }
  if (bits) bytes.push(active << (8 - bits));
  const pages = [];
  for (let i = 0; i < bytes.length; i += 1024) {
    const block = bytes.slice(i, i + 1024);
    const raw = block.reduce((n, b) => (n << 8n) + BigInt(b), 0n);
    const shift = 8 * (1024 - block.length);
    pages.push({raw, shift, value: raw << BigInt(shift)});
  }
  return {pages, length};
}

function recodeMarked(original,profiles){
 const packets=readRankDict(original,profiles);
 const sections=original.split(/(?=^namespace W402\.LongestPath\.Fixed\.P\d\d$)/m),table=[];
 for(const p of packets){
  const trees=[...p.trees],newOps=p.events.map(e=>!e.copy&&e.keep===0n?e.op+128:e.op);
  trees[0]=instructionTree(newOps);
  trees[4]=symbolTree(p.events.filter(e=>!e.copy&&e.keep>0n).map(e=>width(e.keep-1n)));
  const lookup=new Map;
  for(let i=0;i<8;i++){const value=(trees[5]>>BigInt(12*i))&4095n;if(!lookup.has(value))lookup.set(value,i);}
  const enc=encodeMarked(p.events,trees,lookup);
  const idx=p.order-2;
  sections[idx]=sections[idx].replace(/^private def page [^\n]+\n(?:  let branch[^\n]+\n)?  [^\n]+/m,()=>writePageTable(enc.pages));
  sections[idx]=sections[idx].replace(/⟨page, [^⟩]+⟩/,'⟨page, '+trees.map(t=>'0x'+t.toString(16)).join(', ')+'⟩');
  table.push({order:p.order,oldBits:p.end,bits:enc.length,oldPages:p.pages.length,pages:enc.pages.length,unretained:p.events.filter(e=>!e.copy&&e.keep===0n).length});
 }
 return {source:sections.join(''),table};
}function readMarked(source, profiles) {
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
      const page = pages[Math.floor(offset / 8192)];
      if (page === undefined) throw Error('out-of-range packet read');
      const value = Number((page >> BigInt(8191 - offset % 8192)) & 1n);
      offset++;
      return value;
    }
    function symbol(tree,wide=false) {
      let node = 0;
      for (let depth = 0; depth < 32; depth++) {
        const size=wide?9:8, bound=wide?256:128;
        const child = Number((tree >> BigInt(size * (2 * node + bit()))) & BigInt(2*bound-1));
        if (child < bound) return child;
        node = child - bound;
      }
      throw Error('invalid Huffman tree');
    }
    function mappedRank(tree,dict) {
      const tag=symbol(tree);
      if(tag<8)return (dict>>BigInt(12*tag)) & 4095n;
      const w=tag-8;
      let value=1n;
      for(let b=0;b<w;b++)value=2n*value+BigInt(bit());
      return value-1n;
    }
    function natural(tree,limit=0) {
      const tag = symbol(tree);
      if(tag<limit)return BigInt(tag);
      const width = tag-limit;
      let value = 1n;
      for (let j = 0; j < width; j++) value = 2n * value + BigInt(bit());
      return value - 1n + BigInt(limit);
    }
    const events = [];
    for (let e = 0; e < profiles[order - 3].nodes; e++) {
      const raw=symbol(trees[0],true), op=raw%128;
      if ([23,24,25,47,48].includes(op) || op >= 96) {
        const old = natural(trees[1],96);
        const rank = [25,47,48].includes(op) ? mappedRank(trees[2],trees[5]) : null;
        events.push({op,old,rank,copy:true});
      }
      else {
        const keep=raw<128?natural(trees[4])+1n:0n, paths=[];
        if (50 <= op && op < 75) {
          const count = natural(trees[3],24);
          paths.push(count);
          for (let p = 0; p < Number(count); p++) paths.push(natural(trees[3],24));
        } else if (26 <= op && op < 50) paths.push(natural(trees[3],24));
        events.push({op, keep, paths});
      }
    }
    out.push({order, trees, pages, events, end: offset});
  }
  return out;
}
function sparseLabels(width,word) {
  const out=[];
  for(let step=0;step<width && word!==0;step++){
    const high=31-Math.clz32(word);
    out.push(high);
    word%=2**high;
  }
  out.reverse();
  return out;
}
function checkRows(){
  let memberships=0;
  for(let word=0;word<2**21;word++){
    const labels=sparseLabels(21,word);
    let index=0;
    for(let j=0;j<21;j++)if(word&(1<<j)){
      if(labels[index++]!==j)throw Error('row membership mismatch');
    }
    if(index!==labels.length)throw Error('extra vertex');
    memberships+=index;
  }
  return {words:2**21,positions:21*2**21,present:memberships};
}
function profileSparse(order,data,verifyDirect,unpackWire,expandBank,fromBase64) {
  const report={order,pivots:0,graphs:0,rows:0,finiteChecks:0,sparseVisits:0,zeroRows:0,maxDegree:0};
  function inspect(g){
    for(let i=0;i<g.length;i++){
      const ns=sparseLabels(g.length,g[i]);
      let k=0;
      for(let v=0;v<g.length;v++)if(g[i]&(1<<v)){if(ns[k++]!==v)throw Error('sparse graph neighbors');}
      if(k!==ns.length)throw Error('degree');
      report.rows++; report.finiteChecks+=g.length;report.sparseVisits+=k;
      if(!k)report.zeroRows++;report.maxDegree=Math.max(report.maxDegree,k);
    }
    report.graphs++;
  }
  verifyDirect(order,unpackWire(fromBase64(data.wire)),expandBank(order,fromBase64(data.bank)),{
    pivot(_,__,g){inspect(g);report.pivots++;}
  });
  return report;
}function auditPackedRows(order,data,verifyDirect,unpackWire,expandBank,fromBase64){
  const out={order,boards:0,vertices:0,missing:0};
  function check(g){
    let edges=0n;
    for(let i=0;i<g.length;i++)edges|=BigInt(g[i])<<BigInt(22*i);
    for(let i=0;i<=g.length+1;i++){
      const value=i<g.length?Number((edges>>BigInt(22*i))%4194304n):0;
      if(value!==(g[i]??0))throw Error('packed row '+i);
      if(i<g.length)out.vertices++;else out.missing++;
    }
    out.boards++;
  }
  verifyDirect(order,unpackWire(fromBase64(data.wire)),expandBank(order,fromBase64(data.bank)),{
    pivot(_id,_u,g){check(g);},reuse(_id,_prior,_old,_marks,current){check(current);}
  });
  return out;
}
const before=readRankDict(source,profiles),encoded=recodeMarked(source,profiles);
let final=encoded.source;
for(const [old,fresh] of [
  [
    "def Packet.bit (p : Packet) (offset : Nat) : Nat :=\n  if (p.page (offset / 4096)).testBit (4095 - offset % 4096) then 1 else 0\n\n/-- Read a big-endian field. A decoded width is less than 128, so at most two\n    successive 4096-bit pages contribute to the result. -/\ndef Packet.window (p : Packet) (offset width : Nat) : Nat :=\n  let pageIndex := offset / 4096\n  let remaining := 4096 - offset % 4096\n  if width ≤ remaining then\n    (p.page pageIndex >>> (remaining - width)) % 2^width\n  else\n    let tailWidth := width - remaining\n    ((p.page pageIndex % 2^remaining) <<< tailWidth) +\n      (p.page (pageIndex + 1) >>> (4096 - tailWidth))\n\n",
    "def Packet.bit (p : Packet) (offset : Nat) : Nat :=\n  if (p.page (offset / 8192)).testBit (8191 - offset % 8192) then 1 else 0\n\n/-- Read a big-endian field. A decoded width is less than 128, so at most two\n    successive 8192-bit pages contribute to the result. -/\ndef Packet.window (p : Packet) (offset width : Nat) : Nat :=\n  let pageIndex := offset / 8192\n  let remaining := 8192 - offset % 8192\n  if width ≤ remaining then\n    (p.page pageIndex >>> (remaining - width)) % 2^width\n  else\n    let tailWidth := width - remaining\n    ((p.page pageIndex % 2^remaining) <<< tailWidth) +\n      (p.page (pageIndex + 1) >>> (8192 - tailWidth))\n\n"
  ],
  [
    "def Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=\n  let (op,j) := p.symbol p.opTree 32 offset 0\n  if copyInstruction op then none else\n    let (keep,_) := p.natural p.keepTree j\n    if keep = 0 then none else some (keep-1)\n\ndef Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=\n  let (op,j) := p.symbol p.opTree 32 offset 0\n",
    "private def Packet.opcode (p : Packet) : Nat → Nat → Nat → Nat × Nat\n  | 0, offset, _ => (0,offset)\n  | fuel+1, offset, node =>\n    let branch := digit 9 p.opTree (2*node+p.bit offset)\n    if branch < 256 then (branch,offset+1) else p.opcode fuel (offset+1) (branch-256)\n\ndef Packet.destination (p : Packet) (_position offset : Nat) : Option Nat :=\n  let (tag,j) := p.opcode 32 offset 0\n  if 128 ≤ tag then none else if copyInstruction tag then none else some (p.natural p.keepTree j).1\n\ndef Packet.step (p : Packet) (_position offset : Nat) : Step × Nat :=\n  let (tag,j) := p.opcode 32 offset 0\n  let op := tag%128\n"
  ],
  [
    "    let (_,k) := p.natural p.keepTree j\n    if 75 ≤ op",
    "    let k := if 128 ≤ tag then j else (p.natural p.keepTree j).2\n    if 75 ≤ op"
  ],
  [
    "import Mathlib.Data.Fintype.Fin",
    "import Mathlib.Data.Fintype.Fin\nimport Mathlib.Data.Nat.BitIndices"
  ],
  [
    "namespace W402.ByteDegree",
    "namespace W402.SparseRows\n\n/-- Locate the high bit, remove it, and list all set positions in increasing order. -/\ndef labels : Nat → Nat → List Nat\n  | 0, _ => []\n  | fuel+1, word =>\n    if word = 0 then [] else labels fuel (word % 2^word.log2) ++ [word.log2]\n\nprivate theorem lower_bit {word i : Nat} (h : i ∈ (word % 2^word.log2).bitIndices) :\n    i < word.log2 := by\n  have bit := Nat.mem_bitIndices.mp h\n  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true_iff] at bit\n  exact of_decide_eq_true bit.1\n\nprivate theorem split_high (word : Nat) (nz : word ≠ 0) :\n    (word % 2^word.log2).bitIndices ++ [word.log2] = word.bitIndices := by\n  refine List.SortedLT.eq_of_mem_iff ?_ Nat.bitIndices_sorted ?_\n  · apply List.Pairwise.sortedLT\n    apply List.pairwise_append.mpr\n    refine ⟨Nat.bitIndices_sorted.pairwise, by simp, ?_⟩\n    intro i hi j hj\n    obtain rfl := List.mem_singleton.mp hj\n    exact lower_bit hi\n  · intro i\n    simp only [List.mem_append, List.mem_singleton, Nat.mem_bitIndices,\n      Nat.testBit_mod_two_pow, Bool.and_eq_true_iff, decide_eq_true_eq]\n    constructor\n    · rintro (⟨_, h⟩ | rfl)\n      · exact h\n      · exact Nat.testBit_log2 nz\n    · intro bit\n      by_cases lt : i < word.log2\n      · exact Or.inl ⟨lt,bit⟩\n      · right\n        have lower := Nat.ge_two_pow_of_testBit bit\n        have upper := ((Nat.log2_eq_iff nz).mp (rfl : word.log2 = word.log2)).2\n        by_contra ne\n        have impossible : 2^(word.log2+1) ≤ 2^i :=\n          Nat.pow_le_pow_right (by decide) (show word.log2+1 ≤ i by omega)\n        omega\n\ntheorem labels_eq (fuel word : Nat) (cap : word < 2^fuel) : labels fuel word = word.bitIndices := by\n  induction fuel generalizing word with\n  | zero =>\n    have empty : word = 0 := by simpa using cap\n    simp [empty,labels]\n  | succ fuel ih =>\n    by_cases empty : word = 0\n    · simp [empty,labels]\n    · have high : word.log2 ≤ fuel := Nat.le_of_lt_succ ((Nat.log2_lt empty).mpr cap)\n      have rest : word % 2^word.log2 < 2^fuel :=\n        (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) high)\n      rw [labels, if_neg empty, ih _ rest, split_high word empty]\n\nend W402.SparseRows\n\nnamespace W402.ByteDegree"
  ],
  [
    "private def PackedBoard.weight ",
    "private def PackedBoard.setNeighbors (b : PackedBoard) : Nat → List Nat :=\n  lookupRow (collectRows (fun i => W402.SparseRows.labels b.size (b.rowBits i)) 0 b.size)\n\nprivate theorem PackedBoard.setNeighbors_eq (b : PackedBoard) : b.setNeighbors = b.diagram.cachedNeighbors := by\n  rw [Diagram.cachedNeighbors_eq]\n  funext i\n  unfold PackedBoard.setNeighbors\n  rw [lookup_collect]\n  by_cases inside : i < b.size\n  · rw [if_pos inside, Nat.zero_add, W402.SparseRows.labels_eq]\n    · refine List.SortedLT.eq_of_mem_iff Nat.bitIndices_sorted ?_ ?_\n      · rw [Diagram.neighbors, if_pos inside]\n        exact (List.Pairwise.filter _ List.pairwise_lt_range).sortedLT\n      · intro j\n        exact Nat.mem_bitIndices.trans (b.rowBits_mem i j)\n    · rw [PackedBoard.rowBits, if_pos inside]\n      exact Nat.mod_lt _ (Nat.two_pow_pos _)\n  · simp [inside, Diagram.neighbors, PackedBoard.diagram]\n\nprivate def PackedBoard.weight "
  ],
  [
    "W402.EndpointMasks.sweepRowsAll b.diagram.cachedNeighbors b.rowBits b.size u",
    "W402.EndpointMasks.sweepRowsAll b.setNeighbors b.rowBits b.size u"
  ],
  [
    "  rw [b.quickReject_eq, b.diagram.guardedPre_eq]",
    "  rw [b.setNeighbors_eq, b.quickReject_eq, b.diagram.guardedPre_eq]"
  ],
  [
    "/-- Enumerate set-bit positions in ascending order. All boards have at most 21 vertices. -/\nprivate def walkBits : Nat → Nat → List Nat\n  | 0, _ => []\n  | fuel+1, mask =>\n    if mask = 0 then [] else\n      let rest := mask &&& (mask-1)\n      (mask-rest).log2 :: walkBits fuel rest\n\n",
    ""
  ],
  [
    "leading ++ walkBits order others",
    "leading ++ W402.SparseRows.labels order others"
  ],
  [
    "structure SmallGraph where\n  rows : List Nat\n  marks : Nat\n\ndef SmallGraph.row (g : SmallGraph) (u : Nat) : Nat := g.rows[u]?.getD 0\n\n",
    "structure SmallGraph where\n  row : Nat → Nat\n\n"
  ],
  [
    "def fromBoard (d : PackedBoard) : SmallGraph :=\n  let rows := (List.range d.size).map fun i => (d.edges >>> (22*i)) % 4194304\n  ⟨rows, d.marks⟩\n\n",
    "def fromBoard (d : PackedBoard) : SmallGraph :=\n  ⟨fun i => if i < d.size then (d.edges >>> (22*i)) % 4194304 else 0⟩\n\n/-- Reading one row agrees with extracting it from the full list of decoded rows. -/\ntheorem fromBoard_row (d : PackedBoard) (i : Nat) : (fromBoard d).row i =\n    ((List.range d.size).map fun j => (d.edges >>> (22*j)) % 4194304)[i]?.getD 0 := by\n  by_cases inside : i < d.size <;> simp [fromBoard, inside]\n\n"
  ]
]){
  if(final.split(old).length!==2)throw Error('source anchor: '+old.slice(0,60));
  final=final.replace(old,()=>fresh);
}
const after=readMarked(final,profiles);
const plain=x=>JSON.stringify(x,(_k,v)=>typeof v==='bigint'?v.toString():v);
for(let i=0;i<before.length;i++){
  if(plain(before[i].events)!==plain(after[i].events)||after[i].end!==encoded.table[i].bits)throw Error('graph certificate discrepancy');
}
if(digest(final)!=="c60f50e6dfe31c8cd64d7e3222e2e42d101d8b5776cea6449db158753b43fa4b")throw Error('candidate SHA-256');
const graph=[],views=[],exhaustive=checkRows();
for(let order=3;order<=21;order++){
  const literal=JSON.parse(readFileSync(new URL('packed/order'+String(order).padStart(2,'0')+'.json',base),'utf8'));
  const argumentsForBoard=[order,literal,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64')];
  graph.push(profileSparse(...argumentsForBoard));
  views.push(auditPackedRows(...argumentsForBoard));
}
writeFileSync(output,final);
console.log(JSON.stringify({sha256:digest(final),bytes:Buffer.byteLength(final),graph,views,exhaustive,packets:encoded.table},null,2));
