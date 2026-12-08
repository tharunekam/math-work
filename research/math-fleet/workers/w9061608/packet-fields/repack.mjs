import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';

const [input,output]=process.argv.slice(2);
if(!output)throw Error('usage: node repack.mjs WALK_CANDIDATE_LEAN OUTPUT_LEAN');
const digest=s=>createHash('sha256').update(s).digest('hex');
const source=readFileSync(input,'utf8');
if(digest(source)!=="2203aaac8624bcfc291ebc2765a67322816185c00909d318fd97f08a35fbfe3e")throw Error('unexpected Hamilton-walk baseline');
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

function getValues(events){const fields=[[],[],[],[]];for(const e of events){if(e.copy){fields[0].push(e.old);if(e.rank!==null)fields[1].push(e.rank)}else{for(const r of e.paths)fields[2].push(r);fields[3].push(e.keep)}}return fields;}function readFused(source, profiles) {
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
function readFields(source, profiles) {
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
        const rank = [25,47,48].includes(op) ? natural(trees[2]) : null;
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
function encodeFields(events, trees) {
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
    const limit = index===1?96n:index===3?24n:0n;
    if(value<limit){symbol(index, Number(value));return;}
    value-=limit;
    const w = width(value);
    symbol(index, Number(limit)+w);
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

function convertFields(source,profiles){
  const packets=readFused(source,profiles);
  const sections=source.split(/(?=^namespace W402\.LongestPath\.Fixed\.P\d\d$)/m),statistics=[];
  for(const p of packets){
    const trees=[...p.trees],fields=getValues(p.events);
    for(const [index,field,limit] of [[1,0,96],[3,2,24]]){
      trees[index]=symbolTree(fields[field].map(v=>v<BigInt(limit)?Number(v):limit+width(v-BigInt(limit))));
    }
    const encoded=encodeFields(p.events,trees);
    const index=p.order-2;
    sections[index]=sections[index].replace(/^private def page [^\n]+\n(?:  let branch[^\n]+\n)?  [^\n]+/m,()=>writePageTable(encoded.pages));
    sections[index]=sections[index].replace(/⟨page, [^⟩]+⟩/,'⟨page, '+trees.map(t=>'0x'+t.toString(16)).join(', ')+'⟩');
    statistics.push({order:p.order,oldBits:p.end,bits:encoded.length,smallSlots:fields[0].filter(v=>v<96n).length,smallPaths:fields[2].filter(v=>v<24n).length});
  }
  return {source:sections.join(''),statistics};
}
const original=readFused(source,profiles);
const coded=convertFields(source,profiles);
let result=coded.source;
for(const [before,after] of [
  [
    "def Packet.codes ",
    "/-- Read a common literal directly or a Huffman-coded magnitude above the cutoff. -/\ndef Packet.field (p : Packet) (tree cutoff offset : Nat) : Nat × Nat :=\n  let (tag, next) := p.symbol tree 32 offset 0\n  if tag < cutoff then (tag, next) else\n    let width := tag-cutoff\n    (cutoff + 2^width + p.window next width - 1, next+width)\n\ndef Packet.codes "
  ],
  [
    "p.natural p.pathTree i",
    "p.field p.pathTree 24 i"
  ],
  [
    "p.natural p.oldTree j",
    "p.field p.oldTree 96 j"
  ],
  [
    "let (count,h) := p.natural p.pathTree k",
    "let (count,h) := p.field p.pathTree 24 k"
  ],
  [
    "let (route,after) := p.natural p.pathTree k",
    "let (route,after) := p.field p.pathTree 24 k"
  ],
  [
    "/-- Test the side of the longest path before asking for an endpoint witness. -/",
    "private def degreeTable {n : Nat} (f : Fin n → Nat) : Fin n → Nat :=\n  let values := Array.ofFn f\n  fun v => values[v.val]?.getD 0\n\nprivate theorem degreeTable_eq {n : Nat} (f : Fin n → Nat) : degreeTable f = f := by\n  funext i\n  simp [degreeTable, Array.getElem?_ofFn, i.isLt]\n\nprivate theorem flag_iff_inside (n i : Nat) (test : Nat → Bool) :\n    (flags n test).testBit i = true ↔ i < n ∧ test i = true := by\n  refine ⟨flags_true, ?_⟩\n  rintro ⟨hi, active⟩\n  apply (W402.EndpointMasks.member_unionMasks _ _).mpr\n  refine ⟨2^i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩, ?_⟩\n  · simp [active]\n  · simp [Nat.testBit_two_pow]\n\nprivate def PackedBoard.hazard (b : PackedBoard) (deg : Fin b.size → Nat) (i : Nat) : Bool :=\n  if h : i < b.size then decide (b.diagram.marked i = true ∨ 4 ≤ deg ⟨i,h⟩) else false\n\nprivate theorem PackedBoard.meets_hazard (b : PackedBoard) (deg : Fin b.size → Nat) (v : Fin b.size) :\n    b.rowBits v &&& flags b.size (b.hazard deg) ≠ 0 ↔\n      ∃ w : Fin b.size, b.diagram.edge v w = true ∧ (b.diagram.marked w = true ∨ 4 ≤ deg w) := by\n  constructor\n  · intro h\n    obtain ⟨j, hj⟩ := Nat.exists_testBit_ne_of_ne h\n    have live : (b.rowBits v &&& flags b.size (b.hazard deg)).testBit j = true := by\n      cases p : (b.rowBits v &&& flags b.size (b.hazard deg)).testBit j <;> simp_all\n    rw [Nat.testBit_and] at live\n    obtain ⟨r, m⟩ := Bool.and_eq_true_iff.mp live\n    have edge := Diagram.mem_neighbors.mp ((b.rowBits_mem v j).mp r)\n    have mark := ((flag_iff_inside _ _ _).mp m).2\n    exact ⟨⟨j,edge.2.1⟩, edge.2.2, by simpa [PackedBoard.hazard, edge.2.1] using mark⟩\n  · rintro ⟨w, edge, mark⟩ empty\n    have r := (b.rowBits_mem v w).mpr (Diagram.mem_neighbors.mpr ⟨v.isLt, w.isLt, edge⟩)\n    have m := (flag_iff_inside b.size w (b.hazard deg)).mpr\n      ⟨w.isLt, by simpa [PackedBoard.hazard, w.isLt] using mark⟩\n    have bad := congrArg (fun a : Nat => a.testBit w) empty\n    change (b.rowBits v &&& flags b.size (b.hazard deg)).testBit w = (0 : Nat).testBit w at bad\n    simpa [Nat.testBit_and, r, m] using bad\n\nprivate def PackedBoard.quickReject (b : PackedBoard) : Fin b.size → Fin b.size → Bool :=\n  let deg := degreeTable fun v : Fin b.size => (b.diagram.knownRow v).card\n  let bad := flags b.size (b.hazard deg)\n  fun u v => decide (b.diagram.edge v u = false ∧\n    ((b.diagram.marked v = true ∧ 2 ≤ deg v) ∨ (3 ≤ deg v ∧ b.rowBits v &&& bad ≠ 0)))\n\nprivate theorem PackedBoard.quickReject_eq (b : PackedBoard) : b.quickReject = b.diagram.quotaRejects := by\n  funext u v\n  simp only [PackedBoard.quickReject, degreeTable_eq, PackedBoard.meets_hazard, Diagram.quotaRejects]\n\n/-- Test the side of the longest path before asking for an endpoint witness. -/"
  ],
  [
    "private def Diagram.guardedPre (d : Diagram) (order : Nat)",
    "private def Diagram.guardedPre (d : Diagram) (reject : Fin d.size → Fin d.size → Bool) (order : Nat)"
  ],
  [
    "d.edge u.val j = false ∧ d.quotaRejects u v = false ∧\n        (j < order",
    "d.edge u.val j = false ∧ reject u v = false ∧\n        (j < order"
  ],
  [
    "d.guardedPre order u flag = d.precheck order u flag",
    "d.guardedPre d.quotaRejects order u flag = d.precheck order u flag"
  ],
  [
    "(b.diagram.namedMask (b.diagram.guardedPre order u flag))",
    "(b.diagram.namedMask (b.diagram.guardedPre b.quickReject order u flag))"
  ],
  [
    "  rw [b.diagram.guardedPre_eq]",
    "  rw [b.quickReject_eq, b.diagram.guardedPre_eq]"
  ],
  [
    "def PackedBoard.positiveEmbedding (s t : PackedBoard) (image : Nat → Nat) : Bool :=\n",
    "/-- Tabulate a map on the finite source of an embedding. -/\nprivate def coordinateTable (n : Nat) (f : Nat → Nat) : Nat → Nat :=\n  let coords := Array.ofFn fun i : Fin n => f i.val\n  fun i => if h : i < coords.size then coords[i] else f i\n\nprivate theorem coordinateTable_eq (n : Nat) (f : Nat → Nat) : coordinateTable n f = f := by\n  funext i\n  by_cases h : i < n <;> simp [coordinateTable, h]\n\ndef PackedBoard.positiveEmbedding (s t : PackedBoard) (image : Nat → Nat) : Bool :=\n  let image := coordinateTable s.size image\n"
  ],
  [
    "    (ok : s.positiveEmbedding t image = true) : s.diagram.checkEmbedding t.diagram image = true := by\n",
    "    (ok : s.positiveEmbedding t image = true) : s.diagram.checkEmbedding t.diagram image = true := by\n  unfold PackedBoard.positiveEmbedding at ok\n  rw [coordinateTable_eq] at ok\n"
  ],
  [
    "    simpa [Nat.testBit_and, r, m] using bad",
    "    simp [Nat.testBit_and, r, m] at bad"
  ]
]){
  if(result.split(before).length!==2)throw Error('source anchor: '+before.slice(0,60));
  result=result.replace(before,()=>after);
}
const readBack=readFields(result,profiles);
const comparable=x=>JSON.stringify(x,(_k,v)=>typeof v==='bigint'?v.toString():v);
for(let i=0;i<original.length;i++){
  if(comparable(original[i].events)!==comparable(readBack[i].events))throw Error('instruction payload differs at order '+original[i].order);
}
if(digest(result)!=="06201fb0c6773cf959fe0b8f8e4805d97c4ae39fe5477727d6812b8f8b1768ca")throw Error('combined proof SHA-256');
writeFileSync(output,result);
console.log(JSON.stringify({sha256:digest(result),bytes:Buffer.byteLength(result),orders:coded.statistics},null,2));
