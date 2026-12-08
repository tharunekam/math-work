import {createHash} from 'node:crypto';
import {readFileSync, writeFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';

const [directDir,input,output]=process.argv.slice(2);
if(!output)throw Error('usage: node repack.mjs W402_DIRECT_DIR PACKET_FIELDS_LEAN OUTPUT_LEAN');
const base=pathToFileURL(resolve(directDir)+'/');
const {verifyDirect}=await import(new URL('verify.mjs',base));
const {unpackWire}=await import(new URL('packed/wire.mjs',base));
const {expandBank}=await import(new URL('packed/permutations.mjs',base));
const digest=s=>createHash('sha256').update(s).digest('hex');
const source=readFileSync(input,'utf8');
if(digest(source)!=="06201fb0c6773cf959fe0b8f8e4805d97c4ae39fe5477727d6812b8f8b1768ca")throw Error('unexpected packet-fields baseline');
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

function getValues(events){const fields=[[],[],[],[]];for(const e of events){if(e.copy){fields[0].push(e.old);if(e.rank!==null)fields[1].push(e.rank)}else{for(const r of e.paths)fields[2].push(r);fields[3].push(e.keep)}}return fields;}function readFields(source, profiles) {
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
function commonRanks(values,limit){const freq=new Map();for(const x of values)if(x<4096n)freq.set(x,(freq.get(x)||0)+1); return [...freq].sort((a,b)=>b[1]-a[1]||Number(a[0]-b[0])).slice(0,limit).map(e=>e[0]);}function encodeDict(events, trees, lookup) {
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

function dictionaryPages(source,profiles){
  const packets=readFields(source,profiles);
  const sections=source.split(/(?=^namespace W402\.LongestPath\.Fixed\.P\d\d$)/m),stats=[];
  for(const p of packets){
    const trees=[...p.trees];
    const ranks=getValues(p.events)[1],dict=commonRanks(ranks,8);
    const table=new Map(dict.map((n,i)=>[n,i]));
    trees[2]=symbolTree(ranks.map(v=>table.has(v)?table.get(v):8+width(v)));
    const encoded=encodeDict(p.events,trees,table);
    let word=0n;dict.forEach((n,i)=>{word|=n<<BigInt(12*i)});
    trees.push(word);
    const index=p.order-2;
    sections[index]=sections[index].replace(/^private def page [^\n]+\n(?:  let branch[^\n]+\n)?  [^\n]+/m,()=>writePageTable(encoded.pages));
    sections[index]=sections[index].replace(/⟨page, [^⟩]+⟩/,'⟨page, '+trees.map(t=>'0x'+t.toString(16)).join(', ')+'⟩');
    stats.push({order:p.order,oldBits:p.end,bits:encoded.length,common:ranks.filter(v=>table.has(v)).length,total:ranks.length});
  }
  return {source:sections.join(''),stats};
}
function auditWeights(source) {
  const match=source.match(/private def byteWeight[^\n]+\n  \(0x([0-9a-f]+) >>>/);
  if(!match)throw Error('missing Lean byte-weight table');
  const packed=BigInt('0x'+match[1]);
  const weights=Array.from({length:256},(_,b)=>Number((packed>>BigInt(4*b))&15n));
  const n=2**24,previous=new Uint8Array(n),byDegree=Array(25).fill(0);
  for(let row=0;row<n;row++){
    const expected=(row&1)+previous[row>>>1];
    const actual=weights[row&255]+weights[(row>>>8)&255]+weights[row>>>16];
    if(actual!==expected)throw Error('row population count '+row);
    previous[row]=expected;
    byDegree[actual]++;
  }
  return {allRows:n,byDegree,weights};
}
function auditGraphDegrees(order,data,verifyDirect,unpackWire,expandBank,fromBase64,bytes) {
  const m={order,pivots:0,degreeQueries:0,oldFiniteUniverseVisits:0,byteLookups:0,jointMarkTests:0,quotaComparisons:0};
  const pop=x=>bytes[x&255]+bytes[(x>>>8)&255]+bytes[(x>>>16)&255];
  const direct=x=>{let n=0;for(let v=x;v;v&=v-1)n++;return n;};
  verifyDirect(order,unpackWire(fromBase64(data.wire)),expandBank(order,fromBase64(data.bank)),{pivot(_id,pivot,g,marks){
    const degrees=g.map(pop),old=g.map(direct);
    if(degrees.some((n,i)=>n!==old[i])||pop(marks)!==direct(marks))throw Error('board table');
    let danger=marks;for(let i=0;i<g.length;i++)if(degrees[i]>=4)danger|=1<<i;
    const absent=(row,deg)=>g.every((_v,i)=>!((row>>i)&1)||(!((marks>>i)&1)&&deg[i]<4));
    const fresh=degrees[pivot]===2 && pop(marks)<2 && absent(g[pivot],degrees);
    if(fresh!==(old[pivot]===2 && direct(marks)<2 && !(g[pivot]&danger)))throw Error('mark disagreement');
    for(let i=0;i<g.length;i++){
      const a=!(g[i]&(1<<pivot)) && (Boolean(marks&(1<<i)) && degrees[i]>=2 || degrees[i]>=3 && Boolean(g[i]&danger));
      const b=!(g[i]&(1<<pivot)) && (Boolean(marks&(1<<i)) && old[i]>=2 || old[i]>=3 && !absent(g[i],old));
      if(a!==b)throw Error('quota disagreement');
    }
    m.pivots++;m.jointMarkTests++;m.quotaComparisons+=g.length;
    m.degreeQueries+=g.length;m.oldFiniteUniverseVisits+=g.length*g.length;m.byteLookups+=3*g.length;
  }});
  return m;
}
const before=readFields(source,profiles), encoded=dictionaryPages(source,profiles);
let final=encoded.source;
for(const [a,b] of [
  [
    "theorem Longest.of_same_length {xs ys : List V} (longest : Longest R xs)\n    (simple : ys.Nodup) (chain : ys.IsChain R) (same : ys.length = xs.length) :\n    Longest R ys := by\n  refine ⟨simple, chain, ?_⟩\n  intro other distinct linked\n  rw [same]\n  exact longest.maximal other distinct linked\n\n",
    ""
  ],
  [
    "theorem Longest.reversed (symm : ∀ {u v : V}, R u v → R v u)\n    {xs : List V} (longest : Longest R xs) : Longest R xs.reverse := by\n  refine ⟨List.nodup_reverse.mpr longest.simple, ?_, ?_⟩\n  · apply List.isChain_reverse.mpr\n    exact longest.chain.imp_of_mem_imp (fun _ _ _ _ h => symm h)\n  · intro ys distinct linked\n    simpa only [List.length_reverse] using longest.maximal ys distinct linked\n\n",
    ""
  ],
  [
    "theorem exposed_neighbor_named {V : Type*} {R : V → V → Prop} {n : Nat}\n    (names : Fin n → V) (order : List (Fin n)) {tail : List V} {v w : V}\n    (longest : Longest R (tail ++ [v])) (support : order.map names = tail ++ [v])\n    (edge : R v w) : ∃ i ∈ order, names i = w := by\n  have present := longest.endpoint_neighbor edge\n  rw [← support] at present\n  exact List.mem_map.mp present\n\n",
    ""
  ],
  [
    "theorem Named.longest_order {V : Type*} {R : V → V → Prop} {deg : V → Nat} {n k : Nat}\n    {E : Fin n → Fin n → Prop} {M : Fin n → Prop} (real : Named V R deg n E M)\n    (labels : List (Fin n)) (simple : labels.Nodup) (edges : labels.IsChain E)\n    (length : labels.length = k)\n    (cap : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ k) :\n    Longest R (labels.map real.name) := by\n  refine ⟨List.Nodup.map real.name.injective simple,\n    List.isChain_map_of_isChain _ real.holds edges, ?_⟩\n  intro ys unique linked\n  rw [List.length_map, length]\n  exact cap ys unique linked\n\n",
    ""
  ],
  [
    "import Mathlib.Data.Fintype.Card",
    "import Mathlib.Data.Fintype.Card\nimport Mathlib.Data.Fintype.Fin"
  ],
  [
    "namespace W402.PathChecks",
    "namespace W402.ByteDegree\n\nprivate def ones : Nat → Nat → Nat\n  | 0, _ => 0\n  | w+1, x => x%2 + ones w (x/2)\n\nprivate theorem ones_zero (w : Nat) : ones w 0 = 0 := by\n  induction w with\n  | zero => rfl\n  | succ w ih => simpa [ones] using ih\n\n/-- Cardinality of the vertices selected by the low bits of an incidence row. -/\nprivate theorem card_bits (width word : Nat) :\n    (Finset.univ.filter (fun v : Fin width => word.testBit v.val = true)).card = ones width word := by\n  induction width generalizing word with\n  | zero => simp [ones]\n  | succ width ih =>\n    rw [Fin.card_filter_univ_succ']\n    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ]\n    rw [ih, ones]\n    have low : (if word.testBit 0 = true then 1 else 0) = word % 2 := by\n      by_cases odd : word % 2 = 1\n      · simp [Nat.testBit_zero, odd]\n      · have even : word % 2 = 0 := by omega\n        simp [Nat.testBit_zero, even]\n    exact congrArg (fun x : Nat => x + ones width (word / 2)) low\n\nprivate theorem ones_append : ∀ k m x, ones (k+m) x = ones k x + ones m (x/2^k)\n  | 0, m, x => by simp [ones]\n  | k+1, m, x => by\n    simp only [Nat.succ_add, ones, ones_append k m (x/2), Nat.div_div_eq_div_mul,\n      Nat.pow_succ, Nat.mul_comm 2 (2^k), Nat.add_assoc]\n\nprivate def byteWeight (word : Nat) : Nat :=\n  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4*(word%256))) % 16\n\nprivate theorem byteWeight_eq (x : Nat) : byteWeight x = ones 8 x := by\n  have entries : ∀ k : Fin 256, byteWeight k = ones 8 k := by decide +kernel\n  let k : Fin 256 := ⟨x%256, Nat.mod_lt _ (by decide)⟩\n  calc\n    byteWeight x = byteWeight k := by simp [byteWeight, k]\n    _ = ones 8 k := entries k\n    _ = ones 8 x := by\n      rw [← card_bits 8 k, ← card_bits 8 x]\n      apply congrArg Finset.card\n      ext i\n      simp [k, show 256 = 2^8 by decide, Nat.testBit_mod_two_pow, i.isLt]\n\n/-- Population count for a bounded incidence row, with a general-width fallback. -/\ndef weight (width word : Nat) : Nat :=\n  if width ≤ 24 then\n    byteWeight word + (byteWeight (word/256) + byteWeight (word/256/256))\n  else ones width word\n\ntheorem weight_eq_card (width word : Nat) (h : word < 2^width) :\n    weight width word = (Finset.univ.filter (fun v : Fin width => word.testBit v.val = true)).card := by\n  rw [card_bits]\n  unfold weight\n  split\n  · rename_i small\n    calc\n      _ = ones 8 word + (ones 8 (word/256) + ones 8 (word/256/256)) := by simp only [byteWeight_eq]\n      _ = ones 8 word + ones 16 (word/256) := congrArg (ones 8 word + ·) (ones_append 8 8 (word/256)).symm\n      _ = ones 24 word := (ones_append 8 16 word).symm\n      _ = ones width word := by\n        have pad := ones_append width (24-width) word\n        rw [show width + (24-width) = 24 by omega, Nat.div_eq_of_lt h, ones_zero, Nat.add_zero] at pad\n        exact pad\n  · rfl\n\nend W402.ByteDegree\n\nnamespace W402.PathChecks"
  ],
  [
    "  keepTree : Nat\n",
    "  keepTree : Nat\n  commonRanks : Nat\n"
  ],
  [
    "def Packet.codes ",
    "private def Packet.rank (p : Packet) (offset : Nat) : Nat × Nat :=\n  let (tag,next) := p.symbol p.mapTree 32 offset 0\n  if tag < 8 then (digit 12 p.commonRanks tag, next) else\n    let width := tag-8\n    (2^width + p.window next width - 1, next+width)\n\ndef Packet.codes "
  ],
  [
    "p.natural p.mapTree k",
    "p.rank k"
  ],
  [
    "private def degreeTable ",
    "private def PackedBoard.weight (b : PackedBoard) (v : Fin b.size) : Nat :=\n  W402.ByteDegree.weight b.size (b.rowBits v)\n\nprivate theorem PackedBoard.weight_eq (b : PackedBoard) (v : Fin b.size) :\n    b.weight v = (b.diagram.knownRow v).card := by\n  have cap : b.rowBits v < 2^b.size := by\n    rw [PackedBoard.rowBits, if_pos v.isLt]\n    exact Nat.mod_lt _ (by positivity)\n  rw [PackedBoard.weight, W402.ByteDegree.weight_eq_card _ _ cap]\n  apply congrArg Finset.card\n  ext j\n  simp only [Diagram.knownRow, Finset.mem_filter, Finset.mem_univ, true_and]\n  exact ((b.rowBits_mem v j).trans Diagram.mem_neighbors).trans\n    ⟨fun h => h.2.2, fun h => ⟨v.isLt, j.isLt, h⟩⟩\n\nprivate def degreeTable "
  ],
  [
    "let deg := degreeTable fun v : Fin b.size => (b.diagram.knownRow v).card",
    "let deg := degreeTable b.weight"
  ],
  [
    "degreeTable_eq, PackedBoard.meets_hazard, Diagram.quotaRejects]",
    "degreeTable_eq, PackedBoard.meets_hazard, PackedBoard.weight_eq, Diagram.quotaRejects]"
  ],
  [
    "d.diagram.marked u = false ∧ (d.diagram.knownRow ⟨u, inside⟩).card < 3",
    "d.diagram.marked u = false ∧ d.weight ⟨u, inside⟩ < 3"
  ],
  [
    "simp only [decode, data, dif_pos inside] at found",
    "simp only [decode, data, dif_pos inside, PackedBoard.weight_eq] at found"
  ],
  [
    "private def PackedBoard.quickReject ",
    "private def PackedBoard.quickMark (b : PackedBoard) (u : Fin b.size) : Bool :=\n  let deg := degreeTable b.weight\n  decide (deg u = 2 ∧ b.diagram.markSet.card < 2 ∧ ∀ v : Fin b.size,\n    b.diagram.edge u v = true → b.diagram.marked v = false ∧ deg v < 4)\n\nprivate theorem PackedBoard.quickMark_eq (b : PackedBoard) (u : Fin b.size) :\n    b.quickMark u = b.diagram.markTest u := by\n  simp only [PackedBoard.quickMark, degreeTable_eq, PackedBoard.weight_eq, Diagram.markTest]\n\nprivate def PackedBoard.quickReject "
  ],
  [
    "  let keep := b.bitSurvivors order u flag\n  BoardEdit.choices b.size (d.markTest u)",
    "  let keep := b.bitSurvivors order u flag\n  BoardEdit.choices b.size (b.quickMark u)"
  ],
  [
    "  rw [storedPivot_eq]\n  let flag",
    "  rw [storedPivot_eq, b.quickMark_eq]\n  let flag"
  ]
]){
  if(final.split(a).length!==2)throw Error('unexpected source anchor: '+a.slice(0,60));
  final=final.replace(a,()=>b);
}
const after=readRankDict(final,profiles);
const plain=x=>JSON.stringify(x,(_k,v)=>typeof v==='bigint'?v.toString():v);
for(let i=0;i<before.length;i++)if(plain(before[i].events)!==plain(after[i].events))throw Error('instruction mismatch');
if(digest(final)!=="a8a799c5853831d66899071ee43cb9df306b6c68d1c5b3ebb48342e1ec6000fd")throw Error('source checksum');
const {weights,...rows}=auditWeights(final);
const orders=[];
for(let order=3;order<=21;order++){
  const data=JSON.parse(readFileSync(new URL('packed/order'+String(order).padStart(2,'0')+'.json',base),'utf8'));
  orders.push(auditGraphDegrees(order,data,verifyDirect,unpackWire,expandBank,s=>Buffer.from(s,'base64'),weights));
}
writeFileSync(output,final);
console.log(JSON.stringify({sha256:digest(final),bytes:Buffer.byteLength(final),rows,orders,packets:encoded.stats},null,2));
