import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [worker, candidate, output, variant] = process.argv.slice(2);
if (variant && variant !== '--double') throw Error('unknown rotation mode');
const paired = variant === '--double';
if (!worker || !candidate || !output) throw Error('usage: node recode.mjs W402_WORKER REPAIRED_LEAN OUTPUT [--double]');
const here = dirname(fileURLToPath(import.meta.url));
const base = pathToFileURL(resolve(worker, 'longest-path/complete') + '/');
const { verifyDirect } = await import(new URL('direct/verify.mjs', base));
const { expandBank } = await import(new URL('direct/packed/permutations.mjs', base));
const { unpackWire } = await import(new URL('direct/packed/wire.mjs', base));
const digest = s => createHash('sha256').update(s).digest('hex');
const profile = JSON.parse(readFileSync(join(here, '../verification/independent-graph-replay.json')));
const original = readFileSync(candidate, 'utf8');
if (digest(original) !== 'a611ea504218a46a567f85a8d2a6f29fe734c62b05131705c4eba771b66fb141') {
  throw Error('unexpected repaired candidate');
}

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

function rotationCatalog(n, target) {
  const suffix = [], prefix = [], circles = [];
  for (let cut = n - 1; cut >= 1; cut--) {
    if (cut < n - 1 && (target[n-1] & (1 << (cut-1)))) suffix.push(cut);
  }
  for (let cut = 2; cut < n; cut++) {
    if (target[0] & (1 << cut)) prefix.push(cut);
  }
  if (target[0] & (1 << (n-1))) {
    for(let cut=1; cut<n; cut++) circles.push(cut);
  }
  return [...suffix.map(c=>[c,1]), ...prefix.map(c=>[c,2]),
    ...suffix.map(c=>[c,6]), ...prefix.map(c=>[c,5]),
    ...circles.map(c=>[c,3]), ...circles.map(c=>[c,4])];
}
function rotationVertex(n, cut, form, vertex) {
  if (vertex >= n) return vertex;
  const swap = (form & 4) !== 0, lowReverse = (form & 2) !== 0, highReverse = (form & 1) !== 0;
  const lower = swap ? vertex >= n-cut : vertex < cut;
  if(lower){const i=swap?vertex-(n-cut):vertex;return lowReverse?cut-1-i:i;}
  const i=swap?vertex:vertex-cut;
  return highReverse?n-1-i:cut+i;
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

function observe(packet,order,wire,bank,verify) {
  const score={order,direct:0,fallback:0,bitsBefore:0,rankBits:0,checks:0,ranks:{},catalogSizes:{},forms:{}};
  const directCodes={};
  verify(order,wire,bank,{reuse(event,old,src,marks0,tgt,marks1,image){
     const copy=packet.events[event];
     if(copy.op!==23)throw Error('copy mismatch');
     if(copy.map<2n)return;
     const catalog=rotationCatalog(order,tgt);
     const rank=catalog.findIndex(([cut,form])=>image.every((v,i)=>rotationVertex(order,cut,form,i)===v));
     if(rank<0){score.fallback++;return}
     const [cut,form]=catalog[rank];
     score.direct++;score.bitsBefore+=(copy.map+1n).toString(2).length-1;
     score.rankBits+=Math.floor(Math.log2(rank+1));score.checks+=catalog.length;
     score.ranks[rank]=(score.ranks[rank]??0)+1;
     score.catalogSizes[catalog.length]=(score.catalogSizes[catalog.length]??0)+1;
     score.forms[form]=(score.forms[form]??0)+1;
     directCodes[event]=rank;
  }});
  return {score,directCodes};
}

function transformPackets(source, profiles, ranks, pairs = null) {
  const packets = readPackets(source, profiles);
  const sections = source.split(/(?=^namespace W402\.LongestPath\.Fixed\.P\d\d$)/m);
  const audit = [];
  for (const original of packets) {
    const row = ranks[original.order - 3];
    const baseline = encodePacket(original.events, original.trees);
    if (baseline.length !== original.end || baseline.pages.length !== original.pages.length ||
        baseline.pages.some((p, i) => p.value !== original.pages[i])) {
      throw Error('original compressed packet does not round trip at order ' + original.order);
    }
    const events = original.events.map((event, i) => {
      if (event.op !== 23 || event.map < 2n) return event;
      const direct = row.directCodes[i];
      let map;
      if (direct !== undefined) map = 2n + 2n * BigInt(direct);
      else if (!pairs) map = 2n * event.map - 1n;
      else {
        const pair = pairs[original.order - 3].rankMap[i];
        map = pair === undefined ? 4n * event.map - 3n : 3n + 4n * BigInt(pair);
      }
      return {...event, map};
    });
    const trees = [...original.trees];
    trees[2] = magnitudeTree(events.filter(e => e.op === 23).map(e => e.map));
    const updated = encodePacket(events, trees);
    const at = original.order - 2;
    const definition = writePageTable(updated.pages);
    sections[at] = sections[at].replace(/^private def page [^\n]+\n  [^\n]+/m, () => definition);
    sections[at] = sections[at].replace(/⟨page, [^⟩]+⟩/, () => '⟨page, ' +
      trees.map(x => '0x' + x.toString(16)).join(', ') + '⟩');
    audit.push({order: original.order, originalBits: baseline.length, newBits: updated.length,
      originalPages: baseline.pages.length, newPages: updated.pages.length,
      direct: row.score.direct, fallback: pairs ? pairs[original.order-3].score.remaining : row.score.fallback,
      ...(pairs ? {pairs: pairs[original.order-3].score.matched} : {})});
  }
  return {source: sections.join(''), audit};
}

function auditImages(old, packed, order, wire, bank, verify, paired = false) {
  if (old.events.length !== packed.events.length) throw Error('changed number of graph instructions');
  const count = {order, instructions: old.events.length, identity: 0, reversed: 0, rotations: 0, mixed: 0, edgesChecked: 0};
  if (paired) count.pairs = 0;
  for(let i=0;i<old.events.length;i++) {
    const a=old.events[i], b=packed.events[i];
    if(a.op!==b.op||a.keep!==b.keep||a.old!==b.old||
        (a.paths?.length??0)!==(b.paths?.length??0)||a.paths?.some((p,j)=>p!==b.paths[j])) throw Error('changed graph instruction '+i);
  }
  function referencePaths(rows, path) {
    const right=[],left=[],shifts=[],double=[];
    for(let end=order-3;end>=0;end--) {
      if(rows[path[order-1]]&(1<<path[end]))right.push(path.slice(0,end+1).concat(path.slice(end+1).reverse()));
    }
    for(let next=2;next<order;next++) {
      if(rows[path[0]]&(1<<path[next]))left.push(path.slice(0,next).reverse().concat(path.slice(next)));
    }
    if(rows[path[0]]&(1<<path[order-1])) {
      for(let k=1;k<order;k++) {
        shifts.push(path.slice(k).concat(path.slice(0,k)));
        double.push(path.slice(0,k).reverse().concat(path.slice(k).reverse()));
      }
    }
    return right.concat(left,right.map(p=>p.slice().reverse()),left.map(p=>p.slice().reverse()),double,shifts);
  }
  verify(order,wire,bank,{reuse(event,prior,source,sourceMarks,target,targetMarks,archived){
    const word=packed.events[event].map, baseline=old.events[event].map;
    if(word<2n){if(word!==baseline)throw Error('changed identity/reversal tag');if(word===0n)count.identity++;else count.reversed++;return;}
    const twice = paired && word % 4n === 3n;
    if (word % 2n === 1n && !twice) {
      const decoded = paired ? (word+3n)/4n : (word+1n)/2n;
      if(decoded !== baseline) throw Error('changed mixed-radix witness');
      count.mixed++;
      return;
    }
    const naturalOrder = Array.from({length:order},(_,i)=>i);
    const options = referencePaths(target, naturalOrder);
    let chosen;
    if (twice) {
      const code = Number((word-3n)/4n);
      const first = options[code % options.length];
      if (!first) throw Error('no first rotation');
      chosen = referencePaths(target, first)[Math.floor(code/options.length)];
    } else chosen = options[Number((word-2n)/2n)];
    if(!chosen)throw Error('invalid rotation rank');
    const image=source.map((r,i)=>i<order?chosen[i]:i);
    if(image.some((v,i)=>v!==archived[i])||new Set(image).size!==source.length)throw Error('wrong literal vertex map');
    for(let i=0;i<source.length;i++) {
      if((sourceMarks&(1<<i))&&!(targetMarks&(1<<image[i])))throw Error('mark was lost');
      for(let j=0;j<source.length;j++) if(source[i]&(1<<j)) {
        count.edgesChecked++;
        if(!(target[image[i]]&(1<<image[j])))throw Error('archived edge was lost');
      }
    }
    if(twice) count.pairs++; else count.rotations++;
  }});
  return count;
}

function catalogAt(n, rows, path) {
  const back = [], front = [], circle = [];
  const start = path[0], end = path[n-1];
  for (let cut = n-2; cut >= 1; cut--) if (rows[end] & (1 << path[cut-1])) back.push(cut);
  for (let cut = 2; cut < n; cut++) if (rows[start] & (1 << path[cut])) front.push(cut);
  if (rows[start] & (1 << end)) for (let cut=1; cut<n; cut++) circle.push(cut);
  return [...back.map(k=>[k,1]), ...front.map(k=>[k,2]), ...back.map(k=>[k,6]),
    ...front.map(k=>[k,5]), ...circle.map(k=>[k,3]), ...circle.map(k=>[k,4])];
}
function rankTwice(order, rows, goal) {
  if (!goal.slice(order).every((v,i)=>v===order+i)) return null;
  const start = Array.from({length:order}, (_,i)=>i);
  const options = catalogAt(order, rows, start);
  let best = null;
  for (let first=0; first<options.length; first++) {
    const [k1,f1] = options[first];
    const path = start.map(i=>rotationVertex(order,k1,f1,i));
    const next = catalogAt(order,rows,path);
    for (let second=0; second<next.length; second++) {
      const code=first+options.length*second;
      if(best!==null&&code>=best)continue;
      const [k2,f2]=next[second];
      if (start.every(i=>path[rotationVertex(order,k2,f2,i)]===goal[i])) best=code;
    }
  }
  return best;
}

function scan(p,prior,order,wire,bank,verify){
  const rankMap={},score={order,matched:0,remaining:0,beforeBits:0,afterBits:0,rankCounts:{}};
  verify(order,wire,bank,{reuse(e,earlier,src,sm,tgt,tm,im){
    const old=p.events[e].map;
    if(old<2n||prior.directCodes[e]!==undefined)return;
    const encoded=rankTwice(order,tgt,im);
    if(encoded===null){score.remaining++;return}
    rankMap[e]=encoded;score.matched++;
    score.beforeBits+=(old+1n).toString(2).length-1;
    score.afterBits+=Math.floor(Math.log2(encoded+1));
    score.rankCounts[encoded]=(score.rankCounts[encoded]??0)+1;
  }});
  return {rankMap,score};
}

function data(order) {
  const name = 'direct/packed/order' + String(order).padStart(2, '0') + '.json';
  const packed = JSON.parse(readFileSync(new URL(name, base)));
  return [unpackWire(Buffer.from(packed.wire, 'base64')),
    expandBank(order, Buffer.from(packed.bank, 'base64'))];
}

const packets = readPackets(original, profile);
const ranks = packets.map(packet => observe(packet, packet.order, ...data(packet.order), verifyDirect));
const pairs = paired ? packets.map((p, i) => scan(p, ranks[i], p.order, ...data(p.order), verifyDirect)) : null;
const updated = transformPackets(original, profile, ranks, pairs);
let candidateText = updated.source;
for (const [old, replacement] of JSON.parse(readFileSync(join(here, paired ? 'paired-edits.json' : 'decoder-edits.json')))) {
  if (candidateText.split(old).length !== 2) throw Error('decoder source does not match');
  candidateText = candidateText.replace(old, replacement);
}
const hash = digest(candidateText);
const expected = paired ? '4612acbe7c1d326e9b83bab71b76cf7418488976f83834c5f4a32ba9c573b71b' : '867fd84312a827790361dff0d217a98ef21e31abb5d0da0e5ff56e54c84011bb';
if (hash !== expected) {
  throw Error('assembled source hash differs');
}
const restored = readPackets(candidateText, profile);
const verified = packets.map((p, i) => auditImages(p, restored[i], p.order, ...data(p.order), verifyDirect, paired));
const report = {source_sha256: hash, bytes: Buffer.byteLength(candidateText),
  packets: updated.audit, verified};
mkdirSync(output, {recursive: true});
writeFileSync(join(output, paired ? 'TwoRotationCandidate.lean' : 'RotationCandidate.lean'), candidateText);
writeFileSync(join(output, paired ? 'paired-replay.json' : 'replay.json'), JSON.stringify(report, null, 2) + '\n');
console.log(JSON.stringify({source_sha256: hash, bytes: report.bytes,
  direct: verified.reduce((n, row) => n + row.rotations, 0),
  pairs: verified.reduce((n, row) => n + (row.pairs || 0), 0),
  mixed: verified.reduce((n, row) => n + row.mixed, 0)}));
