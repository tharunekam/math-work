/** Reproduce the order-19 fixed-cycle exclusions for unrestricted or single exceptional vertices. */
import {createHash} from "node:crypto";
import {mkdirSync,writeFileSync} from "node:fs";
import {join} from "node:path";

function rangeRingRows(order, marks, nodeLimit = 80000) {
  const originals = [...marks, ...Array.from({length: order}, (_, i) => i).filter(i => !marks.includes(i))];
  const label = Array.from({length: order}, (_, i) => originals.indexOf(i));
  const ring = Array.from({length: 16}, (_, i) => [label[i], label[(i + 1) % 16]]);
  const neighbors = new Int32Array(order);
  const universe = (1 << order) - 1;
  const radix = 1048576;
  const edge = (a, b) => Math.min(a, b) * order + Math.max(a, b);
  const lowest = bits => 31 - Math.clz32(bits & -bits);
  function toggle(a, b) {
    neighbors[a] ^= 1 << b;
    neighbors[b] ^= 1 << a;
  }
  function population(bits) {
    let count = 0;
    for (; bits; bits &= bits - 1) count++;
    return count;
  }
  for (const [u, v] of ring) toggle(u, v);
  const initial = neighbors.slice();

  // A copy fixes each marked vertex individually. The first permutation is the identity.
  const permutations = [];
  const external = Array.from({length: order - 16}, (_,i) => i + 16);
  const outside = [];
  function permutationsOf(prefix, rest) {
    if (!rest.length) { outside.push(prefix); return; }
    for (const v of rest) permutationsOf([...prefix,v],rest.filter(w => w !== v));
  }
  permutationsOf([],external);
  const rotations = [];
  for (const sign of [1,-1]) for (let shift=0; shift<16; shift++) {
    if (marks.every(v => v >= 16 || (16+shift+sign*v)%16 === v)) rotations.push([sign,shift]);
  }
  const allowedOutside = outside.filter(perm => marks.every(v => v < 16 || perm[v-16] === v));
  // Limit the index to 192 genuine automorphisms per diagram.
  const sample = Math.max(1, Math.ceil(allowedOutside.length*rotations.length/192));
  for (const [sign,shift] of rotations) {
    for (let j=0; j<allowedOutside.length; j+=sample) {
      const perm = allowedOutside[j];
      permutations.push(originals.map(v => v<16 ? label[(16+shift+sign*v)%16] : label[perm[v-16]]));
    }
  }
  if (!permutations.length || permutations[0].some((v, i) => v !== i)) {
    throw Error("missing identity permutation");
  }
  function renamed(e, permutation) {
    const names = permutations[permutation];
    return edge(names[Math.floor(e / order)], names[e % order]);
  }

  // Paths of three or seven edges close to a forbidden cycle when their endpoints are joined.
  function witnesses(root, candidates) {
    const certificates = Array(order).fill(0);
    let remaining = candidates;
    function walk(u, visited, code, left) {
      let next = neighbors[u] & ~visited;
      if (left === 1) {
        next &= remaining;
        for (; next; next &= next - 1) {
          const v = lowest(next);
          certificates[v] = code * 32 + v + 1;
          remaining &= ~(1 << v);
        }
        return;
      }
      for (; next && remaining; next &= next - 1) {
        const v = lowest(next);
        walk(v, visited | (1 << v), code * 32 + v + 1, left - 1);
      }
    }
    walk(root, 1 << root, root + 1, 3);
    if (remaining) walk(root, 1 << root, root + 1, 7);
    return {certificates, remaining};
  }

  const known = new Map();
  const rows = [];
  const trie = {children: new Map(), row: -1};
  let shortcuts = 0, untrimmed = 0, kept = 0;
  function insert(chords, code) {
    let node = trie;
    for (const e of chords) {
      if (!node.children.has(e)) node.children.set(e, {children: new Map(), row: -1});
      node = node.children.get(e);
    }
    if (node.row < 0) node.row = code;
  }
  function locate(node, chords, start) {
    if (node.row >= 0) return node.row;
    for (let i = start; i < chords.length; i++) {
      const next = node.children.get(chords[i]);
      if (next) {
        const found = locate(next, chords, i + 1);
        if (found >= 0) return found;
      }
    }
    return -1;
  }
  function terminalAt(u) {
    const fixed = neighbors[u], quota = u < marks.length ? 2 : 3, degree = population(fixed);
    if (degree >= quota) return null;
    const found = witnesses(u, universe & ~(fixed | (1 << u)));
    if (population(found.remaining) + degree >= quota) return null;
    return {pivot: u, seen: fixed | found.remaining, certificates: found.certificates};
  }

  function visit() {
    const key = neighbors.join(",");
    if (known.has(key)) return known.get(key);
    const present = [];
    for (let u = 0; u < order; u++) {
      for (let bits = neighbors[u] & ~initial[u]; bits; bits &= bits - 1) {
        const v = lowest(bits);
        if (u < v) present.push(edge(u, v));
      }
    }
    const previous = locate(trie, present, 0);
    if (previous >= 0) {
      known.set(key, previous);
      shortcuts++;
      return previous;
    }

    let pivot = -1, seen = 0, certificates = null, best = Infinity;
    for (let u = 0; u < order; u++) {
      const quota = u < marks.length ? 2 : 3, fixed = neighbors[u], degree = population(fixed);
      if (degree >= quota) continue;
      const found = witnesses(u, universe & ~(fixed | (1 << u)));
      const slack = population(found.remaining) + degree - quota;
      if (slack >= best) continue;
      pivot = u;
      best = slack;
      seen = fixed;
      certificates = found.certificates;
      let extra = found.remaining;
      for (let j = degree; j < quota - 1 && extra; j++) {
        seen |= extra & -extra;
        extra &= extra - 1;
      }
      if (best < 0) break;
    }
    if (pivot < 0) throw Error("a positive-edge diagram satisfies all degree bounds: " + key);

    // Minimize terminal diagrams. Remember the witnesses in the smaller diagram before restoring it.
    if (best < 0 && present.length) {
      const removed = [];
      for (let i = present.length - 1; i >= 0; i--) {
        const e = present[i], u = Math.floor(e / order), v = e % order;
        toggle(u, v);
        let found = terminalAt(pivot);
        for (let other = 0; other < order && !found; other++) {
          if (other !== pivot) found = terminalAt(other);
        }
        if (found) {
          pivot = found.pivot;
          seen = found.seen;
          certificates = found.certificates;
          removed.push([u, v]);
        } else toggle(u, v);
      }
      for (const [u, v] of removed) toggle(u, v);
    }

    const actions = Array(order).fill(0);
    for (let v = 0; v < order; v++) {
      if (v === pivot || (seen & (1 << v))) continue;
      if (certificates[v]) {
        actions[v] = -certificates[v];
      } else {
        toggle(pivot, v);
        actions[v] = visit() + 1;
        toggle(pivot, v);
      }
    }

    // Keep exactly the positive chords used by the continuations, apart from the new branch edge.
    const demanded = new Set();
    for (let v = 0; v < order; v++) {
      const code = actions[v], extra = edge(pivot, v);
      if (!code) continue;
      if (code > 0) {
        const child = (code - 1) % radix, permutation = Math.floor((code - 1) / radix);
        for (const oldEdge of rows[child].chords) {
          const e = renamed(oldEdge, permutation);
          if (e !== extra) demanded.add(e);
        }
      } else {
        const path = [];
        for (let word = -code; word; word = Math.floor(word / 32)) path.unshift(word % 32 - 1);
        for (let k = 0; k < path.length; k++) {
          const a = path[k], b = path[(k + 1) % path.length], e = edge(a, b);
          if (e !== extra && !(initial[a] & (1 << b))) demanded.add(e);
        }
      }
    }
    const chords = [...demanded].sort((a, b) => a - b);
    if (chords.some(e => !present.includes(e))) throw Error("a required chord is absent");
    const simpler = locate(trie, chords, 0);
    if (simpler >= 0) {
      known.set(key, simpler);
      shortcuts++;
      return simpler;
    }
    const row = rows.length;
    if (row >= nodeLimit) throw Error("limit " + nodeLimit);
    if (row >= radix) throw Error("row number exceeds the certificate format");
    rows.push({pivot, seen, chords, actions});
    known.set(key, row);
    for (let p = 0; p < permutations.length; p++) {
      insert(chords.map(e => renamed(e, p)).sort((a, b) => a - b), p * radix + row);
    }
    untrimmed += present.length;
    kept += chords.length;
    return row;
  }
  const root = visit();
  const used = new Set(), pending = [root];
  while (pending.length) {
    const i = pending.pop();
    if (used.has(i)) continue;
    used.add(i);
    for (const code of rows[i].actions) if (code > 0) pending.push((code - 1) % radix);
  }
  const orderRows = [...used].sort((a, b) => a - b);
  const rank = new Map(orderRows.map((old, i) => [old, i]));
  const reduced = orderRows.map(i => ({
    ...rows[i],
    actions: rows[i].actions.map(code => code > 0 ?
      Math.floor((code - 1) / radix) * radix + rank.get((code - 1) % radix) + 1 : code)
  }));
  return {order, marks, ring, permutations, rows: reduced, root: rank.get(root),
          search: {allocated_rows: rows.length, shortcuts, chords_before: untrimmed, chords_after: kept}};
}

function auditRangeRing(certificate) {
  const {order, marks, ring, rows, root, permutations} = certificate;
  const edge = (a, b) => Math.min(a, b) * order + Math.max(a, b);
  const base = new Set(ring.map(([a, b]) => edge(a, b)));
  const labels = [...marks, ...Array.from({length: order}, (_, i) => i).filter(i => !marks.includes(i))];
  if (root !== rows.length - 1 || rows[root].chords.length || base.size !== 16) {
    throw Error("the final row is not the unadorned sixteen-cycle");
  }
  for (let i = 0; i < 16; i++) {
    if (!base.has(edge(labels.indexOf(i), labels.indexOf((i + 1) % 16)))) {
      throw Error("the enumerated root does not preserve the two marked positions");
    }
  }
  if (!permutations.length || permutations[0].some((v, i) => v !== i)) {
    throw Error("missing identity embedding");
  }
  for (const p of permutations) {
    if (p.length !== order || marks.some((_,i) => p[i] !== i) || new Set(p).size !== order ||
        p.some(v => !Number.isInteger(v) || v < 0 || v >= order)) throw Error("invalid marked permutation");
    for (const [u, v] of ring) {
      if (!base.has(edge(p[u], p[v]))) throw Error("a permutation loses a ring edge");
    }
  }
  const counters = {order, marks, rows: rows.length, extensions: 0, cycles4: 0, cycles8: 0, previous: 0, copies: 0};
  for (let i = 0; i < rows.length; i++) {
    const row = rows[i], u = row.pivot;
    const seen = Array.from({length: order}, (_, j) => j).filter(j => row.seen & (1 << j));
    if (!Number.isInteger(u) || u < 0 || u >= order || seen.length >= (u < marks.length ? 2 : 3) ||
        row.actions.length !== order) throw Error("invalid pivot, exempt set, or action width");
    const present = new Set([...base, ...row.chords]);
    for (let v = 0; v < order; v++) {
      if (v === u || seen.includes(v)) continue;
      const code = row.actions[v], freshEdge = edge(u, v);
      const has = e => e === freshEdge || present.has(e);
      counters.extensions++;
      if (code > 0) {
        const index = (code - 1) % 1048576;
        const p = permutations[Math.floor((code - 1) / 1048576)];
        if (index >= i || !p || !rows[index].chords.every(e => has(edge(p[Math.floor(e / order)], p[e % order])))) {
          throw Error("a previous diagram does not embed after adjoining the branch edge");
        }
        if (code > 1048576) counters.copies++;
        else counters.previous++;
      } else if (code < 0) {
        const path = [];
        for (let word = BigInt(-code); word; word >>= 5n) path.unshift(Number(word & 31n) - 1);
        if (![4, 8].includes(path.length) || path[0] !== u || path.at(-1) !== v ||
            new Set(path).size !== path.length || path.some(j => j < 0 || j >= order)) {
          throw Error("invalid simple cycle");
        }
        for (let j = 0; j < path.length; j++) {
          if (!has(edge(path[j], path[(j + 1) % path.length]))) throw Error("missing cycle edge");
        }
        counters["cycles" + path.length]++;
      } else throw Error("a required branch has no certificate");
    }
  }
  return counters;
}


const [directory,selector] = process.argv.slice(2);
if(directory)mkdirSync(directory,{recursive:true});
for(const marks of [[],[16],[0]]){
  const tag = ["19",...marks].join("-");
  if(selector && selector!==tag)continue;
  const certificate=rangeRingRows(19,marks), report=auditRangeRing(certificate);
  const raw=JSON.stringify(certificate);
  report.certificate_sha256=createHash("sha256").update(raw).digest("hex");
  report.automorphisms=certificate.permutations.length;
  if(directory)writeFileSync(join(directory,tag+".json"),raw);
  console.log(JSON.stringify(report));
}
