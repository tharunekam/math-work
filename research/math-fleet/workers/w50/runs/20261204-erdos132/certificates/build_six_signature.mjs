/** Finite four-colour six-site restriction sweep for the 111 K roots.
 * Usage: node build_six_signature.mjs models.tsv output.json
 * Inputs: alonamit1729/planar-distance-sets, revision 2291ca086a40cbe91af37edcaaa608d5d0b4cab1.
 * The independently calculated masks and witness words are checked inputs to Lean.
 */
import fs from 'node:fs';
import crypto from 'node:crypto';

function buildSignatureCertificate(nodes) {
  const modulus = 1000003;
  function subsets(n, k) {
    const result = [];
    function visit(first, prefix) {
      if (prefix.length === k) {
        result.push(prefix.slice());
        return;
      }
      for (let i = first; i < n; ++i) {
        prefix.push(i);
        visit(i + 1, prefix);
        prefix.pop();
      }
    }
    visit(0, []);
    return result;
  }
  function permutations(n) {
    const result = [];
    function visit(prefix, seen) {
      if (prefix.length === n) {
        result.push(prefix.slice());
        return;
      }
      for (let i = 0; i < n; ++i) {
        if ((seen >> i) & 1) continue;
        prefix.push(i);
        visit(prefix, seen | (1 << i));
        prefix.pop();
      }
    }
    visit([], 0);
    return result;
  }
  function matrix(model) {
    const edges = subsets(model.n, 2);
    const rows = Array.from({length: model.n}, () => new Uint8Array(model.n));
    for (let p = 0; p < edges.length; ++p) {
      const [i, j] = edges[p];
      rows[i][j] = rows[j][i] = Number(model.code[p]);
    }
    return rows;
  }
  const sixEdges = subsets(6, 2);
  function signature(colours) {
    const degrees = Array.from({length: 6}, () => [0, 0, 0, 0]);
    for (let k = 0; k < 15; ++k) {
      const [u, v] = sixEdges[k];
      ++degrees[u][colours[k]];
      ++degrees[v][colours[k]];
    }
    const weights = [0, 0, 0, 0];
    for (let c = 0; c < 4; ++c) {
      for (let u = 0; u < 6; ++u) weights[c] += 7 ** degrees[u][c];
      for (let k = 0; k < 15; ++k) {
        if (colours[k] !== c) continue;
        const [u, v] = sixEdges[k];
        weights[c] += 31 * ((1 + degrees[u][c]) * (1 + degrees[v][c])) ** 2;
      }
      weights[c] %= modulus;
    }
    const h = degrees.map(row => {
      const x = row.reduce((z, d, c) => z + d * weights[c], 0) % modulus + 11;
      return (((x * x) % modulus) * x) % modulus;
    });
    let value = h.reduce((z, x) => z + x, 0);
    for (let k = 0; k < 15; ++k) {
      const [u, v] = sixEdges[k];
      value = (value + 2 * ((h[u] * h[v]) % modulus) * (1 + 2 * weights[colours[k]])) % modulus;
    }
    return value;
  }
  function normalize(colours) {
    const palette = [-1, -1, -1, -1];
    let length = 0, key = '';
    for (const c of colours) {
      if (palette[c] < 0) palette[c] = length++;
      key += palette[c];
    }
    return {key, palette};
  }
  function modelRemaps(parents, children, n) {
    const parentNames = new Map(), outcomes = new Map();
    for (const p of parents) {
      const normalized = normalize([...p.code].map(Number));
      if (parentNames.has(normalized.key)) throw Error('ambiguous parent code');
      parentNames.set(normalized.key, {id: p.id, palette: normalized.palette});
      outcomes.set(p.id, new Map());
    }
    const orders = permutations(n), edges = subsets(n, 2);
    for (const child of children) {
      const graph = matrix(child);
      for (let newSite = 0; newSite <= n; ++newSite) {
        const old = Array.from({length:n+1}, (_, i) => i).filter(i => i !== newSite);
        for (const order of orders) {
          const sites = order.map(i => old[i]);
          const image = normalize(edges.map(([i, j]) => graph[sites[i]][sites[j]]));
          const parent = parentNames.get(image.key);
          if (!parent) continue;
          const palette = image.palette.map(v => v < 0 ? -1 : parent.palette.indexOf(v));
          const seen = new Set(palette.filter(c => c >= 0));
          function completePalette(i) {
            if (i < 4) {
              if (palette[i] >= 0) return completePalette(i + 1);
              for (let c = 0; c < 4; ++c) {
                if (seen.has(c)) continue;
                palette[i] = c;
                seen.add(c);
                completePalette(i + 1);
                seen.delete(c);
                palette[i] = -1;
              }
              return;
            }
            let y = 0;
            for (let j = 0; j < n; ++j) y += palette[graph[sites[j]][newSite]] * 4**j;
            const found = outcomes.get(parent.id), prior = found.get(y);
            if (prior && prior.target !== child.id) throw Error('ambiguous child representative');
            if (prior) return;
            const order = [...sites, newSite];
            let word = BigInt(child.id);
            for (let v = 0; v <= n; ++v) word |= BigInt(order.indexOf(v)) << BigInt(16 + 4*v);
            for (let c = 0; c < 4; ++c) word |= BigInt(palette[c]) << BigInt(52 + 2*c);
            found.set(y, {target: child.id, word: word.toString()});
          }
          completePalette(0);
        }
      }
    }
    return outcomes;
  }
  const allowed = new Set(nodes.filter(n => n.n === 6 && n.kind === 'K')
    .map(p => signature([...p.code].map(Number))));
  const tables = new Map(), records = [], summary = [];
  const fiveEdges = subsets(5, 2);
  function table(base) {
    if (tables.has(base)) return tables.get(base);
    const raw = [...base].map(Number);
    const mask = new Uint8Array(1024);
    for (let y = 0; y < 1024; ++y) {
      const edges = [];
      let j = 0;
      for (let i = 0; i < 5; ++i) {
        for (let k = i + 1; k < 5; ++k) edges.push(raw[j++]);
        edges.push((y >> (2*i)) & 3);
      }
      mask[y] = Number(allowed.has(signature(edges)));
    }
    tables.set(base, mask);
    return mask;
  }
  for (let n = 6; n <= 8; ++n) {
    const roots = nodes.filter(x => x.n === n && x.kind === 'K');
    const children = nodes.filter(x => x.n === n+1);
    const expected = modelRemaps(roots, children, n);
    const scopes = subsets(n, 5);
    const width = 4**n;
    const projection = scopes.map(scope => {
      const array = new Uint16Array(width);
      for (let y = 0; y < width; ++y) {
        for (let i = 0; i < 5; ++i) array[y] |= ((y >> (2*scope[i])) & 3) << (2*i);
      }
      return array;
    });
    let kept = 0, used = 0;
    for (const root of roots) {
      const graph = matrix(root);
      const tests = scopes.map((sites, k) => {
        const base = fiveEdges.map(([a,b]) => graph[sites[a]][sites[b]]).join('');
        return {sites, base, table: table(base), projection: projection[k]};
      });
      let remaining = Array.from({length: width}, (_,i) => i);
      const candidates = tests.slice(), picked = [];
      while (candidates.length) {
        let score = remaining.length, best = -1;
        for (let k = 0; k < candidates.length; ++k) {
          const t = candidates[k];
          let count = 0;
          for (const y of remaining) count += t.table[t.projection[y]];
          if (count < score) { score = count; best = k; }
        }
        if (best < 0) break;
        const [t] = candidates.splice(best, 1);
        remaining = remaining.filter(y => t.table[t.projection[y]]);
        picked.push({sites:t.sites, base:t.base, remaining:remaining.length});
      }
      const actual = expected.get(root.id);
      if (remaining.length !== actual.size || remaining.some(y => !actual.has(y))) {
        throw Error('false or missing finite extension at root '+root.id);
      }
      const outcomes = remaining.map(y => ({profile:y, ...actual.get(y)}));
      records.push({root:root.id, sites:n, tests:picked, outcomes});
      kept += outcomes.length;
      used += picked.length;
    }
    summary.push({sites:n+1, parents:roots.length, profiles:roots.length*width,
      positives:kept, chosen_tests:used, choices_before_reduction:roots.length*scopes.length});
  }
  const used = new Set(records.flatMap(r => r.tests.map(t => t.base)));
  const filters = {};
  for (const base of [...used].sort()) {
    let bits = 0n;
    table(base).forEach((v, i) => { if (v) bits |= 1n << BigInt(i); });
    filters[base] = bits.toString(16);
  }
  return {modulus, allowed_signatures:[...allowed].sort((a,b)=>a-b), summary, filters, records};
}

const [input, output] = process.argv.slice(2);
if (!input || !output) throw Error('expected models.tsv and output JSON');
const bytes = fs.readFileSync(input);
if (crypto.createHash('sha256').update(bytes).digest('hex') !== '896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e') throw Error('unexpected catalogue digest');
const nodes = bytes.toString().trim().split(/\r?\n/).map(line => {
  const [id, kind, n, code] = line.trim().split(/\s+/);
  return {id: Number(id), kind, n: Number(n), code};
});
const packet = buildSignatureCertificate(nodes.filter(m => m.id >= 5359));
fs.writeFileSync(output, JSON.stringify(packet) + '\n');
console.log(JSON.stringify(packet.summary));
