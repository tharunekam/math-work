import {
  readFileSync,
  writeFileSync
} from 'node:fs';
import {
  createHash
} from 'node:crypto';
import verifier from '../../zero/direct/verify_847.cjs';
import {
  readCertificates,
  recoverPrices
} from '../replay_branch61.mjs';

// Split the original W114 prime-61 packet proof at genuine subtree roots. Terminal
// and cut states consume no bits. Preserve the little-endian variable-width cursor
// and the exact successor order of the original mathematical certificate.
const splitPackets = (source, readCertificates, arithmetic, limit) => {
  const {
    groups,
    cutoffs
  } = readCertificates(source), checker = arithmetic(source), certificates = [], keys = new Map(), profiles = [];
  const stateKey = s => [s[0], s[1], s[2], ...s[3]].join("/");
  for (const group of groups) {
    let cursor = group.cursor;
    const counts = {
      id: group.id,
      nodes: 0,
      priced: 0,
      links: 0,
      max_degree: 0
    };

    function decode(s) {
      const key = stateKey(s);
      if (group.cuts.has(key)) {
        const ref = keys.get(key);
        if (!ref) throw Error("unknown prior cut " + key);
        counts.links++;
        return {
          ref,
          tail: 0,
          nodes: 0,
          children: []
        };
      }
      counts.nodes++;
      const [l, b, D, xs] = s, terminal = 6n * xs.reduce((v, x) => v * x, 1n) <= D;
      let width = 0,
        token = 0n,
        children = [];
      if (!terminal) {
        const head = cursor % 2048n,
          code = Number(head % 256n);
        width = (head / 256n) % 4n === 3n ? 17 : 11;
        token = cursor % (1n << BigInt(width));
        cursor >>= BigInt(width);
        let z = code === 0 ? b + 1n : cutoffs[code - 1];
        children = checker.successor(b, D, xs, z).map(c => decode([l - 1, ...c]));
        counts.priced++;
        counts.max_degree = Math.max(counts.max_degree, children.length);
      }
      return {
        s,
        width,
        token,
        children,
        nodes: 1 + children.reduce((n, x) => n + x.nodes, 0)
      };
    }
    const root = decode(group.start);
    if (cursor !== 0n) throw Error("historical cursor " + group.id);
    const makeCut = node => {
      if (node.ref) return node.ref;
      let bits = 0n,
        stream = 0n;
      const cuts = [];
      let visited = 0;

      function flatten(n) {
        if (n.ref) {
          if (!cuts.includes(n.ref)) cuts.push(n.ref);
          return
        }
        visited++;
        stream |= n.token << bits;
        bits += BigInt(n.width);
        n.children.forEach(flatten);
      }
      flatten(node);
      const ref = "cut" + certificates.length;
      certificates.push({
        ref,
        s: node.s,
        stream,
        cuts,
        visited
      });
      return ref;
    };

    function partition(n) {
      if (n.ref) return n;
      n.children = n.children.map(partition);

      function measure() {
        return 1 + n.children.reduce((z, c) => z + (c.ref ? 0 : c.nodes), 0);
      }
      n.nodes = measure();
      while (n.nodes > limit) {
        let best = null;
        for (let c of n.children)
          if (!c.ref && (!best || c.nodes > best.nodes)) best = c;
        const idx = n.children.indexOf(best);
        n.children[idx] = {
          ref: makeCut(best),
          nodes: 0
        };
        n.nodes = measure();
      }
      return n;
    }
    keys.set(stateKey(group.start), makeCut(partition(root)));
    profiles.push(counts);
  }
  return {
    certificates,
    profiles,
    roots: groups.map(g => keys.get(stateKey(g.start)))
  };
};
// The compact parser reconstructs only numeric states. Every charge and edge is
// independently recomputed by the original checker before its proof can be used.
const renderPackets = (src, result) => {
  const {
    certificates,
    roots
  } = result;
  const freq = new Map();
  for (const c of certificates) {
    for (const x of c.s[3]) freq.set(String(x), (freq.get(String(x)) ?? 0) + 1);
  }
  const dict = [...freq.keys()].sort((a, b) => freq.get(b) - freq.get(a) || Number(BigInt(a) - BigInt(b)));
  const width = Math.ceil(Math.log2(dict.length + 1));
  const base = 1n << BigInt(width);
  const indexed = new Map(dict.map((x, i) => [x, i + 1]));
  const out = ["/- Each proof reuses the original W114 field order, prices, and successors. -/",
    `private def factors : Array ℕ := #[${dict.join(",")}]`, "",
    "private def unpackFactors : ℕ → ℕ → List ℕ",
    "  | 0, _ => []",
    "  | fuel+1, code =>",
    "    if code = 0 then [] else",
    `      (factors[code % ${base} - 1]?).getD 0 :: unpackFactors fuel (code / ${base})`, "",
    "private def unpackState (code : ℕ) : State :=",
    `  let xs := unpackFactors ${Math.max(...certificates.map(c=>c.s[3].length))} (code / 16384)`,
    "  (code % 64, xs.foldl max 0, 2 ^ (code / 64 % 256), xs)", "",
    "private def packetCut (s : State) (cursor : ℕ) (cuts : List Accepted)",
    "    (ok : (checkPolicy (cuts.map Accepted.state) rowPolicy s.1 s.2.1 s.2.2.1 s.2.2.2 0 cursor).1 = true := by",
    "      set_option maxRecDepth 32768 in",
    "        set_option maxHeartbeats 10000000 in decide +kernel) : Accepted :=",
    "  ⟨s, verifyPolicyChunk s cuts rowPolicy 0 cursor ok⟩", ""
  ];
  const keep = roots.slice(13);
  const names = new Map(certificates.map((c, i) => [c.ref, "cut" + i]));
  const ro = (v) => v === '0' ? "0" : "0x" + BigInt(v).toString(16);
  for (const c of certificates) {
    const [lvl, b, D, xs] = c.s;
    if (xs.map(BigInt).reduce((a, b) => a > b ? a : b, 0n) !== BigInt(b)) throw Error("maximum state");
    let exponent = BigInt(D).toString(2).length - 1;
    if (2n ** BigInt(exponent) !== BigInt(D) || exponent >= 256) throw Error("power-of-two state");
    const xc = xs.map(x => indexed.get(String(x)));
    let code = 0n;
    for (let i = xc.length - 1; i >= 0; i--) code = code * base + BigInt(xc[i]);
    code = BigInt(lvl) + 64n * (BigInt(exponent) + 256n * code);
    const state = keep.includes(c.ref) ? `(${lvl},${b},${D},[${xs.join(",")}])` :
      `(unpackState 0x${code.toString(16)})`;
    out.push(
      `private def ${names.get(c.ref)} := packetCut ${state} ${ro(c.stream)} [${c.cuts.map(x=>names.get(x)).join(",")}]`
      );
  }
  const begin = src.indexOf("private def s0 : State :=", src.indexOf(
    "namespace MathFleet.W114.ZeroThree.Branch61Compact"));
  const end = src.indexOf("theorem closed_44_71_0", begin);
  if (begin < 0 || end < 0) throw Error("unexpected");
  let tail = src.slice(end);
  for (let j = 13; j < 17; j++) tail = tail.replace(":= v" + j + "\n", ":= " + names.get(roots[j]) + ".proof\n");
  return src.slice(0, begin) + out.join("\n") + "\n\n" + tail;
};
// Each single-use cut can be nested. Keep declarations at bounded expression depth.
const groupDeclarations = (s, cc, stride) => {
  const begin = s.indexOf("private def cut0 := packetCut (unpackState"),
    end = s.indexOf("theorem closed_44_71_0", begin),
    section = s.slice(begin, end),
    rest = s.slice(end);
  const defns = new Map(),
    uses = new Map();
  for (const m of section.matchAll(/^private def (cut\d+) := (.+)$/gm)) {
    let expr = m[2].replace(/packetCut \(unpackState (0x[0-9a-f]+)\)/, "packedCut $1");
    defns.set(m[1], expr);
    for (const v of expr.matchAll(/\bcut\d+\b/g)) uses.set(v[0], (uses.get(v[0]) ?? 0) + 1);
  }
  const depth = new Map(),
    kept = new Set(cc.roots.slice(13));
  for (const [name, expr] of defns) {
    let d = 1;
    for (const m of expr.matchAll(/\bcut\d+\b/g)) d = Math.max(d, 1 + (depth.get(m[0]) ?? 0));
    if (d >= stride || uses.get(name) !== 1) {
      kept.add(name);
      d = 0;
    }
    depth.set(name, d);
  }
  const render = name => defns.get(name).replace(/\bcut\d+\b/g, m => kept.has(m) ? m : render(m));
  const lines = ["private abbrev packedCut (code : ℕ) := packetCut (unpackState code)", ""];
  for (const k of defns.keys())
    if (kept.has(k)) {
      let exp = render(k);
      if (exp.length < 105) lines.push(`private def ${k} := ${exp}`);
      else {
        lines.push("private def " + k + " :=");
        for (;;) {
          let split = exp.indexOf(",", 94);
          if (split < 0 || exp.length < 110) {
            lines.push("  " + exp);
            break;
          }
          lines.push("  " + exp.slice(0, split + 1));
          exp = exp.slice(split + 1);
        }
      }
    }
  return s.slice(0, begin) + lines.join("\n") + "\n\n" + rest;
};
// Re-read each new packet in isolation and compare its own exact end cursor, price
// inequalities, and consumed cut roots, independently of the source renderer.
const auditPackets = (source, cc, arithmetic, recoverPrices) => {
  const checker = arithmetic(source),
    table = source.match(/private def cutoffs[^\n]+#\[([^\n]*?)\]/)[1].split(",").map(BigInt);
  const magnitudes = source.match(/private def explicitPrices[^\n]+#(\[\[[^\n]*\]\])/)[1];
  const explicit = [...magnitudes.matchAll(/\[([0-9,]+)\]/g)].map(m => m[1].split(",").map(BigInt));
  const visited = new Map();
  let total = 0,
    priced = 0,
    terminal = 0,
    edges = 0,
    linked = 0,
    worstSize = 0;
  const max = (a, b) => a > b ? a : b,
    ceil = (a, b) => (a + b - 1n) / b;
  const key = (l, b, D, xs) => [l, b, D, ...xs].join("/");
  for (const c of cc.certificates) {
    const boundary = new Set(c.cuts.map(ref => {
      if (!visited.has(ref)) throw Error("forward cut " + ref);
      return visited.get(ref);
    }));
    let cursor = BigInt(c.stream),
      size = 0;
    const used = new Set();

    function replay(l, b, D, xs) {
      const state = key(l, b, D, xs);
      if (boundary.has(state)) {
        used.add(state);
        linked++;
        return
      }
      total++;
      size++;
      if (l < 1) throw Error("reached level zero");
      const ratio = 6n * xs.reduce((p, x) => p * x, 1n);
      if (ratio <= D) {
        terminal++;
        return
      }
      const head = cursor % 2048n,
        code = Number(head % 256n),
        mode = Number(head / 256n % 4n);
      cursor /= 2048n;
      const cutoff = code === 0 ? b + 1n : table[code - 1],
        gap = ratio - D;
      const H = max(1024n, max(4n * (b + 1n), ceil(128n * BigInt(xs.length + 1) * ratio, gap))) * (head < 1024n ? 1n :
        16n);
      const M = 1n << BigInt(23 + ceil(ratio, gap).toString(2).length);
      const prices = mode === 3 ? explicit[Number(cursor % 64n)] : recoverPrices(xs, cutoff, H, M, mode, checker
      .comp);
      if (mode === 3) cursor /= 64n;
      let error = checker.price(b, D, xs, cutoff, H, M, prices);
      if (error) throw Error(c.ref + " " + state + " " + error);
      priced++;
      const children = checker.successor(b, D, xs, cutoff);
      edges += children.length;
      for (const child of children) replay(l - 1, ...child);
    }
    const s = c.s;
    const state = [s[0], BigInt(s[1]), BigInt(s[2]), s[3].map(BigInt)];
    replay(...state);
    if (cursor !== 0n || size !== c.visited || boundary.size !== used.size) throw Error("cursor or cut mismatch " + c
      .ref);
    visited.set(c.ref, key(...state));
    worstSize = Math.max(worstSize, size);
  }
  return {
    groups: cc.certificates.length,
    total,
    priced,
    terminal,
    edges,
    cut_references: linked,
    max_states: worstSize,
    arithmetic: checker.metrics
  };
};

if (process.argv.length !== 5) throw Error('usage: node split-prime61.mjs ORIGINAL.lean RESULT.lean RECEIPT.json');
const [input, target, report] = process.argv.slice(2);
const original = readFileSync(input, 'utf8');
const sha256 = text => createHash('sha256').update(text).digest('hex');
if (sha256(original) !== 'efdba341393fcf89c3316f2f89bf80a1754363bf7095e4552da54d69edb5935e') throw Error(
  'unexpected original complete proof');
const result = splitPackets(original, readCertificates, verifier.arithmetic, 24);
const serial = JSON.parse(JSON.stringify(result, (_, value) => typeof value === 'bigint' ? value.toString() : value));
const partitioned = groupDeclarations(renderPackets(original, serial), serial, 4);
const occurrences = partitioned.split('0<m').length - 1;
if (occurrences !== 1) throw Error('unexpected positive scalar-check syntax');
const source = partitioned.replace('0<m', '0 < m');
const replay = auditPackets(original, serial, verifier.arithmetic, recoverPrices);
if (replay.groups !== 171 || replay.total !== 3063 || replay.edges !== 3059 || replay.max_states !== 24) throw Error(
  'incomplete certificate graph');
if (sha256(source) !== 'b5c74bfa121e7fc14c3277035c91a438cf54f4ca7317e90deff83124627a5ae8' || Buffer.byteLength(
  source) !== 523819) throw Error('reconstructed proof bytes differ');
writeFileSync(target, source);
writeFileSync(report, JSON.stringify({
  sha256: sha256(source),
  original_groups: result.profiles,
  replay
}, null, 2) + '\n');
