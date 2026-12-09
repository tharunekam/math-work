'use strict';

// Independent positive-RUP replay of the hash-pinned catalog fixture.
// Usage: node replay.js c3333-catalog-review.tar.gz catalog-proof.cnf catalog-proof.lrat
// Supply the named archive and its two original extracted members.
// Probe fields: dense index, original ID, hint count, derived hint count, max dense premise.

function replayRows(cnfText, lratText) {
  const lines = cnfText.trimEnd().split('\n');
  const header = lines.shift();
  const rows = lines.map(s => s.trim().split(/\s+/).map(Number));
  const ids = new Map(), live = new Set();
  let maxLength = 0;
  rows.forEach((r, i) => {
    if (r.pop() !== 0 || r.some(x => !x || Math.abs(x) > 2308)) throw Error('bad clause');
    ids.set(i + 1, i);
    live.add(i + 1);
    maxLength = Math.max(maxLength, r.length);
  });
  let last = 56519, hints = 0, maximum = 0, indices = [];
  const probes = [];
  for (const s of lratText.trimEnd().split('\n')) {
    if (!s || s[0] === 'c') continue;
    let w = s.split(/\s+/);
    if (w[1] === 'd') {
      if (w.pop() !== '0') throw Error('separator');
      for (let k = 2; k < w.length; k++) if (!live.delete(+w[k])) throw Error('nonlive deletion');
      continue;
    }
    w = w.map(Number);
    const n = w.shift();
    if (n <= last || w.pop() !== 0) throw Error('ids');
    last = n;
    const sep = w.indexOf(0), c = w.slice(0, sep), h = w.slice(sep + 1);
    if (c.some(x => !x || Math.abs(x) > 2308)) throw Error('lit');
    const denied = new Set(c), dense = rows.length;
    let proved = false;
    for (let i = 0; i < h.length; i++) {
      if (!live.has(h[i])) throw Error('missing premise');
      const j = ids.get(h[i]);
      if (j >= dense) throw Error('forward');
      const open = rows[j].filter(l => !denied.has(l));
      if (!open.length) {
        if (i !== h.length - 1) throw Error('tail');
        proved = true;
        break;
      }
      if (open.length !== 1) throw Error('non-unit');
      denied.add(-open[0]);
    }
    if (!proved) throw Error('no proof');
    if (h.length > maximum) { maximum = h.length; indices = [dense]; }
    else if (h.length === maximum) indices.push(dense);
    hints += h.length;
    maxLength = Math.max(maxLength, c.length);
    if (dense < 56527 || dense === 73114) {
      probes.push([dense, n, h.length, h.filter(i => ids.get(i) >= 56519).length,
        Math.max(...h.map(i => ids.get(i)))]);
    }
    ids.set(n, dense);
    live.add(n);
    rows.push(c);
  }
  return {header, additions: rows.length - 56519, hints, last_original: last,
    last_dense: rows.length - 1, final_clause: rows.at(-1), max_row_length: maxLength,
    max_hints: maximum, indices, probes};
}

if (typeof module !== 'undefined' && require.main === module) {
  const fs = require('node:fs');
  const crypto = require('node:crypto');
  const inputs = process.argv.slice(2).map(p => fs.readFileSync(p));
  if (inputs.length !== 3) throw Error('expected archive, CNF, and LRAT');
  const dig = inputs.map(b => crypto.createHash('sha256').update(b).digest('hex'));
  const expected = ["aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612","7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839","cf02ae24978ef32d7808d20ee6757ee9ac489f734fa608b233b90973a06a2cce"];
  if (dig.some((d, i) => d !== expected[i])) throw Error('input hash mismatch');
  const result = replayRows(inputs[1].toString('ascii'), inputs[2].toString('ascii'));
  console.log(JSON.stringify({dig, ...result}, null, 2));
}
