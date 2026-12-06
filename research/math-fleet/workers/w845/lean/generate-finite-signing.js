"use strict";

// node generate-finite-signing.js seed.json FiniteSigning131.lean FiniteSigning131Expected.lean OUTPUT
// The source template is the W845 finite-131 file at c1f8498f3f0b1977f0c6e9dbb4729fef0cc87420.
// The corresponding expected template has Git blob 75a52e09d12e4b672402c923d421d6a75133293d.
function generate(input, template, expectedTemplate) {
  const n = input.unshifted_through;
  const width = n + 1, shifted = n + 9;
  if (!Number.isSafeInteger(n) || n < 1 || input.official_shifted_through !== shifted
      || !Array.isArray(input.rows) || input.rows.length !== 9) throw Error("invalid header");
  const masks = input.rows.map((word, i) => {
    if (typeof word !== "string" || word.length !== Math.floor(n/(i+1)) || !/^[+-]*$/.test(word)) {
      throw Error("invalid sign row " + (i+1));
    }
    return Array.from(word).reduce((m, c, j) => c === "-" ? m | (1n << BigInt(j)) : m, 0n);
  });
  const unit = Array.from({length:width}, (_,i) => i === 0 ? 1n : 0n);
  const history = [unit];
  for (let k = 9; k >= 1; k--) {
    const previous = history[history.length-1];
    history.push(previous.map((_,degree) => {
      let sum = 0n;
      for (let j = 0; j*k <= degree; j++) {
        const negative = j > 0 && (masks[k-1] & (1n << BigInt(j-1))) !== 0n;
        sum += (negative ? -1n : 1n) * previous[degree-j*k];
      }
      return sum;
    }));
  }
  let forward = unit;
  for (let k = 1; k <= 9; k++) {
    const next = Array(width).fill(0n);
    const signs = "+" + input.rows[k-1];
    for (let j = 0; j < signs.length; j++) {
      for (let d = 0; d+j*k < width; d++) next[d+j*k] += (signs[j] === "+" ? 1n : -1n)*forward[d];
    }
    forward = next;
  }
  const counts = {"-1":0,"0":0,"1":0};
  forward.forEach((x,i) => {
    if (x !== history[9][i] || x < -1n || x > 1n) throw Error("coefficient failure at " + i);
    counts[String(x)]++;
  });
  for (const [num, name] of [["-1","minus"],["0","zero"],["1","plus"]]) {
    const given = input.counts?.[num] ?? input.counts?.[name];
    if (given !== undefined && given !== counts[num]) throw Error("sign-count mismatch");
  }
  const maskMark = "__W845_MASKS__", rowMark = "__W845_HISTORY__";
  let source = template
    .replace(/(  let masks : Array ℕ := )#\[[^\n]+\]/, "$1" + maskMark)
    .replace(/(  let history : Array \(Array ℤ\) := )#\[[\s\S]*?(?=\n  let row \(i : ℕ\))/, "$1" + rowMark);
  if (!source.includes(maskMark) || !source.includes(rowMark) || !source.includes("theorem finite_signing131")) {
    throw Error("unexpected source template");
  }
  function updateBounds(s) {
    return s.replace(/\b132\b/g,"__WIDTH__").replace(/\b140\b/g,"__SHIFT__")
      .replaceAll("__WIDTH__",String(width)).replaceAll("__SHIFT__",String(shifted));
  }
  source = updateBounds(source).replaceAll("through degree 131","through degree "+n)
    .replaceAll("unshifted_seed131","unshifted_seed"+n).replaceAll("finite_signing131","finite_signing"+n)
    .replace(maskMark, "#[" + masks.join(",") + "]")
    .replace(rowMark, "#[" + history.map(r => "#[" + r.join(", ") + "]").join(",\n    ") + "]");
  const expected = updateBounds(expectedTemplate);
  const recovered = source.match(/let history [^\n]*? := #\[([\s\S]*?)\]\n  let row/);
  const rows = recovered ? [...recovered[1].matchAll(/#\[([ ,\d-]+)\]/g)] : [];
  if (rows.length !== 10) throw Error("invalid serialized history");
  rows.forEach((match, i) => {
    const row = match[1].split(", ").map(BigInt);
    if (row.length !== width || !row.every((v, j) => v === history[i][j])) throw Error("history readback");
  });
  return {source,expected,counts,horizon:n,shifted,mask_decimals:masks.map(String)};
}

module.exports = {generate};
if (require.main === module) {
  const fs = require("node:fs"), path = require("node:path");
  const [seed,source,guard,directory] = process.argv.slice(2);
  if (!directory) throw Error("expected seed, finite-131 source, finite-131 guard, and output directory");
  const result = generate(JSON.parse(fs.readFileSync(seed,"utf8")),fs.readFileSync(source,"utf8"),fs.readFileSync(guard,"utf8"));
  fs.mkdirSync(directory,{recursive:true});
  fs.writeFileSync(path.join(directory,"FiniteSigning"+result.horizon+".lean"),result.source);
  fs.writeFileSync(path.join(directory,"FiniteSigning"+result.horizon+"Expected.lean"),result.expected);
  process.stdout.write(JSON.stringify({horizon:result.horizon,shifted:result.shifted,counts:result.counts})+"\n");
}
