import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

export function decodeRows(target, packed) {
  assert.equal(packed.length % 6, 0);
  const rows = [];
  for (let start = 0; start < packed.length; start += 6) {
    let value = 0;
    for (let i = 5; i >= 0; i--) {
      const digit = alphabet.indexOf(packed[start + i]);
      assert.ok(digit >= 0);
      value = 64 * value + digit;
    }
    const code = value % 32768;
    value = Math.floor(value / 32768);
    const d = value % 8;
    value = Math.floor(value / 8);
    const b = value % 512;
    const a = Math.floor(value / 512);
    const counts = [
      a * (a - 1) / 2, a, b * (b - 1) / 2, b, d * (d - 1) / 2, d,
      a * b, a * d, b * d,
    ];
    let c = 1;
    for (const [i, count] of counts.entries()) {
      const mode = Math.floor(code / 3 ** i) % 3;
      if (mode === 1 && count > 0) c++;
      if (mode === 2) c += count;
    }
    rows.push([target, c, a, b, d, code]);
  }
  return rows;
}

function digest(rows) {
  return createHash("sha256").update(JSON.stringify(rows)).digest("hex");
}

export function verifyPacked(table, original, literal = true, progress = () => {}) {
  const result = original.result;
  const all = [];
  let finiteEdges = 0;
  let prefixPalettes = 0;
  for (const target of result.finite) {
    const rows = decodeRows(target.target, table.packed[target.target]);
    assert.equal(rows.length, target.graphs);
    assert.equal(digest(rows), target.rowsSha256);
    let edges = 0;
    let palettes = 0;
    if (literal) {
      for (const [m, c, a, b, d, code] of rows) {
        const checked = verifyGraph([m], c, a, b, d, code);
        edges += checked.edges;
        palettes += checked.patterns;
      }
      assert.equal(edges, target.edges);
      assert.equal(palettes, target.palettes);
    }
    all.push(...rows);
    finiteEdges += edges;
    prefixPalettes += palettes;
    progress({target: target.target, rows: rows.length, edges, palettes});
  }
  assert.equal(digest(all), result.rowsSha256);
  return {rows: all.length, rowsSha256: digest(all), literal, finiteEdges, prefixPalettes};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const input = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
  const result = verifyPacked(
    input("./matching34-packed-rows.json"),
    input("./matching34-report.json"),
    !process.argv.includes("--digests-only"),
    progress => console.error(JSON.stringify(progress)),
  );
  console.log(JSON.stringify(result, null, 2));
}
