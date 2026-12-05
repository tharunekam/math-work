import {readFile} from "node:fs/promises";
import {allLifts} from "./signed_squared_square_lifts.mjs";

const order = Number(process.argv[2]);
const cap = Number(process.argv[3] ?? 126);
if (!Number.isInteger(order) || order < 25 || !Number.isInteger(cap) || cap < 1) {
  throw Error("Usage: node high_order_square_lifts.mjs ORDER [LABEL_CAP] [LOCAL_TABLECODE_FILE]");
}

const url = "https://squaring.net/sq/ss/spss/o" + order + "/spsso" + order + ".txt";
const source = process.argv[4] ? await readFile(process.argv[4], "utf8") : await (async () => {
  const reply = await fetch(url);
  if (!reply.ok) throw Error("Bouwkamp tablecode download failed: " + reply.status);
  return reply.text();
})();
const seen = new Set();
for (const [line, entry] of source.split(/\r?\n/).entries()) {
  if (!entry.trim()) continue;
  const sizes = entry.split("*")[0].trim().split(/\s+/).map(Number);
  const [degree, width, height] = sizes.splice(0, 3);
  if (degree !== order || width !== height || sizes.length !== order ||
      new Set(sizes).size !== order || sizes.some(k => !Number.isSafeInteger(k) || k < 1)) {
    throw Error("Invalid perfect-square tablecode at line " + line);
  }
  const skyline = Array(width).fill(0);
  const squares = sizes.map(size => {
    const bottom = Math.min(...skyline);
    const left = skyline.indexOf(bottom);
    if (left + size > width || bottom + size > height ||
        !skyline.slice(left, left + size).every(y => y === bottom)) {
      throw Error("Source square fails the skyline check at line " + line);
    }
    skyline.fill(bottom + size, left, left + size);
    return [size, left, bottom, size, size];
  });
  if (!skyline.every(y => y === height)) throw Error("Incomplete source square at " + line);
  const result = allLifts(width, squares, cap);
  if (result.status !== "rigid modulo scale") {
    console.error(JSON.stringify({line, sourceSide: width, status: result.status}));
    continue;
  }
  for (const [mask, [side, placed, certificate]] of result.out) {
    if (seen.has(mask)) continue;
    seen.add(mask);
    // The two sign masks and integral scale reconstruct this concrete witness.
    console.log(JSON.stringify([mask, side, line, ...certificate, placed]));
  }
}
