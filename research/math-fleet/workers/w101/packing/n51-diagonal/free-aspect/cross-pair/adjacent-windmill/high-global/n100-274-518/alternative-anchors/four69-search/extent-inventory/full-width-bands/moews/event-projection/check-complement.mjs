import assert from "node:assert/strict";
import fs from "node:fs";
import {replayProjectionCertificate} from "./independent-projection.mjs";

function verifyBand(p) {
  const {width, height, labels, band} = p;
  if (width !== band.width || height + band.height !== 470) throw Error("Board mismatch");
  const field = new Uint8Array(width * band.height);
  const used = new Set();
  for (const [k, x, y, dx, dy] of band.tiles) {
    if (![k,x,y,dx,dy].every(Number.isSafeInteger) || k < 1 || x < 0 || y < 0 ||
        x + dx > width || y + dy > band.height || used.has(k) || labels.includes(k) ||
        Math.min(dx,dy) !== k || Math.max(dx,dy) !== k+1) throw Error("Invalid donor tile");
    used.add(k);
    for (let j = y; j < y + dy; j++) for (let i = x; i < x + dx; i++) {
      if (field[j * width + i]++) throw Error("Donor overlap");
    }
  }
  const mask = [...used].reduce((a,k) => a | (1n << BigInt(k-1)), 0n);
  if (used.size + labels.length !== 69 || !field.every(v => v === 1) ||
      mask.toString(16) !== band.mask || JSON.stringify(labels) !== JSON.stringify(band.complement))
    throw Error("Incomplete donor inventory");
  return {donorTiles: used.size, donorCells: field.length, residualTiles: labels.length};
}

function checkControls(replay) {
  const totals = {acceptedExclusions: 0, rejectedFalseExclusions: 0};
  function direct(width, height, labels) {
    const columns = Array(width).fill(0), used = new Set();
    function fill() {
      const x = columns.findIndex(v => v < height);
      if (x === -1) return used.size === labels.length;
      for (const k of labels) {
        if (used.has(k)) continue;
        for (const [dx, dy] of [[k,k+1],[k+1,k]]) {
          if (x+dx > width || columns.slice(x,x+dx).some(v => v+dy > height)) continue;
          used.add(k);
          for (let i=x; i<x+dx; i++) columns[i]+=dy;
          if (fill()) return true;
          for (let i=x; i<x+dx; i++) columns[i]-=dy;
          used.delete(k);
        }
      }
      return false;
    }
    return fill();
  }
  for (let mask=1; mask<32; mask++) {
    const labels=[1,2,3,4,5].filter(k => mask & (1<<(k-1)));
    if (labels.length>3) continue;
    const area=labels.reduce((s,k) => s+k*(k+1),0);
    for(let width=1; width<=area; width++) {
      if(area%width) continue;
      const height=area/width, real=direct(width,height,labels);
      let admits=false;
      try { replay({width,height,labels},[[]]); }
      catch (error) {
        if (error.message!=="A complete projection survives a claimed exclusion") throw error;
        admits=true;
      }
      if(real!==admits) throw Error("Small enumerators disagree");
      if(real) totals.rejectedFalseExclusions++;
      else totals.acceptedExclusions++;
    }
  }
  return totals;
}

const controls = checkControls(replayProjectionCertificate);
assert.deepEqual(controls, {acceptedExclusions:117, rejectedFalseExclusions:24});
const cases = fs.readdirSync(new URL(".", import.meta.url)).filter(name => /^owner\d+-\d+x\d+-[0-9a-f]+\.json$/.test(name));
assert.ok(cases.length > 0);
for (const name of cases) {
  const {input,certificate} = JSON.parse(fs.readFileSync(new URL(name, import.meta.url),"utf8"));
  assert.deepEqual(verifyBand(input), certificate.geometry);
  const result = replayProjectionCertificate(input,certificate.exceptions);
  assert.equal(result.ordinal,certificate.initialRoots);
  assert.deepEqual(result,certificate.independent);
  console.log(name, result.ordinal, result.rootReports.map(r => r.visits), result.residual.length);
}
console.log(controls);
