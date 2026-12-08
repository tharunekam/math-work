import {affineDirectionMasks,certifyDirections} from "./twenty-one-digit-eleven-lifts.mjs";
import {twoFullLines,gridRotations} from "./translated-pentagons.mjs";

const size = Number(process.argv[2] || "19");
if (!Number.isInteger(size) || size < 19 || size > 23) throw Error("choose 19 through 23 distinct digits");
const allDigits = Array.from({length:25}, (_,i) => i);
const add = (a,b) => (a%5+b%5)%5 + 5*((Math.floor(a/5)+Math.floor(b/5))%5);

function rank101(rows,n) {
  const pivots = new Array(n);
  let rank = 0;
  for (const row of rows) for (let i = 0; i < n; i++) {
    const value = row[i];
    if (!value) continue;
    if (pivots[i]) {
      for (let j = i; j < n; j++) row[j] = (row[j]+10201-value*pivots[i][j])%101;
    } else {
      let inverse = 1;
      while (value*inverse%101 !== 1) inverse++;
      for (let j = i; j < n; j++) row[j] = row[j]*inverse%101;
      pivots[i] = row;
      rank++;
      break;
    }
  }
  return rank;
}

function partialGrid(support, directions) {
  const good = new Set(directions);
  const positions = new Map([...support].map((v,i) => [v,i]));
  for (const e of directions) for (const f of directions) {
    if (!good.has(add(e,e)) || !good.has(add(f,f)) ||
      ((e%5)*Math.floor(f/5)-(f%5)*Math.floor(e/5))%5 === 0) continue;
    const grid = Array.from({length:5}, () => new Array(5));
    grid[0][0] = 0;
    for (let i = 1; i < 5; i++) grid[i][0] = add(grid[i-1][0],e);
    for (let i = 0; i < 5; i++) for (let j = 1; j < 5; j++) grid[i][j] = add(grid[i][j-1],f);
    const rows = [];
    let allPairs = true;
    for (let i = 0; i < 5; i++) for (let j = 0; j < i; j++) {
      if (!grid[i].some((v,h) => support.has(v) && support.has(grid[j][h])) ||
          !grid.some(row => support.has(row[i]) && support.has(row[j]))) allPairs = false;
      for (let a = 0; a < 5; a++) for (let b = 0; b < a; b++) {
        const corners = [grid[i][a],grid[j][b],grid[i][b],grid[j][a]];
        if (corners.some(v => !support.has(v))) continue;
        const row = new Uint8Array(size);
        corners.forEach((v,k) => row[positions.get(v)] = k < 2 ? 1 : 100);
        rows.push(row);
      }
    }
    if (!allPairs || rank101(rows,size) < size-9) continue;
    let allRotations = true;
    for (let k = 1; k < 5 && allRotations; k++) {
      let three = false;
      for (let a = 1; a < 5 && !three; a++) for (let b = 1; b < 5 && !three; b++) {
        const phases = new Set();
        for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) {
          if (support.has(grid[i][j]) && support.has(grid[(i+a)%5][(j+b)%5]))
            phases.add((5+k*j-i)%5);
        }
        three = phases.size >= 3;
      }
      allRotations = three;
    }
    if (allRotations) return true;
  }
  return false;
}

const {slopes,masks} = affineDirectionMasks([0,3,3,3,3]);
const receipt = {size,slopes:slopes.length,masks:masks.length,complements:0,
  increment:0,twoFullLines:0,fullPentagonGrid:0,transversePartialGrid:0,remaining:0};
for (const {D} of masks) {
  const first = certifyDirections(size,D);
  receipt.complements += first.count;
  receipt.increment += first.covered;
  for (const holes of first.left || []) {
    const support = new Set(allDigits.filter(i => !holes.includes(i)));
    if (twoFullLines(support,D)) receipt.twoFullLines++;
    else if (gridRotations(support,D)) receipt.fullPentagonGrid++;
    else if (partialGrid(support,D)) receipt.transversePartialGrid++;
    else receipt.remaining++;
  }
}
console.log(JSON.stringify(receipt,null,2));
if (receipt.remaining || receipt.increment + receipt.twoFullLines +
    receipt.fullPentagonGrid + receipt.transversePartialGrid !== receipt.complements)
  process.exitCode = 1;
