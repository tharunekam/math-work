import {readFileSync} from "node:fs";

function dilatePairs(base, q) {
  if (!Number.isSafeInteger(q) || q < 1) throw Error("Expected a positive integer scale");
  const byLabel = new Map(base.placements.map(r => [r[0], r]));
  const placements = [];
  for (const [k, first] of byLabel) {
    if (k % 2 === 0) continue;
    const j = k + 1, second = byLabel.get(j);
    if (!second) throw Error("Missing consecutive tile " + j);
    const x = Math.min(first[1], second[1]), y = Math.min(first[2], second[2]);
    const w = Math.max(first[1]+first[3], second[1]+second[3])-x;
    const h = Math.max(first[2]+first[4], second[2]+second[4])-y;
    const separated = first[1]+first[3] <= second[1] || second[1]+second[3] <= first[1] ||
      first[2]+first[4] <= second[2] || second[2]+second[4] <= first[2];
    if (!separated || Math.min(w,h)!==j || Math.max(w,h)!==2*j ||
        first[3]*first[4]+second[3]*second[4]!==w*h) throw Error("Pair does not fill its bounding rectangle");
    const d = q*j, X = q*x, Y = q*y;
    if (w > h) placements.push([d-1,X,Y,d-1,d], [d,X+d-1,Y,d+1,d]);
    else placements.push([d-1,X,Y,d,d-1], [d,X,Y+d-1,d,d+1]);
  }
  if (placements.length !== byLabel.size) throw Error("Input contains an unpaired tile");
  const mask = placements.reduce((m,r) => m | (1n << BigInt(r[0]-1)), 0n);
  return {side:q*base.side, mask:mask.toString(16), placements:placements.sort((a,b)=>a[0]-b[0])};
}

function checkSquare(square) {
  const {side, placements} = square;
  const cells = new Uint8Array(side*side), seen = new Set();
  for (const [k,x,y,w,h] of placements) {
    if (seen.has(k) || Math.min(w,h)!==k || Math.max(w,h)!==k+1 ||
        x<0 || y<0 || x+w>side || y+h>side) throw Error("Invalid oblong");
    seen.add(k);
    for (let r=y;r<y+h;r++) for (let col=x;col<x+w;col++)
      if (cells[r*side+col]++) throw Error("Overlap");
  }
  if (!cells.every(v=>v===1)) throw Error("Uncovered cell");
  return cells.length;
}

const cases = JSON.parse(readFileSync(new URL("./two-boards-with-208.json", import.meta.url), "utf8"));
const base = cases[0].fixed.find(board => board.side === 208);
checkSquare(base);
for (const q of [1,2,3,4,5,6,7,8]) {
  const square = dilatePairs(base,q);
  const cells = checkSquare(square);
  console.log(JSON.stringify({q,cells,...square}));
}
