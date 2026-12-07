import {readFileSync} from "node:fs";
import {relaxGeometry, validateCells} from "./reference-skyline.mjs";

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));

// A tile must have space above the skyline somewhere in an admissible orientation.
// All unfilled cells in the current lowest flat run must be spanned by eligible tiles.
// Every outer strip must also fit the total area forced into it by the axis bounds.
// For a k by k+1 tile, an overlap of t <= k at its latest possible k-wide start
// forces area (k+1)t. A k+1-wide orientation starts at least one column earlier,
// and its forced area k(t+1) is at least (k+1)t until the full area is reached.
function necessaryStripBounds({labels, rem, side, xl, xh, yl, yh, skyline, verticalPredecessors, X, Y, stop}) {
  const slopes = Array.from({length: 4}, () => new Int32Array(side + 2));
  const heightCounts = new Int16Array(side + 1);
  for (const h of skyline) heightCounts[h]++;
  let widths = 1n;
  const cutMask = (1n << BigInt(side + 1)) - 1n;
  for (let z = 0; z < labels.length; z++) {
    if (!(rem & (1 << z))) continue;
    const k = labels[z];
    const starts = [xh[z], side - xl[z] - k, yh[z], side - yl[z] - k];
    for (let d = 0; d < 4; d++) {
      slopes[d][starts[d] + 1] += k + 1;
      slopes[d][starts[d] + k + 1] -= k + 1;
    }
    let fitsSomewhere = false;
    let newWidths = widths;
    for (const w of [k, k + 1]) {
      const h = 2*k + 1 - w;
      const xmax = xh[z] - (w - k), ymax = yh[z] - (h - k);
      if (xmax < xl[z] || ymax < yl[z]) continue;
      let clearColumns = 0;
      for (let u = xl[z]; u < xmax + w; u++) {
        clearColumns = skyline[u] <= ymax ? clearColumns + 1 : 0;
        if (clearColumns >= w) {
          fitsSomewhere = true;
          break;
        }
      }
      if (!(verticalPredecessors[z] & rem) && yl[z] <= Y && Y <= ymax &&
          Math.max(X, xl[z]) <= Math.min(stop - w, xmax)) {
        newWidths |= widths << BigInt(w);
      }
    }
    if (!fitsSomewhere) return false;
    widths = newWidths & cutMask;
  }
  if (!(widths & (1n << BigInt(stop - X)))) return false;
  const rate = [0, 0, 0, 0], required = [0, 0, 0, 0];
  let left = 0, right = 0, bottom = 0, top = 0;
  let openAtBottom = 0, openAtTop = side - heightCounts[side];
  for (let cut = 1; cut <= side; cut++) {
    left += side - skyline[cut - 1];
    right += side - skyline[side - cut];
    openAtBottom += heightCounts[cut - 1];
    bottom += openAtBottom;
    top += openAtTop;
    openAtTop -= heightCounts[side - cut];
    for (let d = 0; d < 4; d++) {
      rate[d] += slopes[d][cut];
      required[d] += rate[d];
    }
    if (required[0] > left || required[1] > right ||
        required[2] > bottom || required[3] > top) return false;
  }
  return true;
}

function evaluateCase(known, missing, side, groups, cap, relaxGeometry, check) {
  const placed = known.map(([k,x,y,w,h],i) => {
    const offset = 3 * side * Number(groups[i]);
    return [k, x+offset, y+offset, w, h];
  });
  return relaxGeometry(placed,missing,[],side,cap,check);
}

function bandsByProjection(rows, normal, cuts) {
  const [a,b] = normal;
  const keys = rows.map(([,x,y,w,h], i) => [a*(2*x+w) + b*(2*y+h), i]);
  keys.sort((left, right) => left[0] - right[0]);
  if (new Set(keys.map(p => p[0])).size !== rows.length) throw Error("tied projections");
  const bands = Array(rows.length);
  for (const [rank,[,i]] of keys.entries()) {
    bands[i] = Number(rank >= cuts[0]) + Number(rank >= cuts[1]);
  }
  const firstSeen = [...new Set(bands)];
  return bands.map(band => firstSeen.indexOf(band)).join("");
}

const expected = read("six-three-band-repairs.json");
const reference = read("near-134-packed.json").exact134.placed;
let total = 0;
for (const test of expected.tests) {
  const groups = bandsByProjection(reference, test.normal, test.cuts);
  if (groups !== test.groups) throw Error("band membership differs");
  const result = evaluateCase(reference, [21], 134, groups, 300000, relaxGeometry, necessaryStripBounds);
  if (result.capped || result.solution || result.nodes !== test.nodes) throw Error("negative case differs");
  total += result.nodes;
}
const controls = read("n39-six-anchor-label-trades.json").positiveAnchors.map(anchor => {
  const known = anchor.tiles.slice(0,-1), missing = [anchor.tiles.at(-1)[0]];
  const groups = known.map((_,i) => i % 3);
  const result = evaluateCase(known, missing, 58, groups, 500000, relaxGeometry, necessaryStripBounds);
  if (result.capped || !result.solution) throw Error("positive control failed");
  const cells = validateCells(result.solution, anchor.tiles.map(t => t[0]), 58);
  return {mask:anchor.mask, cells, nodes:result.nodes};
});
if (total !== expected.total_nodes || JSON.stringify(controls) !== JSON.stringify(expected.positive_controls)) {
  throw Error("receipt mismatch");
}
console.log(JSON.stringify({cases:expected.tests.length, nodes:total, positive_controls:controls}));
