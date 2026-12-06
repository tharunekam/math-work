import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {pathToFileURL} from "node:url";
import {capacityModel} from "./matching347.mjs";
import {criticalPatterns, matchingBound} from "./matching34.mjs";
import {fieldCoordinates} from "./geometry463.mjs";
import {homogeneousTwo} from "../refined-246/verify246.mjs";
import {homogeneousMarkersMany} from "./homogeneous-markers-many.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const triangle = n => n * (n-1) / 2;
const digest = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");

function isTriangular(x) {
  if (x < 0) return false;
  const s = Math.floor((1+Math.sqrt(1+8*x))/2);
  return triangle(s) === x;
}

// Every collision uses all four anchor roles. If a tail-attachment color
// is absent, the internal graph is rainbow on the selected vertices.
export function partialSafe(m, h) {
  assert.ok(h >= 2 && h <= 5);
  for (let external = 2; external < h; external++) {
    if (isTriangular(m-external)) return false;
  }
  return true;
}

function auditSmallRoles() {
  // Two edge-disjoint affine cells share their label pair. Vertex 8 is padding.
  const roles = [0,1,2,3,2,3,0,1,2];
  const cells = [[0,1,2,3],[0,1,4,5]];
  const n = roles.length;
  let checks = 0;
  for (let h = 2; h <= 5; h++) {
    const groups = h-1;
    const adjacency = Array.from({length:n}, (_,i) =>
      Array.from({length:n}, (_,j) => Math.min(i,j)*n+Math.max(i,j)));
    for (const [a,b,l,r] of cells) {
      adjacency[b][r] = adjacency[r][b] = adjacency[a][l];
      adjacency[b][l] = adjacency[l][b] = adjacency[a][r];
    }
    for (let mask = 0; mask < 2**n; mask++) {
      const picked = Array.from({length:n}, (_,i) => i).filter(i => mask & (1<<i));
      const present = new Set(picked.map(i => roles[i]%groups));
      const actual = new Set();
      for (let i=0; i<picked.length; i++) for (let j=i+1; j<picked.length; j++) {
        actual.add(adjacency[picked[i]][picked[j]]);
      }
      const full = cells.filter(cell => cell.every(i => mask & (1<<i))).length;
      assert.equal(actual.size, triangle(picked.length)-2*full);
      if (present.size < groups) assert.equal(full,0);
      checks++;
    }
  }
  return checks;
}

function auditGridIntersections(prime) {
  const layers = fieldCoordinates(prime);
  let checks = 0;
  for (let first=0; first<layers.length; first++) {
    const inverse = new Map(layers[first].map(([x,y],i) => [x*prime+y,i]));
    for (let a=2; a<prime; a++) for (let u=1; u<prime; u++) for (let v=u+1; v<prime; v++) {
      // One common scalar normalizes a row gap to one, so all directions are preserved.
      const labels = [0,1,a].flatMap(x => [0,u,v].map(y => inverse.get(x*prime+y)));
      for (let other=0; other<layers.length; other++) {
        if (other===first) continue;
        for (let p=0; p<9; p++) for (let q=p+1; q<9; q++) {
          const selected = labels.filter((_, i) => i!==p && i!==q);
          const xs = new Set(selected.map(i => layers[other][i][0]));
          const ys = new Set(selected.map(i => layers[other][i][1]));
          assert.ok(xs.size>3 || ys.size>3);
          checks++;
        }
      }
    }
  }
  return {prime, checks};
}

export function verifyForty() {
  const bounds = Array.from({length:21}, (_,t) => matchingBound(40,t));
  assert.deepEqual(bounds.flatMap((v,t) => v>=27 ? [t] : []),[11]);
  const patterns = criticalPatterns(40,11,27);
  assert.equal(patterns.length,1);
  assert.deepEqual(patterns[0].map(record => [record.cells,record.endpoints]),[[9,6],[9,6],[9,6]]);
  return {bounds, critical: patterns[0], gridIntersections: [5,7,11].map(auditGridIntersections)};
}

export function verifyHigherTailTarget(target, h, model = capacityModel()) {
  assert.ok(partialSafe(target,h));
  const excluded = target-h;
  assert.ok(excluded >= 347); // This imported missing-total table begins at 347.
  const needed = model.missing.filter(x => x>excluded).map(x => x+h);
  const first = homogeneousTwo(target, needed);
  const rows = first.rows.slice();
  let remaining = first.remaining;
  const phases = [rows.length];
  for (let size=1; remaining.length && size<=7; size++) {
    const [next] = homogeneousMarkersMany([{target,totals:remaining}],size);
    rows.push(...next.rows);
    phases.push(next.rows.length);
    remaining = next.remaining;
  }
  assert.equal(remaining.length,0);
  rows.sort((a,b) => a[1]-b[1]);
  assert.deepEqual(rows.map(row => row[1]),needed);
  let edges = 0;
  let patterns = 0;
  let maxAnchors = 0;
  for (const [m,c,a,b,d,code] of rows) {
    const graph = verifyGraph([m],c,a,b,d,code);
    edges += graph.edges;
    patterns += graph.patterns;
    maxAnchors = Math.max(maxAnchors,graph.order);
  }
  return {target,shift:h,excluded,phases,required:rows.length,edges,patterns,maxAnchors,
    rowsSha256:digest(rows),requiredTotalsSha256:digest(needed)};
}

export function verify731() {
  const geometry = verifyForty();
  const finite = verifyHigherTailTarget(731,5);
  assert.equal(finite.rowsSha256,"45e1f5bfa90a66286f29e8976d4a971f8f91499b591440958df73d762ea18692");
  return {roleSubsets:auditSmallRoles(),geometry,finite};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verify731(),null,2));
}
