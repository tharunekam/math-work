import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { gunzipSync } from "node:zlib";

function partition(certificate, source, digest) {
  const {distance, rows, root} = certificate;
  const seeds = ({2: [3488, 7147], 3: [14727], 4: [18928], 5: [15892]})[distance] || [];
  if (certificate.bound !== 21 || !certificate.exact_two || !certificate.near_cubic ||
      rows.length !== source.rows || root !== rows.length - 1) throw Error("input mismatch");
  const owner = new Int16Array(rows.length).fill(-1);
  const cases = [];
  const blocked = new Set();
  for (const start of [...seeds, root]) {
    const active = new Set(), stack = [start], boundary = new Map();
    while (stack.length > 0) {
      const i = stack.pop();
      if (active.has(i)) continue;
      if (blocked.has(i)) throw Error("blocked root or misplaced target");
      active.add(i);
      for (const action of rows[i][4]) {
        const child = Number.isInteger(action) ? action
          : action && !Array.isArray(action) && typeof action === "object" ? action.row : undefined;
        if (child === undefined) continue;
        if (!Number.isInteger(child) || child < 0 || child >= i) throw Error("invalid child");
        if (blocked.has(child)) boundary.set(child, (boundary.get(child) || 0) + 1);
        else stack.push(child);
      }
    }
    const ids = [...active].sort((a,b) => a-b);
    for (const id of ids) {
      if (owner[id] !== -1) throw Error("proof regions overlap");
      owner[id] = cases.length;
    }
    cases.push({
      root: start, excluded_patterns: [...blocked], rows: ids.length,
      ids_sha256: digest(ids.join("\n")+"\n"),
      boundary_calls: [...boundary].sort((a,b)=>a[0]-b[0]),
    });
    blocked.add(start);
  }
  if (owner.includes(-1)) throw Error("proof regions omit a state");
  return {distance, rows: rows.length, source_git_blob: source.source_git_blob,
    marked_vertices: [0,1], patterns: seeds.map(id => ({id, order: rows[id][0], edges: rows[id][1]})), cases};
}

const sha256 = data => createHash("sha256").update(data).digest("hex");
const worker = new URL("../", import.meta.url);
const pins = JSON.parse(readFileSync(new URL("checker/first-nontrivial-forks.json", worker)));
const checked = pins.map(source => {
  const file = new URL(`search/certificates/near-distance${source.distance}.json.gz`, worker);
  const raw = readFileSync(file);
  const blob = createHash("sha1").update(`blob ${raw.length}\0`).update(raw).digest("hex");
  if (blob !== source.source_git_blob) throw Error("source hash differs at " + file);
  return partition(JSON.parse(gunzipSync(raw)), source, sha256);
});
console.log(JSON.stringify(checked, null, 2));
