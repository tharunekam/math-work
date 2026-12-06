import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {requiredTotals} from "./alteration.mjs";
import {auditSmallBalanced, balancedModel} from "./balanced-alteration.mjs";
import {partialSafe} from "./higher-tail.mjs";
import {homogeneousMany} from "./homogeneous-many.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const triangle = n => n * (n-1) / 2;
const digest = object => createHash("sha256").update(JSON.stringify(object)).digest("hex");

export function verifyAlterationTargets(certificate) {
  auditSmallBalanced();
  const {profiles,markers} = certificate;
  const models = new Map();
  const jobs = profiles.map(([target,h,r,S,q0=100]) => {
    assert.ok(Number.isSafeInteger(q0) && q0>=1);
    const internal = target-h;
    assert.ok(partialSafe(target,h));
    assert.ok(triangle(S-2)<internal && internal<triangle(S)-2*(r-1));
    assert.notEqual(triangle(S-1)%2,internal%2);
    const key = [r,S,q0].join(",");
    if (!models.has(key)) models.set(key,balancedModel(r,S,q0));
    const totals = requiredTotals(models.get(key),target,h);
    return {target,h,r,S,totals};
  });
  const base = homogeneousMany(jobs,0,512);
  const graphs = new Map();
  const results = jobs.map(({target,h,r,S,totals},i) => {
    const extras = markers.filter(row=>row[0]===target);
    assert.deepEqual(extras.map(row=>row[1]),base[i].remaining);
    const rows = [...base[i].rows,...extras].sort((a,b)=>a[1]-b[1]);
    assert.deepEqual(rows.map(row=>row[1]),totals);
    const phases = [];
    for (const [m,total,a,b,d,code] of rows) {
      assert.equal(m,target);
      const key = [total,a,b,d,code].join(",");
      if (!graphs.has(key)) graphs.set(key,{total,a,b,d,code,indices:[]});
      graphs.get(key).indices.push(i);
      phases[d] = (phases[d] ?? 0)+1;
    }
    return {target,h,r,S,graphs:rows.length,phases:Array.from(phases,n=>n ?? 0),
      edges:0,patterns:0,maxAnchors:0,rowsSha256:digest(rows),requiredSha256:digest(totals)};
  });
  assert.equal(markers.length,base.reduce((sum,entry)=>sum+entry.remaining.length,0));

  // An identical labeled graph can avoid several targets. Paint its edges
  // once and check each induced palette against the full set of those targets.
  for (const {total,a,b,d,code,indices} of graphs.values()) {
    const targets = indices.map(i=>jobs[i].target);
    const graph = verifyGraph(targets,total,a,b,d,code);
    for (const i of indices) {
      const result = results[i];
      result.edges += graph.edges;
      result.patterns += graph.patterns;
      result.maxAnchors = Math.max(result.maxAnchors,graph.order);
    }
  }
  assert.equal(digest(results),certificate.expectedSha256);
  return results;
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  assert.ok(process.argv[2],"Pass the JSON certificate path.");
  const certificate = JSON.parse(readFileSync(process.argv[2],"utf8"));
  console.log(JSON.stringify(verifyAlterationTargets(certificate),null,2));
}
