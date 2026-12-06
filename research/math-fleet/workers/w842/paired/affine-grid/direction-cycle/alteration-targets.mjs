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
  const {profiles, markers} = certificate;
  const jobs = profiles.map(([target, h, r, S, q0 = 100]) => {
    assert.ok(Number.isSafeInteger(q0) && q0 >= 1);
    const internal = target-h;
    assert.ok(partialSafe(target, h));
    assert.ok(triangle(S-2) < internal && internal < triangle(S)-2*(r-1));
    assert.notEqual(triangle(S-1)%2, internal%2);
    const totals = requiredTotals(balancedModel(r,S,q0),target,h);
    return {target, h, r, S, totals};
  });
  const base = homogeneousMany(jobs, 0, 512);
  const results = [];
  for (const [i, job] of jobs.entries()) {
    const {target,h,r,S,totals} = job;
    const extras = markers.filter(row => row[0] === target);
    assert.deepEqual(extras.map(row => row[1]), base[i].remaining);
    const rows = [...base[i].rows, ...extras].sort((a,b) => a[1]-b[1]);
    assert.deepEqual(rows.map(row => row[1]), totals);
    let edges = 0;
    let patterns = 0;
    let maxAnchors = 0;
    const phases = [];
    for (const [m,total,a,b,d,code] of rows) {
      phases[d] = (phases[d] ?? 0) + 1;
      const graph = verifyGraph([m],total,a,b,d,code);
      edges += graph.edges;
      patterns += graph.patterns;
      maxAnchors = Math.max(maxAnchors,graph.order);
    }
    results.push({target,h,r,S,graphs:rows.length,phases:Array.from(phases,n => n ?? 0),
      edges,patterns,maxAnchors,rowsSha256:digest(rows),requiredSha256:digest(totals)});
  }
  assert.equal(digest(results), certificate.expectedSha256);
  return results;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  assert.ok(process.argv[2], "Pass the JSON certificate path.");
  const certificate = JSON.parse(readFileSync(process.argv[2], "utf8"));
  console.log(JSON.stringify(verifyAlterationTargets(certificate), null, 2));
}
