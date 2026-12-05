import assert from "node:assert/strict";
import {
  createHash
} from "node:crypto";
import {
  targets,
  totalsFor
} from "./model.mjs";
import {
  homogeneousTwo,
  homogeneousFixedThird
} from "../refined-246/verify246.mjs";

export function generate(onProgress = () => {}) {
  const templates = new Map(),
    phases = [];
  let jobs = targets.map(m => ({
    m,
    cs: totalsFor(m)
  }));
  for (let phase = 0; phase < 3; phase++) {
    const next = [];
    let covered = 0;
    for (const job of jobs) {
      const result = phase === 0 ?
        homogeneousTwo(job.m, job.cs, 256) :
        homogeneousFixedThird(job.m, job.cs, phase, 256);
      covered += result.rows.length;
      for (const row of result.rows) {
        const graph = row.slice(1);
        templates.set(graph.join(","), graph);
      }
      if (result.remaining.length)
        next.push({
          m: job.m,
          cs: result.remaining
        });
      onProgress({
        phase,
        target: job.m,
        remaining: result.remaining.length
      });
    }
    phases.push(covered);
    jobs = next;
  }
  assert.deepEqual(phases, [78250, 427, 9]);
  assert.deepEqual(jobs, []);
  const rows = [...templates.values()].sort((a, b) => {
    for (let i = 0; i < a.length; i++)
      if (a[i] !== b[i])
        return a[i] - b[i];
    return 0;
  });
  assert.equal(rows.length, 9245);
  const digest = createHash("sha256").update(JSON.stringify(rows)).digest("hex");
  assert.equal(digest, "9c737c83019972d5a6cc632790445bb0c8ab6afd9d28bfd1f295204247144633");
  return {
    rows,
    phases,
    digest
  };
}

if (import.meta.url === new URL(process.argv[1], "file:").href) {
  const result = generate();
  console.log(JSON.stringify({
    templates: result.rows.length,
    phases: result.phases,
    templatesSha256: result.digest,
    remainingPairs: 0
  }, null, 2));
}
