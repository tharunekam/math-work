import assert from "node:assert/strict";
import fs from "node:fs";
import {solveProjection} from "./projection.mjs";
import {replayProjectionCertificate} from "./independent-31.mjs";
const read = path => JSON.parse(fs.readFileSync(new URL(path, import.meta.url), "utf8"));
const target = read("case-31.json");
const certificate = read("case-31-receipt.json");
const answer = solveProjection(target, target.budgets);
assert.deepEqual(answer, certificate.result);
const replay = replayProjectionCertificate(target, answer.rounds.map(r => r.pending));
assert.deepEqual(replay, certificate.independent);
console.log(JSON.stringify({status: answer.status, rounds: answer.rounds.map(r => r.stats),
  independent: replay.rootReports, finalBoundary: answer.remaining}));
