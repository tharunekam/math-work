import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {verifyEnvelope} from "./ratio-envelope.mjs";

const csv = readFileSync(new URL("./all-totals-512.csv", import.meta.url), "utf8");
const result = verifyEnvelope(csv, {ratios: [512], previousAllTargetThreshold: 11999743});
assert.equal(result.reports[0].lower, 7998339);
console.log(JSON.stringify(result, null, 2));
