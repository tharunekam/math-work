import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {finiteModel, requiredTotals} from "./alteration.mjs";
import {verifyGraph} from "../../bounded-nine-model.mjs";

const digest = x => createHash("sha256").update(JSON.stringify(x)).digest("hex");

export function verify811(rows) {
  const totals = requiredTotals(finiteModel(27,42),811,4);
  assert.equal(totals.length,5779);
  assert.deepEqual(rows.map(row => row[1]),totals);
  const phases = Array(4).fill(0);
  let edges=0, attachments=0, palettes=0, maxAnchors=0;
  for (const row of rows) {
    const [m,c,a,b,d,code] = row;
    assert.ok(row.length===6 && row.every(Number.isSafeInteger));
    assert.ok(m===811 && a>=0 && b>=0 && d>=0 && d<phases.length && code>=0 && code<3**9);
    const result=verifyGraph([m],c,a,b,d,code);
    edges+=result.edges;
    attachments+=result.order;
    palettes+=result.patterns;
    maxAnchors=Math.max(maxAnchors,result.order);
    phases[d]++;
  }
  assert.deepEqual(phases,[5594,165,19,1]);
  return {target:811,total:totals.length,phases,edges,attachments,palettes,maxAnchors,
    rowsSha256:digest(rows),totalsSha256:digest(totals)};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const read = file => JSON.parse(readFileSync(new URL(file,import.meta.url),"utf8"));
  const result = verify811(read("./811-rows.json"));
  assert.deepEqual(result,read("./811-verified.json"));
  console.log(JSON.stringify(result,null,2));
}
