import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {reflectedProfile} from "./odd-reflection.mjs";

function foldCentral(source, length) {
  let omitted = 0;
  let reflected = 0;
  let explicitLeaves = 0;
  let explicitSplits = 0;

  function countLeaves(node) {
    if (!node.prime) return 1;
    return node.children.reduce((count, child) => count + countLeaves(child), 0);
  }

  function visit(node, fixedByReflection) {
    if (!node.prime) {
      explicitLeaves++;
      return node;
    }
    explicitSplits++;
    const prime = node.prime;
    const children = [];
    for (let residue = 0; residue < prime; residue++) {
      const partner = (length - residue) % prime;
      if (fixedByReflection && partner < residue) {
        omitted += countLeaves(node.children[residue]);
        reflected++;
        const earlier = {profile: source.profile, tree: children[partner]};
        children.push(reflectedProfile(earlier, length).tree);
      } else {
        const stillFixed = fixedByReflection && partner === residue;
        children.push(visit(node.children[residue], stillFixed));
      }
    }
    return {prime, children};
  }

  const [, b, c] = source.profile;
  assert.equal((length - b) % 3, b);
  assert.equal((length - c) % 5, c);
  const row = {profile: source.profile, tree: visit(source.tree, true)};
  const original = countLeaves(source.tree);
  assert.equal(explicitLeaves + omitted, original);
  return {row, omitted, reflected, explicitLeaves, explicitSplits, original, expanded: countLeaves(row.tree)};
}
const [certificate, witness, storedProfile] = process.argv.slice(2);
const {cutoff, length, profiles} = JSON.parse(readFileSync(certificate));
const input = readFileSync(storedProfile);
const central = JSON.parse(input);
const extracted = profiles.find(row => row.profile.join() === central.profile.join());
assert.deepEqual(central, extracted);
const source = createHash("sha1").update("blob " + input.length + "\0").update(input).digest("hex");
const {row, ...counts} = foldCentral(central, length);
const dir = mkdtempSync(join(tmpdir(), "w843-prefix-"));
try {
  const path = join(dir, "partial.json");
  const replay = fileURLToPath(new URL("./replay-pair.mjs", import.meta.url));
  function verify(profile) {
    writeFileSync(path, JSON.stringify({cutoff, length, profiles: [profile]}) + "\n");
    const out = execFileSync(process.execPath, [replay, path, resolve(witness), "--single-profile"], {encoding:"utf8"});
    return JSON.parse(out).proof;
  }
  console.log(JSON.stringify({cutoff, length, profile: row.profile, source, ...counts,
    before: verify(central), after: verify(row)}, null, 2));
} finally {
  rmSync(dir, {recursive:true, force:true});
}
