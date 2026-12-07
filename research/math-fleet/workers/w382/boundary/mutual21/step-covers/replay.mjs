import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

function read(name) {
  return readFileSync(new URL(name, import.meta.url), 'utf8');
}

export const expected = JSON.parse(read('certificate.json'));
const bit = d => 1 << (d - 1);
const mask = steps => steps.reduce((word, d) => word | bit(d), 0);
const asSteps = word => Array.from({length: 29}, (_, i) => i + 1).filter(d => word & bit(d));
const siteList = (a, d) => [a, a + d, a + 2*d, a + 3*d];
const code = ap => 32 * ap.a + ap.d;

function inclusionMinimal(masks) {
  const population = n => asSteps(n).length;
  const sorted = [...new Set(masks)].sort((a,b) => population(a) - population(b) || a - b);
  const result = [];
  for (const word of sorted) {
    if (!result.some(other => (other & word) === other)) result.push(word);
  }
  return result;
}

// Visit each size-k subset of the 29 possible common differences exactly once.
function enumerate(menus, k) {
  let visited = 0;
  const covers = [];
  for (let pick = (1 << k) - 1; pick < 2**29;) {
    visited++;
    if (menus.every(menu => (menu & pick) !== 0)) covers.push(asSteps(pick));
    const least = pick & -pick;
    const next = pick + least;
    pick = next + Math.floor(((next ^ pick) / least) / 4);
  }
  return {visited, covers};
}

export function reconstruct() {
  const input = read('../../crossing-residuals21.tsv');
  assert.equal(createHash('sha256').update(input).digest('hex'), expected.input_sha256);
  const pairs = input.trim().split(/\r?\n/).map(line => line.trim().split(/\s+/).slice(0, 2).map(Number));
  assert.equal(pairs.length, expected.unoriented_pairs);
  const apCatalogue = [];
  for (let d = 1; 3*d < 90; d++) {
    for (let a = 0; a + 3*d < 90; a++) {
      if (a + d < 45 && 45 <= a + 2*d) apCatalogue.push({a, d, sites: siteList(a,d)});
    }
  }
  assert.equal(apCatalogue.length, 337);
  const records = [], menus = {plain: new Set(), erased: new Set()};
  const robust = new Set(expected.erased.example), plain = new Set(expected.plain.example);
  let erasures = 0;
  for (const [left, right] of pairs) {
    const sites = Array.from({length: 90}, (_, i) =>
      Boolean(Math.floor((i < 45 ? left : right) / 2**(i < 45 ? i : 89-i)) % 2));
    assert.equal(sites.slice(0,45).filter(Boolean).length, 21);
    assert.equal(sites.slice(45).filter(Boolean).length, 21);
    const progressions = apCatalogue.filter(ap => ap.sites.every(i => sites[i]));
    const available = new Map();
    for (let cut = 0; cut <= 90; cut++) {
      if (cut !== 90 && !sites[cut]) continue;
      const list = progressions.filter(ap => !ap.sites.includes(cut));
      const menu = mask(list.map(ap => ap.d));
      assert(menu);
      if (cut === 90) menus.plain.add(menu);
      else { menus.erased.add(menu); erasures++; }
      available.set(cut, menu);
    }
    // This certificate lists occupied APs with empty common site intersection.
    // Its first AP also has a common difference in the seven-element family.
    const allowed = progressions.filter(ap => robust.has(ap.d));
    let proof;
    for (const first of allowed.filter(ap => plain.has(ap.d))) {
      const candidates = [first];
      let common = first.sites;
      while (common.length) {
        let best = null, next = common;
        for (const ap of allowed) {
          const shared = common.filter(site => ap.sites.includes(site));
          if (shared.length < next.length) { best = ap; next = shared; }
        }
        assert(best);
        candidates.push(best);
        common = next;
      }
      if (!proof || candidates.length < proof.length) proof = candidates;
    }
    assert(proof && proof.every(ap => ap.sites.every(i => sites[i])));
    assert(proof[0].sites.every(i => proof.some(ap => !ap.sites.includes(i))));
    records.push({left, right, available, codes: proof.map(code)});
  }
  assert.equal(erasures, expected.occupied_one_point_erasures);
  return {records, menus};
}

export function audit() {
  const {records, menus} = reconstruct();
  const result = {};
  for (const name of ['plain', 'erased']) {
    const cert = expected[name], min = inclusionMinimal(menus[name]);
    assert.equal(menus[name].size, cert.distinct_masks);
    assert.equal(min.length, cert.minimal_masks);
    const core = cert.lower_witnesses.map(([row, cut, steps]) => {
      assert.equal(records[row].available.get(cut), mask(steps));
      return mask(steps);
    });
    const lower = enumerate(core, cert.minimum - 1);
    assert.equal(lower.visited, cert.checked_at_lower);
    assert.deepEqual(lower.covers, []);
    const upper = enumerate(min, cert.minimum);
    assert.equal(upper.visited, cert.checked_at_minimum);
    assert.deepEqual(upper.covers, cert.all_minimum_families);
    assert(upper.covers.some(steps => mask(steps) === mask(cert.example)));
    result[name] = {minimum: cert.minimum, minimizing_families: upper.covers.length,
      lower_subsets: lower.visited, equal_size_subsets: upper.visited, physical_lower_witnesses: core.length};
  }
  return {...result, physical_pairs: records.length, proof_codes: records.reduce((n,r) => n+r.codes.length, 0),
    three_code_rows: records.map((r,i) => r.codes.length === 3 ? i : -1).filter(i => i >= 0)};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(audit(), null, 2));
}
