/** List every exact left completion of each of the twelve fixed central right supports. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {exactCap23} from './raw_split.mjs';
import {makeCoreOracle} from './check_sparse_cores.mjs';

const reflect = mask => {
  let result = 0;
  for (let i = 0; i < 45; i++) result = 2*result + Math.floor(mask / 2**i) % 2;
  return result;
};

function enumerate(core, need, cap) {
  const rules = Array.from({length: 45}, () => []);
  let initial = 0n;
  for (let start = 0; start < 45; start++) {
    for (let step = 1; start+3*step < 90; step++) {
      const points = [start, start+step, start+2*step, start+3*step];
      const right = points.filter(p => p >= 45);
      if (right.some(p => !(BigInt(core) & (1n << BigInt(p-45))))) continue;
      const left = points.filter(p => p < 45);
      const forbid = 1n << BigInt(start);
      if (left.length === 1) initial |= forbid;
      else {
        const rest = left.slice(2).reduce((w,p) => w | (1n << BigInt(p)), 0n);
        rules[left[1]].push([rest, forbid]);
      }
    }
  }
  const selections = [];
  let nodes = 0;
  const low = Array.from({length: 46}, (_, n) => (1n << BigInt(n))-1n);

  function capacity(n, available) {
    const forward = [], reverse = [];
    for (let i = 0; i < n; i+=20) forward.push(Math.min(20, n-i));
    reverse.push(...forward.toReversed());
    function bound(parts) {
      let offset = 0, sum = 0;
      for (const length of parts) {
        sum += cap[Number((available >> BigInt(offset)) & low[length])];
        offset += length;
      }
      return sum;
    }
    return Math.min(bound(forward), bound(reverse));
  }

  function visit(n, on, banned, remaining) {
    nodes++;
    if (!remaining) {
      selections.push(Number(on));
      return;
    }
    if (capacity(n, low[n] & ~banned) < remaining) return;
    const j = n-1;
    visit(j, on, banned, remaining);
    const site = 1n << BigInt(j);
    if (banned & site) return;
    const next = on | site;
    let cuts = banned;
    for (const [required, exclude] of rules[j]) if ((next & required) === required) cuts |= exclude;
    visit(j, next, cuts, remaining-1);
  }

  visit(45, 0n, initial, need);
  selections.sort((a,b) => a-b);
  return {nodes, selections};
}

export {enumerate, reflect};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const fixture = new URL('matrix/central-compatibility/small-left-fibres.json', import.meta.url);
  const record = JSON.parse(readFileSync(fixture));
  const cap = exactCap23().subarray(0, 2**20);
  const reverseTest = makeCoreOracle(cap, 21);
  const reviewed = new Map();
  for (const group of record.groups) {
    const result = enumerate(group.key, 20, cap);
    assert.equal(result.nodes, group.enumeration_states);
    assert.deepEqual(result.selections, group.left_words);
    for (const left of result.selections) {
      if (reviewed.has(left)) continue;
      assert.equal(left.toString(2).replaceAll('0','').length,20);
      const board = BigInt(left) | (BigInt(group.key) << 45n);
      for (let d=1n; 3n*d<90n; d++) assert.equal(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)),0n);
      const reflected = reflect(left);
      const result = reverseTest(reflected);
      assert.equal(result.left, null);
      reviewed.set(left, {left, reflected, states: result.nodes});
    }
  }
  assert.deepEqual([...reviewed.values()].sort((a,b)=>a.left-b.left), record.right_exclusions);
  console.log(JSON.stringify({classes:record.groups.length, distinct_left:reviewed.size,
    physical_21_profiles:record.profile_counts.all_twelve_supports}));
}
