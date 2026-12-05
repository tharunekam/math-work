// Given the 13 directions in W247's witness, determine the minimum number of
// original physical blocks which must be dropped to support any projected STS.
// Run: node exact_repair_distance.cjs witness.json published-2-66-6-1.des
const fs = require("node:fs");
const {createHash} = require("node:crypto");
function solve(design, section, budget) {
  const selected = new Set(section);
  const outside = Array.from({length: 66}, (_, i) => i + 1).filter(x => !selected.has(x));
  const pairOwner = Array.from({length: 67}, () => new Int16Array(67).fill(-1));
  const kind = [];
  const originalSecants = [];
  const mandatory = [];
  // -1 denotes a forbidden original two-secant, 0..20 identifies an original
  // three-secant, and 32+row identifies a possible additional deletion.
  for (const [index, block] of design.entries()) {
    const n = block.filter(x => selected.has(x)).length;
    if (n > 3) throw new Error("Unexpected original four-secant");
    if (n === 2) {
      kind[index] = -1;
      mandatory.push(index);
    } else if (n === 3) {
      kind[index] = originalSecants.length;
      originalSecants.push(block.filter(x => selected.has(x)).map(x => section.indexOf(x)));
    } else {
      kind[index] = 32 + index;
    }
    for (const x of block) for (const y of block) if (x !== y) {
      if (pairOwner[x][y] !== -1) throw new Error("Repeated catalogue pair");
      pairOwner[x][y] = index;
    }
  }
  const candidates = new Map();
  const supportId = (a, b, c) => a * 169 + b * 13 + c;
  const pointMask = points => points.reduce((m, x) => m | (1n << BigInt(x)), 0n);
  function popcount(mask) {
    let count = 0;
    while (mask) { mask &= mask - 1; count++; }
    return count;
  }

  let examined = 0;
  let eligibleRows = 0;
  // Every new physical secant has exactly three inside points and three outside
  // points. Its six-block determines all previously retained pairs it would repeat.
  for (let a = 0; a < 13; a++) for (let b = a + 1; b < 13; b++) for (let c = b + 1; c < 13; c++) {
    const id = supportId(a, b, c);
    const support = [section[a], section[b], section[c]];
    const list = [];
    for (let u = 0; u < 53; u++) for (let v = u + 1; v < 53; v++) for (let w = v + 1; w < 53; w++) {
      examined++;
      const row = support.concat([outside[u], outside[v], outside[w]]);
      let hitSecants = 0;
      const loss = new Set();
      // Inside-inside pairs are handled in the triangle decomposition below.
      let overBudget = false;
      for (let j = 3; j < 6 && !overBudget; j++) for (let i = 0; i < j; i++) {
        const raw = pairOwner[row[j]][row[i]];
        if (raw < 0) throw new Error("Missing pair in the complete catalogue design");
        const t = kind[raw];
        if (t < 0) continue;
        if (t < 32) hitSecants |= 1 << t;
        else loss.add(t);
        if (popcount(hitSecants) + loss.size > budget) { overBudget = true; break; }
      }
      if (!overBudget) {
        list.push({mask: pointMask(row), hitSecants, loss: [...loss]});
        eligibleRows++;
      }
    }
    candidates.set(id, list);
  }

  let subsetCases = 0;
  let failedCases = 0;
  let abstractSystems = 0;
  let physicalNodes = 0;
  let witness = null;
  function testDeletedSecants(deleted, countDeleted) {
    subsetCases++;
    const leave = Array.from({length: 13}, (_, i) => 8191 ^ (1 << i));
    for (const [i, triple] of originalSecants.entries()) if (!(deleted & (1 << i))) {
      for (const a of triple) for (const b of triple) leave[a] &= ~(1 << b);
    }
    const usable = new Map();
    for (const [id, list] of candidates) {
      const filtered = list.filter(row =>
        (row.hitSecants & ~deleted) === 0 && row.loss.length <= budget - countDeleted);
      if (filtered.length) usable.set(id, filtered);
    }

    function pack(ids, i, chosen, loss) {
      physicalNodes++;
      if (i === ids.length) {
        witness = {deleted_secants_mask: deleted, other_loss: [...loss], new_rows: chosen.map(String)};
        return true;
      }
      for (const row of usable.get(ids[i])) {
        const nextLoss = new Set([...loss, ...row.loss]);
        if (nextLoss.size + countDeleted > budget) continue;
        const clashes = chosen.some(mask => {
          const intersection = mask & row.mask;
          return intersection !== 0n && (intersection & (intersection - 1n)) !== 0n;
        });
        if (!clashes && pack(ids, i + 1, chosen.concat(row.mask), nextLoss)) return true;
      }
      return false;
    }

    function toggle(a, b) {
      leave[a] ^= 1 << b;
      leave[b] ^= 1 << a;
    }
    function decompose(gaps) {
      let bestPair, options;
      for (let a = 0; a < 13; a++) for (let b = a + 1; b < 13; b++) if (leave[a] & (1 << b)) {
        const choices = [];
        for (let c = 0; c < 13; c++) if ((leave[a] & leave[b]) & (1 << c)) {
          const trio = [a,b,c].sort((x,y) => x-y);
          const id = supportId(...trio);
          if (usable.has(id)) choices.push([id,c]);
        }
        if (!choices.length) return false;
        if (!options || choices.length < options.length) { bestPair = [a,b]; options = choices; }
      }
      if (!options) {
        abstractSystems++;
        const ordered = gaps.slice().sort((a,b) => usable.get(a).length - usable.get(b).length);
        return pack(ordered, 0, [], new Set());
      }
      const [a,b] = bestPair;
      for (const [id,c] of options) {
        toggle(a,b); toggle(a,c); toggle(b,c);
        if (decompose(gaps.concat(id))) return true;
        toggle(a,b); toggle(a,c); toggle(b,c);
      }
      return false;
    }

    if (decompose([])) return true;
    failedCases++;
    return false;
  }
  function subsets(start, deleted, countDeleted) {
    if (testDeletedSecants(deleted, countDeleted)) return true;
    if (countDeleted < budget) for (let i = start; i < originalSecants.length; i++) {
      if (subsets(i + 1, deleted | (1 << i), countDeleted + 1)) return true;
    }
    return false;
  }
  subsets(0,0,0);
  return {mandatory_two_secant_deletions: mandatory.length, original_three_secants: originalSecants.length,
    additional_budget: budget, candidate_physical_rows_tested: examined, eligible_rows: eligibleRows,
    lost_secant_subsets_examined: subsetCases, failed_cases: failedCases, abstract_completions: abstractSystems,
    physical_packing_nodes: physicalNodes, witness};
}
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const raw=fs.readFileSync(process.argv[3]);
if (createHash("sha256").update(raw).digest("hex") !== input.design_source_sha256) throw new Error("Catalogue digest mismatch");
const original=raw.toString("ascii").split("blocks :=")[input.published_design_number].split("isBinary")[0];
const rows=[...original.matchAll(/\[\s*\d+(?:,\s*\d+){5}\s*\]/g)].map(match => match[0].match(/\d+/g).map(Number));
if (rows.length!==143) throw new Error("Incomplete catalogue table");
const upperBudget=input.lost_eligible_physical_blocks;
const lower=solve(rows,input.section,upperBudget-1);
const positiveControl=solve(rows,input.section,upperBudget);
if (lower.witness || !positiveControl.witness) throw new Error("Changed finite optimum");
console.log(JSON.stringify({minimum_original_block_deletions:lower.mandatory_two_secant_deletions+upperBudget,maximum_original_blocks_retained:rows.length-lower.mandatory_two_secant_deletions-upperBudget,lower,positiveControl},null,2));
