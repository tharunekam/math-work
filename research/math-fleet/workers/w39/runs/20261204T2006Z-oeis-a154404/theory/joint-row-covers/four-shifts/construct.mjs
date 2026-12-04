// Reproduce the four-shift Fibonacci/Catalan progressions with Node 20 or later.
// Usage: node construct.mjs even.json odd.json
// Output order in each file: shifts [0,1,2,5], then shifts [1,2,5,14].
// These arrays are byte-identical to the published four-shift certificates.
// The solver uses soft clause weights and one assigned residue per modulus.
// Each cell is an (index modulo 10080, shift) pair with odd residual.
// Its clauses permit an assignment to any modulus that divides that residual.
// Complete certificates must still be checked by verify.mjs for prime equality.
import {writeFileSync} from 'node:fs';

// The initial 65-modulus pool and two explicit starting assignments below
// fully specify this finite search. The two starts leave 28 (even N) and
// 151 (odd N) uncovered cells on shifts [0,1,2,5]. The other stages check
// their exact best counts while replaying. The V8 replay took about 60 s.
//
// Fixed-period limit. Set m=5040 and P=2m. Since m is even,
// F_P=F_m*L_m and F_(P+1)-1=F_m*L_(m+1). Consecutive Lucas numbers
// are coprime. The moduli whose Fibonacci pair returns to (0,1) at P
// are therefore exactly the divisors of F_m. Additional pairwise-coprime
// choices at this period require splitting the remaining factors.
// Increasing P increases the number of required (index,shift) cells.
//
// In separate bounded five-shift trials, [1,2,5,14,42] left 91/23520
// (odd N) and 145/26880 (even N); [0,1,2,5,14] left 194/23520 and
// 277/26880. These are witnessed upper bounds on the minimum missing
// count, not impossibility bounds. Their phases, row totals and settings
// are in Git blob 20f620c544f748aa5f32d4eb2dd56639c4e10f15.
//
const period = 10080;
const base = ["3","5","7","11","13","17","19","23","29","31","41","47","61","71","83","107","167","181","211","241","281","421","503","541","631","911","1009","1103","1427","1601","2161","2521","3041","3361","8641","14503","20641","21211","31249","45361","103681","109441","141961","721561","767131","1461601","5208481","9761221","28002241","35239681","65740583","764940961","8288823481","10749957121","10783342081","12317523121","4322424761927","23735900452321","140207234004601","571385160581761","13373763765986881","115613939510481515041","2563987147105929622138082038024801","13076262780531942679085440491796970310241","1538486683044957457804703332422378490845205172402364196823041"];
const startVectors = [["0","0","2","2","3","5","7","1","4","3","1","5","60","3","45","1","24","178","72","107","8","1","371","388","209","93","667","149","1329","1340","4","2144","1549","2692","419","6766","20032","8401","15","41466","145","2733","93067","650302","83006","1225874","596639","533758","19255699","14003157","4424367","672651173","495144312","10048548390","7778742049","12317523114","2014207498310","89","18413858779617","4982336733575","13065710023558801","108073825705735161852","509269103905278413979403218762339","13076240778475253212788517508474866261778","1538486683044957457804703274820246255420449286196165511457830"],["0","0","3","3","5","2","4","8","1","6","2","1","22","69","48","99","142","96","2","225","4","0","51","399","539","885","516","877","592","482","149","992","2289","2584","5258","60","26","13162","34","2285","96914","63075","135197","87650","526309","375059","4881015","9761215","1699710","31715103","4424366","764940911","6766","10749447078","598749986","12317523114","701408734","23735898274017","10610209857724","571383324269863","2","115613935445155708135","66006729306167913219622774438520","2275166685818195152909787434005845292198","1523795442953640349433541539393169064268044565038734827206803"]];
const generic = [0, 1, 2, 5];
const positive = [1, 2, 5, 14];

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function deriveCofactors() {
  const used = [2n, ...base.map(BigInt)];
  const extra = new Map();
  let a = 0n, b = 1n;
  for (let rank = 1; rank <= 5040; rank++) {
    [a, b] = [b, a + b];
    if (5040 % rank) continue;
    let part = a;
    for (const modulus of used) {
      let shared;
      while ((shared = gcd(modulus, part)) > 1n) part /= shared;
    }
    if (part > 1n) {
      extra.set(rank, part);
      used.push(part);
    }
  }
  return extra;
}

// These integer product decompositions were found by bounded Pollard p-1;
// primality is unnecessary. Their order below is part of the deterministic search.
function splitCofactors(extra) {
  const known = new Map([
    [560, ['164154312001','6135922241','13264519466034652481']],
    [5040, ['1474956001', String(extra.get(5040) / 1474956001n)]],
  ]);
  return Array.from(extra, ([rank, modulus]) => {
    const factors = known.get(rank) ?? [String(modulus)];
    if (factors.reduce((product, f) => product * BigInt(f), 1n) !== modulus)
      throw Error('Invalid split at rank '+rank);
    return [String(modulus), factors];
  });
}

function makeClauses(moduli, parity, shifts) {
  const cells = [];
  for (let index = 0; index < period; index++) {
    const fibParity = Number(index % 3 !== 0);
    for (const shift of shifts)
      if ((fibParity + shift % 2 + parity) % 2 === 1) cells.push([index, shift]);
  }
  const rows = [];
  for (const q of moduli) {
    const p = BigInt(q), small = p < 2n ** 52n;
    const m = small ? Number(p) : p, zero = small ? 0 : 0n, one = small ? 1 : 1n;
    let a = zero, b = one;
    const fib = [];
    do {
      fib.push(a);
      const sum = a + b;
      a = b;
      b = sum >= m ? sum - m : sum;
    } while ((a !== zero || b !== one) && fib.length <= period);
    if (period % fib.length) throw Error('Invalid base modulus '+q);
    const ids = new Int32Array(cells.length), groups = [], targets = [], lookup = new Map();
    for (let i = 0; i < cells.length; i++) {
      const [index, shift] = cells[i];
      const residue = (fib[index % fib.length] + (small ? shift : BigInt(shift))) % m;
      let j = lookup.get(residue);
      if (j === undefined) {
        j = groups.length;
        groups.push([]);
        targets.push(String(residue));
        lookup.set(residue, j);
      }
      ids[i] = j;
      groups[j].push(i);
    }
    rows.push({q, groups, ids, targets});
  }
  return {rows,n:cells.length};
}

function optimize(rows, n, moves, seed, start, keepProbability) {
  let state = seed >>> 0;
  function random() {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return (state >>> 0) / 4294967296;
  }
  const count = new Uint16Array(n), weights = new Int32Array(n);
  weights.fill(1);
  const selected = new Int32Array(rows.length);
  selected.fill(-1);
  let missing = n;
  function select(q, j) {
    const prev = selected[q];
    if (j === prev) return;
    if (prev >= 0) for (const i of rows[q].groups[prev]) if (--count[i] === 0) missing++;
    selected[q] = j;
    if (j >= 0) for (const i of rows[q].groups[j]) if (count[i]++ === 0) missing--;
  }
  function initialize() {
    selected.fill(-1);
    count.fill(0);
    missing = n;
    for (let q = 0; q < rows.length; q++) {
      const row = rows[q];
      if (start && random() < keepProbability) {
        const previous = row.targets.indexOf(start[row.q]);
        if (previous >= 0) { select(q,previous); continue; }
      }
      let best = -1, choice = -1;
      for (let j = 0; j < row.groups.length; j++) {
        let gain = 0;
        for (const i of row.groups[j]) if (count[i] === 0) gain++;
        gain *= 0.8 + random() * 0.4;
        if (gain > best) { best = gain; choice = j; }
      }
      select(q, choice);
    }
  }
  function current() {
    return Object.fromEntries(rows.map((row,q) => [row.q,row.targets[selected[q]]]));
  }
  initialize();
  let best = missing, record = current(), since = 0;
  const tabu = new Int32Array(rows.length);
  tabu.fill(-1000000);
  for (let step = 1; step <= moves && best > 0; step++) {
    if (since > 700) {
      start = record;
      initialize();
      since = 0;
      weights.fill(1);
      tabu.fill(-1000000);
    }
    let position = Math.floor(random() * missing), cell = 0;
    for (; cell < n; cell++) if (!count[cell] && position-- === 0) break;
    if (cell === n) break;
    let high = -1e15, pick = 0;
    const noise = random() < 0.08;
    for (let q = 0; q < rows.length; q++) {
      const row = rows[q];
      let lost = 0, gained = 0;
      for (const j of row.groups[selected[q]]) if (count[j] === 1) lost += weights[j];
      for (const j of row.groups[row.ids[cell]]) if (!count[j]) gained += weights[j];
      let score = (gained - lost) / (noise ? 1 + random() * 2 : 1)
        + (random() - 0.5) * (noise ? 4 : 0.04);
      if (step - tabu[q] < 3) score -= 50;
      if (score > high) { high = score; pick = q; }
    }
    if (high < 0.02 && random() < 0.65)
      for (let i = 0; i < n; i++) if (!count[i]) weights[i]++;
    select(pick, rows[pick].ids[cell]);
    tabu[pick] = step;
    since++;
    if (missing < best) { best = missing; record = current(); since = 0; }
  }
  return {best,record};
}

function removeRedundancy(rows, n, record, parity, shifts) {
  const count = new Uint16Array(n);
  const group = row => row.groups[row.targets.indexOf(record[row.q])];
  for (const row of rows) for (const i of group(row)) count[i]++;
  if (count.some(v => v === 0)) throw Error('Incomplete result');
  const kept = [];
  for (const row of rows.slice().reverse()) {
    const cells = group(row);
    if (cells.every(i => count[i] > 1)) {
      for (const i of cells) count[i]--;
    } else {
      kept.push([row.q, record[row.q]]);
    }
  }
  return {parity,period,shifts,residues:kept.reverse()};
}

const extra = deriveCofactors(), splits = splitCofactors(extra);
const pool74 = base.concat(Array.from(extra.values(),String));
const pool77 = base.concat(splits.flatMap(([,fs]) => fs));

function transfer(record) {
  const converted = {...record};
  for (const [m, factors] of splits)
    for (const f of factors) converted[f] = String(BigInt(record[m]) % BigInt(f));
  return converted;
}
function solve(pool, parity, shifts, moves, seed, start, keepProbability, expect) {
  const {rows,n} = makeClauses(pool,parity,shifts);
  const result = optimize(rows,n,moves,seed,start,keepProbability);
  if (result.best !== expect) throw Error('Replay mismatch: '+result.best+' instead of '+expect);
  const certificate = expect === 0 ? removeRedundancy(rows,n,result.record,parity,shifts) : null;
  return {...result,certificate};
}
const output = [];
for (const parity of [0,1]) {
  const start = Object.fromEntries(base.map((m,i) => [m,startVectors[parity][i]]));
  const coarseGeneric = solve(pool74,parity,generic,4500,parity ? 73221 : 908371,start,.88,parity ? 6 : 0);
  const coarsePositive = solve(pool74,parity,positive,4500,73221,coarseGeneric.record,.88,parity ? 8 : 0);
  if (parity === 0) {
    output.push([coarseGeneric.certificate,coarsePositive.certificate]);
  } else {
    const finerGeneric = solve(pool77,parity,generic,2500,7329,transfer(coarseGeneric.record),.97,0);
    const finerPositive = solve(pool77,parity,positive,2500,7329,transfer(coarsePositive.record),.97,2);
    const finalPositive = solve(pool77,parity,positive,3500,823913,finerPositive.record,.97,0);
    output.push([finerGeneric.certificate,finalPositive.certificate]);
  }
}
for (const parity of [0,1]) writeFileSync(process.argv[2 + parity],JSON.stringify(output[parity],null,2)+'\n');
