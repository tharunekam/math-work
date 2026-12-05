#!/usr/bin/env node
/**
 * Independent numerical replay of the W43 Global checker used in W99's
 * next-prime-11 H2 candidate. No Lean declaration is assumed or produced.
 *
 * Extract the pinned input from a clone of tharunekam/math-work.
 *
 *   git show 363445be3d6ef93175edd533d45a0c2690614eb7:research/math-fleet/workers/w99/next11/residual/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H2.lean > /tmp/w99-H2.lean
 *   node global_h2.mjs /tmp/w99-H2.lean
 *
 * Supply an optional component name, e.g. s21, for a shorter replay. The
 * saved checkpoints below are compared only after generating the arithmetic
 * from the supplied Lean definitions and the component coordinates.
 */
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { deepStrictEqual } from 'node:assert';

function sha256(data) {
  return createHash('sha256').update(data, 'utf8').digest('hex');
}

// Independent BigInt reconstruction of W43's exponent-seven global guard.
// The source file supplies the original composite-witness tables and the
// coordinates and cut list of each W99 H2 component.
const RESIDUE_DENOMINATOR = 348364800n;
const COMPOSITE_PRODUCT =
  3899961020841730776624599553164906938343998394951775472546516237434255768082350405n;
const TWO_256 = 2n ** 256n;
const WINDOW = 16n;

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function product(values) {
  return values.reduce((acc, q) => acc * q, 1n);
}

function modularPower(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent & 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return result;
}

// Both Lean lookup tables use closed if/then/else trees on natural literals.
function readLookup(definition, variable) {
  const source = definition.split(':=')[1];
  const tokens = source.match(/\d+|if|then|else|[()<>]|[kp]/g);
  let index = 0;
  function expect(token) {
    if (tokens[index++] !== token) throw new Error('Unexpected lookup token ' + token);
  }
  function read() {
    const head = tokens[index++];
    if (head === '(') {
      const child = read();
      expect(')');
      return child;
    }
    if (head !== 'if') return BigInt(head);
    expect(variable);
    expect('<');
    const limit = BigInt(tokens[index++]);
    expect('then');
    const left = read();
    expect('else');
    const right = read();
    return [limit, left, right];
  }
  const root = read();
  if (index !== tokens.length) throw new Error('Unconsumed lookup input');
  return (key) => {
    let node = root;
    while (Array.isArray(node)) node = key < node[0] ? node[1] : node[2];
    return node;
  };
}

function readTables(source) {
  const lines = source.split('\n');
  const hint = readLookup(lines.find(line => line.startsWith('def hints ')), 'k');
  const retry = readLookup(lines.find(line => line.startsWith('def retry ')), 'p');
  const entries = [...source.matchAll(/def chunk_(\d+) : List Nat := \[([\d ,\n]*)\]/g)]
    .sort((a, b) => Number(a[1]) - Number(b[1]))
    .flatMap(match => match[2].match(/\d+/g).map(BigInt));
  if (entries.length !== 1155) throw new Error('Expected 1155 residue entries');
  return { hint, retry, entries };
}

function compositeScreen(tables) {
  const cache = new Map();
  return (p) => {
    if (cache.has(p)) return cache.get(p);
    const first = gcd(p, COMPOSITE_PRODUCT);
    const second = first === 1n ? gcd(p, tables.hint(p % 257n)) : first;
    const divisor = second === p ? tables.retry(p) : second;
    const composite = (1n < divisor && divisor < p && p % divisor === 0n) ||
      [2n, 3n, 5n].some(base => base < p && modularPower(base, p - 1n, p) !== 1n);
    cache.set(p, composite);
    return composite;
  };
}

function less(a, b) { return a[0] * b[1] < b[0] * a[1]; }
function multiply(a, b) { return [a[0] * b[0], a[1] * b[1]]; }
function minimum(a, b) { return less(a, b) ? a : b; }
function maximum(a, b) { return less(a, b) ? b : a; }
function pathWeight(q) { return [q + 1n, q - 1n]; }
function threeWeight(q) { return [2n * (q + 1n), 2n * q - 1n]; }
function mersenneWeight(q) { return [3n * (q + 1n), 3n * q - 5n]; }
function bitLength(n) { return n === 0n ? 1 : n.toString(2).length; }
function ascendingUnique(values) {
  return [...new Set(values)].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
}

function makeGuard(tables) {
  const composite = compositeScreen(tables);
  function candidateWeight(q) {
    const residue = q % 1155n;
    const numerator = gcd(residue, 1155n) === 1n ? tables.entries[Number(residue)] : RESIDUE_DENOMINATOR;
    const coefficientWeight = [(q + 1n) * RESIDUE_DENOMINATOR, q * RESIDUE_DENOMINATOR - numerator];
    return minimum(coefficientWeight, q % 3n === 2n ? threeWeight(q) : pathWeight(q));
  }

  function state(x) {
    const open = x.filter(q => q !== 547n && x.every(p => (p + 1n) % q !== 0n));
    const successors = product(x.map(p => p + 1n));
    const support = product(x);
    const seed = x.some(p => p % 3n === 2n && p % 2097152n === 1n);
    let ledger = 0;
    for (let j = 0; j < 8; j++) {
      if (3n ** BigInt(j) * successors % 6561n !== 0n) ledger = j;
    }
    return { x, open, successors, support, seed, ledger };
  }

  function pool(st, low, high) {
    const candidates = [];
    for (let j = 0; j < 8; j++) {
      const three = 3n ** BigInt(j);
      if (three * st.successors % 6561n === 0n) continue;
      let divisors = [1n];
      for (const q of st.open.slice().reverse()) {
        const extra = divisors.map(v => q * v).filter(v => v <= high / three);
        divisors = divisors.concat(extra);
      }
      for (const d of divisors) {
        const w = d * three;
        if (st.seed || three * st.successors % 2187n !== 0n) {
          for (let k = bitLength(low / w); k < bitLength(high / w); k++) {
            candidates.push(2n ** BigInt(k) * w - 1n);
          }
        } else {
          const p = 2n * w - 1n;
          if (p >= low && p < high && p % 3n === 2n && p % 2097152n === 1n) candidates.push(p);
        }
      }
    }
    const live = candidates.filter(p => 2n * 2187n * st.support * p > 2188n * st.successors * (p + 1n) &&
      p !== 3n && !st.x.some(q => q >= low && q === p) && !composite(p));
    if (live.some(p => p < low || p >= high)) throw new Error('Candidate outside its Lean interval');
    return live;
  }

  function mass(st, low, high) {
    const roots = pool(st, low, high);
    const envelope = (values, fallback) => values.reduce((w, p) => maximum(w, candidateWeight(p)), fallback);
    const anchor = st.open.map(q => envelope(roots.filter(p => (p + 1n) % q === 0n), pathWeight(high)));
    const free = roots.filter(p => st.open.every(q => (p + 1n) % q !== 0n));
    const three = envelope(free.filter(p => (p + 1n) % 3n === 0n), threeWeight(high));
    const two = free.filter(p => (p + 1n) % 3n !== 0n);
    const first = two.reduce((q, p) => p < q ? p : q, high);
    const windowBound = [...new Set(two)].reduce((w, p) => multiply(w, candidateWeight(p)), mersenneWeight(high));
    const twoBound = minimum(mersenneWeight(first), windowBound);
    const capacity = BigInt(st.seed ? st.ledger : Math.max(0, st.ledger - 1));
    let value = anchor.reduce(multiply, [(TWO_256 + 1n) * 2188n * st.successors, TWO_256 * 2187n * st.support]);
    value = multiply(value, [three[0] ** capacity, three[1] ** capacity]);
    return multiply(value, twoBound);
  }

  function checked(st, lower) {
    return lower >= 5n && less(mass(st, lower, WINDOW * lower), [2n, 1n]);
  }

  function rough(st, lower) {
    const weights = st.open.map(q => lower > 2n * q - 1n ? lower : 2n * q - 1n)
      .concat(Array(st.ledger).fill(lower));
    const lhs = (TWO_256 + 1n) * 2188n * st.successors * product(weights.map(w => w + 1n)) * (lower + 1n);
    const rhs = 2n * TWO_256 * 2187n * st.support * product(weights.map(w => w - 1n)) * (lower - 3n);
    return lhs < rhs;
  }

  function cutoff(st, lower) {
    const start = lower > 5n ? lower : 5n;
    if (checked(st, start)) return start;
    let high = start;
    for (let count = 0; count < 512 && !rough(st, high); count++) high *= 2n;
    if (high > lower) {
      const gap = high - lower;
      let unit = 2n ** BigInt(Math.max(0, bitLength(gap) - 8));
      if ((gap + unit - 1n) / unit > 255n) unit *= 2n;
      high = lower + (gap + unit - 1n) / unit * unit;
    }
    for (const p of ascendingUnique(pool(st, lower, high))) {
      if (checked(st, p)) return p;
      if (checked(st, p + 1n)) return p + 1n;
    }
    return high;
  }

  return { state, pool, mass, cutoff };
}

function parseComponents(source) {
  const overrideSource = source.slice(source.indexOf('def correctedCut'), source.indexOf('end W99.High', source.indexOf('def correctedCut')));
  const overrides = new Map([...overrideSource.matchAll(/if N == (\d+) && X == (\[[\d, ]+\]) then (\d+) else/g)]
    .map(hit => [JSON.parse(hit[2]).join(',') + ':' + hit[1], BigInt(hit[3])]));
  const holes = new Map([...source.matchAll(/^private def (s\d+|next37)H .*? := (.*)$/gm)]
    .map(hit => [hit[1], [...hit[2].matchAll(/\((\[[\d, ]+\]), (\d+)\)/g)]
      .map(coord => JSON.parse(coord[1]).join(',') + ':' + coord[2])]));
  const parts = [...source.matchAll(/^private theorem (s\d+|next37)T : SevenHighGlobal.sharpCheck \w+ (\d+) (\[[\d, ]+\]) (\d+) /gm)]
    .map(hit => ({
      name: hit[1], fuel: Number(hit[2]), x: JSON.parse(hit[3]).map(BigInt),
      n: BigInt(hit[4]), holes: holes.get(hit[1]),
    }));
  if (overrides.size !== 10 || parts.length !== 117) throw new Error('Unexpected H2 input layout');
  const roots = new Map(parts.map(p => [p.x.join(',') + ':' + p.n, p.name]));
  const links = new Set();
  for (const p of parts) {
    for (const coordinate of p.holes) {
      if (!roots.has(coordinate) || links.has(coordinate)) throw new Error('Missing or reused named component');
      links.add(coordinate);
    }
  }
  const top = [...roots.entries()].filter(([key]) => !links.has(key)).map(([, name]) => name).sort();
  if (links.size !== 115 || top.join(',') !== 'next37,s83') throw new Error('Unexpected component roots');
  return { parts, overrides };
}

function verifyComponent(p, overrides, guard, sha256) {
  const holes = new Set(p.holes), visited = new Set();
  const stack = [[p.x, p.n, 0]];
  let states = 0, leaves = 0, edges = 0, depth = 0, repairs = 0, checksum = 0n;
  const chunkHashes = [];
  let lines = [];
  function append(record) {
    lines.push(JSON.stringify(record) + '\n');
    if (lines.length === 128) {
      chunkHashes.push(sha256(lines.join('')));
      lines = [];
    }
  }
  while (stack.length > 0) {
    const [x, lower, d] = stack.pop();
    const key = x.join(',') + ':' + lower;
    if (holes.has(key)) {
      if (visited.has(key)) throw new Error('Repeated component boundary ' + key);
      visited.add(key);
      append(['boundary', key]);
      continue;
    }
    if (d >= p.fuel) throw new Error('Reached an unlisted cut at ' + key);
    const st = guard.state(x);
    const upper = overrides.has(key) ? overrides.get(key) : guard.cutoff(st, lower);
    if (overrides.has(key)) repairs++;
    const amount = guard.mass(st, upper, WINDOW * upper);
    if (upper < 5n || upper < lower || !less(amount, [2n, 1n])) throw new Error('Rejected arithmetic at ' + key);
    const children = ascendingUnique(guard.pool(st, lower, upper));
    if (lower === upper && children.length) throw new Error('Nonempty terminal interval at ' + key);
    states++;
    if (!children.length) leaves++;
    edges += children.length;
    depth = Math.max(d, depth);
    checksum = ((checksum * 257n + upper) * 257n + BigInt(children.length)) % 2305843009213693951n;
    for (const child of children) checksum = (checksum * 257n + child) % 2305843009213693951n;
    append(['guard', key, upper.toString(), children.map(String), amount[0].toString(), amount[1].toString()]);
    for (let i = children.length - 1; i >= 0; i--) {
      const q = children[i];
      stack.push([[q, ...x], q + 1n, d + 1]);
    }
  }
  if (visited.size !== holes.size || edges !== states + visited.size - 1) throw new Error('Unclosed links ' + p.name);
  if (lines.length) chunkHashes.push(sha256(lines.join('')));
  return {
    name: p.name, side: Number(p.x[p.x.indexOf(31n) - 1]), states, leaves, edges, holes: visited.size,
    maximum_depth: depth, verified_overrides: repairs, stream_checksum_mod_2305843009213693951: checksum.toString(),
    guard_transcript_sha256: sha256(chunkHashes.join('\n') + '\n'),
  };
}

const manifest = {
  "scope": "Exact numerical arithmetic/branch replay for the two 17-absent W99 H2 components",
  "formal_status": "The replay is independent integer computation. It does not elaborate Lean, audit theorem axioms, or supply an official H2 result.",
  "problem": "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H2",
  "candidate_file": "research/math-fleet/workers/w99/next11/residual/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H2.lean",
  "frozen_repository": "tharunekam/math-work",
  "frozen_revision": "205504545a461ff88022a6ca3c59752b70b77549",
  "original_file_sha256": "7e31127bb61ab980c0c8f1057b688ba827f2226a3874553f38945035079a7ecd",
  "restored_file_sha256": "32581712636109be9382fa405cb97ca0b0a38d9473ac77ae6271f7da0bd18d6a",
  "difference": "The second file corrects record indentation in the previously credited 17-present wrapper. The 117 checked arithmetic components and global guard definitions are identical.",
  "attribution": [
    "W43 generated the exponent-seven high-case arithmetic design and the original exhaustive trace, frozen worker commit 95984cf19e2e7654163d313ff5c97a2a0fbfc29e.",
    "The analytical ancestry includes @nocluetoday's PR 52334. The 17-present case is @Saevarl's prior PR 58439. Prior 17-absent subsets were formalized by several authors, including @PastaPastaPasta. This program independently certifies numerical consistency only."
  ],
  "expected": {
    "components": 117,
    "joined_boundaries": 115,
    "reachable_states": 839847,
    "terminal_states": 374851,
    "next37": {
      "reachable_states": 546683,
      "terminal_states": 243030,
      "joined_boundaries": 77,
      "verified_override_nodes": 6
    },
    "next43": {
      "reachable_states": 293164,
      "terminal_states": 131821,
      "joined_boundaries": 38,
      "verified_override_nodes": 0
    }
  },
  "digest_format": "Per component, take ordinary ascending-prime preorder. Write one compact JSON record per visited boundary or guard, with a final LF. Each guard record contains the full X:N coordinate, U, the ordered child labels, and the two exact positive unreduced integers of its abundance. SHA-256 each consecutive group of 128 records (last group may be shorter), then SHA-256 the lowercase hexadecimal chunk hashes joined with LF and terminated with LF.",
  "restored_revision": "363445be3d6ef93175edd533d45a0c2690614eb7",
  "restored_git_blob": "b8e1dd18b5508622f2b5cb37e22d839e63cb4463",
  "first_pinned_git_blob": "ac93afc12e2f3f3b961964872bd08d07d5a59f6f",
  "recorded_utc": "2026-12-05T09:01:05Z",
  "checkpoint_columns": [
    "name",
    "side",
    "states",
    "leaves",
    "edges",
    "holes",
    "maximum_depth",
    "verified_overrides",
    "stream_checksum_mod_2305843009213693951",
    "guard_transcript_sha256"
  ],
  "executions": {
    "first_independent_replay_seconds": 352.593,
    "second_replay_with_sha256_guard_transcripts_seconds": 691.317,
    "checked_integers": "Every full-state rational comparison uses exact BigInt multiplication and a positive denominator. The second pass saves a digest over the component's full numeric trace."
  }
};
const checkpoints = [
  ["s121",43,8223,4072,8222,0,25,0,"1175974161465058134","8227bab35975f61d584c05c49ac444802777a5b3cd959569ca9cab61623cccdb"],
  ["s120",43,6194,2884,6193,0,21,0,"2110126375491029490","eb87fce9d75cf701bdd19ffd35daed8f174e48210966303d27eba1d7f1e012da"],
  ["s119",43,5274,2295,5274,1,25,0,"869796657433001891","c8798fe5a60a28d5f617e472901884c19d65bb28c573bd25ebf08e48b06f697f"],
  ["s118",43,5688,2526,5687,0,21,0,"1609784395785005292","1e2e841897eb3a768c80850dbd73c4be3ace7881b65daf18cc8ddd7c8a01e1bc"],
  ["s117",43,8408,3831,8408,1,24,0,"1541364234605509012","4e2247723f7f4060e80c189724b4b0de842f841083358f0aef9e98bd0cca88ce"],
  ["s116",43,8853,3900,8853,1,24,0,"529055300972894353","85d24a677e87c3e0671b259923947a3fc9a7af87d9c9693eb630d316894b5b2d"],
  ["s115",43,7735,3472,7737,3,30,0,"2240255803752628828","9365c4d044c6eb72a8f7dcedf433004028b323a863c59d09b9d650e895e4f103"],
  ["s114",43,8889,4055,8888,0,24,0,"1744357827928476730","658b65da7ba6651aa01ec3e34efb4b515c2385f2b3a34fb84e2762824282bb4a"],
  ["s113",43,7803,3429,7802,0,23,0,"1307069419279817454","941584159ec66ff773321f26205a3d0ab0dc039206048eb6854752c2579dd06a"],
  ["s112",43,8098,3856,8099,2,25,0,"639663195092354648","4f7ec436487c2b32531e505322735c0de5ac3d61cc313e3c291ba13f792e548d"],
  ["s111",43,6155,2980,6155,1,20,0,"2241196927801540194","9bc0936e887de496fee063e1a316c3b9264688d8ec5f99418fa127d86586d7b2"],
  ["s110",43,7009,3328,7008,0,21,0,"413189899862397448","6e76ec0bf64d5b89ba0ca0d71ebfab52962c8c65575f35d4c3bfbf49e5093519"],
  ["s109",43,6490,2777,6490,1,25,0,"2222271784697518063","d5ea5b59043a2a0582adc248fda2c4573891771dc862a25f5fa4c3a34eb5e59d"],
  ["s108",43,9894,4526,9893,0,24,0,"1521076864533401909","c64d5158a7ca8fa8262b99698fe5c88bead97b99a0741a389129ea203b02fde6"],
  ["s107",43,9132,4108,9133,2,26,0,"1885205633009502409","ecc12423718ca101139de37ace0ed0ce55aaafc2460f6f1ad7b8dc2a7fe1bc39"],
  ["s106",43,8976,3908,8978,3,31,0,"450948582317853551","fe818102924f85f9f648b4896e1d4fec76b18eb81477899b21c56784557aa7c0"],
  ["s105",43,5878,2789,5877,0,22,0,"1043285306640616906","0b3854b3f1f825d07020aea424dac19cdbbcaa4aab5e6b38719d90e523b5fda1"],
  ["s104",43,9197,4199,9196,0,26,0,"1014808468802552568","6d76f1e4cb106a10a7108499b8dcd5f59c7e7bf349e16573a9236e7ba274dfa9"],
  ["s103",43,9288,3941,9289,2,25,0,"248538212526739895","df412eb43b71649b739566dcd14f07060a99ef4e37c3fe2c9d848bb699015924"],
  ["s102",43,8424,3800,8423,0,23,0,"2021374237815938795","1fbdd229dd10118fb527373b4a3b278dfafaaa0e23e327dca73dee5172e5c96c"],
  ["s101",43,7322,3103,7322,1,27,0,"568114908845207056","5d7bdba1bf7ec8b37d2eaed405764f211458cbc4b6f52a94516fa8c2d305f2a1"],
  ["s100",43,8738,3985,8737,0,21,0,"516389866266960162","74a00c6820f0379e456a34fe8cf54a34cc252859130ac779bfd5d306c98d5dbc"],
  ["s99",43,6143,2632,6143,1,24,0,"2215794372224488117","d022fb222cba6e9c3905f0ad39c93204e88596328d943b9a1d461642a3c99a88"],
  ["s98",43,7789,3515,7788,0,23,0,"651149391454561046","f0a4682d3c817eba693a7d1e2b52ef46aa96b16bdab75b5f53b338ab14b2cf59"],
  ["s97",43,9052,4216,9051,0,25,0,"929226012961122643","251928fb9301c6b298e5b30c3937ccd836b47c091c407642303b8a11b50b865f"],
  ["s96",43,7066,3301,7066,1,17,0,"1185337527653255924","86c8f8b1125ad43ae836bdca4b2ccb00f6f1be92405c64e381d8a416a27b566e"],
  ["s95",43,5579,2588,5578,0,23,0,"1875449868144022910","0ae1c544eeb343678129492ca4965c99b65721fd7175224493b2cf706f2b2a86"],
  ["s94",43,6851,3308,6852,2,21,0,"116391172590106377","c62ff43b475858fb907dd450c5a1fa919d7f2d51041d33fa8f728d361eca20df"],
  ["s93",43,4227,1779,4226,0,24,0,"1723037986371819266","9b63b58465591af5e7840c870215a17e43230218c4ad3fd8fa217fbaad3d0a48"],
  ["s92",43,8114,3615,8114,1,21,0,"910473141023122299","07bdb04a7158064959eec4906cefd265f3a09a58c55753e07bfef9d73d4f2b09"],
  ["s91",43,9431,4307,9430,0,23,0,"25186978256970996","da8b2dc7dd94d1305c7906d6b41ef4a653d9a66c5bfbd81244ce09b6e2f91698"],
  ["s90",43,8279,3701,8280,2,21,0,"1526688470769838102","4482c41b130d36ce75654bd9496923e9c813b4a2aa772d1a3844d9ba3b88e53f"],
  ["s89",43,6096,2680,6095,0,23,0,"416542456296012033","62478d109ece34fd59e6cc8871fabecb0e0a5e85178373cad72a5f53101ec76c"],
  ["s88",43,7084,3226,7085,2,21,0,"2083008518739980887","cbbcf7251f8e2893e11099b30c810682624efbfca4c83f133eb4651c9ce3ab99"],
  ["s87",43,3430,1506,3432,3,20,0,"520674876262969510","d652cf2452f8db3026f4084f585d9b10230ede7b7113ac9cd4126797c325912c"],
  ["s86",43,7101,2983,7100,0,25,0,"1241572862844763186","ee5f8d1e34368fa6d0a54a68392fbd0a8622138618116096a79d21b96fa66729"],
  ["s85",43,7794,3440,7796,3,24,0,"748602752728405662","a260e960b059eaf013b3812f0a6f7e5896c11692898704281b27b4e39caf60fa"],
  ["s84",43,7716,3193,7717,2,26,0,"1346642931088413927","16635a981550c210ed79bbda85e7a1e1c13fa3049871524ee628dd63b1bbd61b"],
  ["s83",43,9744,4067,9746,3,33,0,"1757217470178951634","d5837dcc8bac30223b284df17d41631a559970111f48d7ccae529deb69203053"],
  ["s82",37,6126,2865,6125,0,24,1,"1996710342980974977","cceee4144af8b87d158982b568a8ca8c9ffca68b4a3e89ddd4956b915308f6e2"],
  ["s81",37,6203,2742,6203,1,31,0,"1123023794749043362","e2ef331a756426370f7d046f72fb60903c22ffd8c2583119d9522b17f8ff4ac4"],
  ["s80",37,9087,4133,9086,0,25,0,"2131917862993019769","7e4f854e8d37bc0bd3d52a5418a5834a4a1b37c0c248bf876c31d69ebd926166"],
  ["s79",37,7240,3518,7240,1,25,0,"95567505492444493","c669f302b81b32aab4469c4ff49b7f5dc548040373756f2d9860d2d8342b15b7"],
  ["s78",37,6311,2610,6312,2,28,0,"966731551097909967","4e83f4a5ec98d6c8dcb6b9284f35a29427f78ec330594ee2e7fd02bcc798d918"],
  ["s77",37,8096,3604,8095,0,24,0,"1109997574104171818","7c445c1adf7071dde782474299d8c7ea3adf15a55881c06c9048f28aeda2dbb3"],
  ["s76",37,7167,3238,7166,0,25,0,"289641910843814010","40ed2114d43c6981b97a996e47c9e5fff859dc05ad39781a2b904ac7c9a1455a"],
  ["s75",37,8774,4359,8773,0,22,0,"826931746434639408","de88e4742054e47e051faec32ca83a38445173769e612263d27bee08a8e42734"],
  ["s74",37,7988,3781,7989,2,23,0,"1060019778057411541","7c66866f4656bdcea46c48ba13b63f898f0af6a12bdfa0d6539f055a4e1996f5"],
  ["s73",37,9594,4263,9594,1,26,0,"2255391569349122363","67ac13d9cd3bd210c3d7509947b570b539f9a80678c7353ee5e731c1196ced64"],
  ["s72",37,4249,1867,4248,0,21,0,"55091896162664276","1d330be92495a218a677743d774edba51b5d3fa869d4f0efe76602c7a0866665"],
  ["s71",37,8403,3804,8405,3,22,0,"1855995064185336225","0529bf62a38c9870869696965cc719b1b3a29f8fbc1a4d6a9a117a9483007602"],
  ["s70",37,5779,2517,5779,1,25,0,"438765500846839839","2da75d205f70b89dcd34ba131b32c55809130dca33be5075f7c409cf1670a290"],
  ["s69",37,9226,3747,9225,0,31,0,"807473148709660327","4f7fcc39f5d002c2132ebc9f855d0709e24fbaccc4f8fe056c174d0460b74837"],
  ["s68",37,8369,3558,8368,0,28,1,"1783732997637263399","c29d68f2f6329f77974bf64b1dbaf5856218663eddd42f00b80d1cc8ca9a6216"],
  ["s67",37,5140,2333,5139,0,20,0,"2081645822864444545","3a85882c1100767c61191a33e11172942c8d31286d31dc7eed030b187bf60ee9"],
  ["s66",37,6127,2839,6127,1,21,0,"1294035988891625626","07592c8e4f6ebc92bdc6433205ae84378f32d8cf221c763a50c4fadbf5984557"],
  ["s65",37,9543,3956,9542,0,29,0,"1585262357157864352","bfdc00dd4c244e461b2aa15b5c6373a78d499cfb3ad476d0e6e98aae76910182"],
  ["s64",37,9728,4238,9727,0,24,0,"702762162532378411","699982c6e2f3ac127ae057e3e98192d02fdeeb8561bad6049a00f857d1d6ca64"],
  ["s63",37,9242,3903,9242,1,27,0,"1544628387006909582","be04ad7db18b91685156514e0e4cd159ccc3bd57287a9fb29bff66691c1b68e3"],
  ["s62",37,5708,2376,5707,0,27,0,"686202728079125871","8083daa71ede5166b73e06ae5dc553d2f6d234f4d4baacb68f4542c06a4350be"],
  ["s61",37,9782,4397,9783,2,24,0,"433378501345683304","42d7290f8306af956f147f6f78cc65ff939ff6a7b862343dc3000da5fa9da8f1"],
  ["s60",37,8250,3546,8251,2,28,0,"1998868450304678246","7fecb43c227be656ec8e6876dea02fc4c0ab31b5aed6435ec8b204b0ba0d4aec"],
  ["s59",37,9287,4257,9286,0,27,0,"2285653298805457379","cda5ed47074e8d8bf0bd7287b98064dde3640e89a60a7e11c7107f1489a7e6a4"],
  ["s58",37,6475,2861,6474,0,22,0,"506262864292559218","8024414c79f2c706675a7e688bb0b2f52fe14699d898f999948ba36dd2ba1614"],
  ["s57",37,7898,3460,7898,1,23,2,"628208264888024725","286e31cf826fd743e1c5d859128e6f8a4b25f1f3977a758c9739126ef1ab2b97"],
  ["s56",37,9215,3691,9214,0,27,1,"781169721727605778","5259f0e84a52805a1df08f7222b8544fc03ed50ae97a25be8260f00c0b205085"],
  ["s55",37,3766,1794,3765,0,17,0,"1171221325372033238","56849c86aca8643b77336e0bede52865813bf4d08c2a94e9d38644b63579d215"],
  ["s54",37,6570,3139,6569,0,17,0,"1934771721811198438","1968c3ed462738778c2ef50a3290cc7da83187eb2eef6de8393bf2882ee2ff6d"],
  ["s53",37,7308,3318,7309,2,21,0,"1086606976395920699","9260826a20d37658d791b9a0e228a31b5e8d3f4999986f9704f2eb6d182cc2cf"],
  ["s52",37,6309,2850,6308,0,22,0,"835513985765822462","b2b7b5a4a9f5a342d5de9b065e55bc810c8bd0d234008f30338ffaf7af78ad3d"],
  ["s51",37,9071,4299,9070,0,19,0,"774101533505658330","a64b872fa4ae7f77c23843f1152d6a04ea4d838897ac49df2e253f4bb76494c5"],
  ["s50",37,5050,2377,5051,2,18,0,"501257099725129283","8711729e4254172a2dedd8baa5ac0a41819b5752b12fa800906fe0be5722f4b0"],
  ["s49",37,5690,2655,5689,0,19,0,"2069424431533785298","c882dd677e1bd308431d30fbbd1d3e0d56a9428e211e32596d8403e9d99f6c2e"],
  ["s48",37,5409,2476,5408,0,22,0,"541354803952768732","c85967bb12319b2091b866aed2175655335be33390a22ee720cbd79a2ab7b4b4"],
  ["s47",37,6071,3319,6070,0,14,0,"1510284603195705472","b285e6bbc6fed0af529ed855c8d9b9a28943799e62932360fa2690aa491f7dc1"],
  ["s46",37,8987,4239,8987,1,18,0,"779151142303107976","f0bb00f83422c8f18328d8e8e3a58a0ae4089310c345242df18d6be314a288f4"],
  ["s45",37,7636,3553,7636,1,22,0,"784041663595807474","7e7752040958305d0fce58ee5189aaa9b92b47a09a2dd6ded7a1c9f1afd0c6aa"],
  ["s44",37,9608,4651,9607,0,17,0,"1101266419913756741","df0c4fd4aee6aa367b5cb79b71f1aae0513da6ca63b4768f9f514bc757ced264"],
  ["s43",37,5322,2511,5321,0,18,0,"2055361785362853810","1b7ccebfacd8103d5db47f18f940c00cbb69ec48ce3b0aa9d62635c280c50450"],
  ["s42",37,6537,3101,6539,3,17,0,"1642188650368998457","fea3137fd6cc088c0685eb4feade89fade4ef219c8a57442c3ade63a31215a4b"],
  ["s41",37,6717,3345,6717,1,18,0,"2237998962171787603","dd584ec86d7e205d383c321da8dc82d0e931c89f8f8abc46a6928deb591e9d14"],
  ["s40",37,5271,2131,5275,5,22,0,"2113787595214668909","00ae892446137986494101cbca705faefe13144263ab75e8bf6d88e164965806"],
  ["s39",37,6921,3208,6920,0,17,0,"587115181055765128","1e2da4f4fd25f1f1db6457a3cc2d3e1bbee16aeed585482029843ac72daf363c"],
  ["s38",37,6231,2817,6232,2,18,1,"1796177833923563034","26c24861c49ebe4646e2150a03d2e0de7e1025c52b9ccc201aec3315ada8f1fa"],
  ["s37",37,9528,4113,9532,5,31,0,"211748629043797026","3ea307921c750f186c086eef5c4c60f4a199ffe47c80f30d9acad10d8d2f2182"],
  ["s36",37,8733,3788,8732,0,30,0,"68257293415158309","870c935ba6d4d69518f885c526f3523025e72acafc8c865118bebffd1768685d"],
  ["s35",37,4901,2016,4900,0,28,0,"1129943900559172400","702aff055388f94fae4b4bb3dbaf8547047bb4c59b87869a53141677c8b0755c"],
  ["s34",37,5938,2684,5937,0,24,0,"562198295874794758","5c624f1c151e908ece3f026254bd82fe0e48e01c03902b8697ad65691a8c58b3"],
  ["s33",37,5380,2162,5382,3,32,0,"1593332608298176868","b9e4b4e6b69a3c14f425a402a02c45c416cd1395b9b9df45358403ab9e1c00ef"],
  ["s32",37,8228,3468,8227,0,23,0,"1358163597718459778","a597c028e0656d35c59c33a8c8a3cd4623993475b2d033d6e3e082996ac3ef7c"],
  ["s31",37,6089,2576,6089,1,26,0,"413813866563724386","d040647b4e53200c2ce5705f85fd1104b5f17bb8a78c335bc98e369e333adb0d"],
  ["s30",37,5501,2320,5500,0,23,0,"478180540086800148","395ce7ba586233331cca42e6ff1fa802eec4f823738b7d8642ef0c2127f99f2c"],
  ["s29",37,7590,3095,7592,3,29,0,"1721297179456286457","024c86f6d66b35d3d68d5c91d3a7dd2b130c9381dbdfbf36348cd2aed51877af"],
  ["s28",37,5037,2084,5036,0,24,0,"2017130724454466645","6991525116a8f1ff7acf6b058baffa3780dd473c8df1a54d04ec94a5aeacc33f"],
  ["s27",37,7525,3092,7525,1,27,0,"177670483338687014","0e5f2113053163cdeddd35e375ea5b495d5039b761982675f0b5902e0eef81ea"],
  ["s26",37,4728,1943,4728,1,21,0,"1143114732043860771","bd0ddbea003253384398241d4ca6f9bfb008f62db86734cebbf9d7df278e2f69"],
  ["s25",37,6206,2484,6206,1,24,0,"617222358980824934","b80eefb0bc1cfca23cec5060500f14799997f9ec6b003ef368ff14c6beb5d3f6"],
  ["s24",37,9805,4363,9804,0,23,0,"1686134906849681636","086269522519aefb4677fb64f0c0016a5119b547a0fc3bb3fe7e495e28dcd272"],
  ["s23",37,9788,4171,9790,3,28,0,"391441626601869689","c4d7cdbe250d38a9db423851784cd315912a99f085c57e23ff1e8d06c7ed1772"],
  ["s22",37,3501,1513,3500,0,25,0,"413722019479587869","1e889941777e2bc271f5afaba5913de06096324b72e45169866d84b08c4fef71"],
  ["s21",37,2981,1224,2980,0,24,0,"1248361099694482061","7274ff77b3c2a91a2bf14412e09bc619251423531a4d6e76d58bf91f35b11711"],
  ["s20",37,7116,2931,7115,0,27,0,"2139994708816684200","6518cd5272aa81827f022a2eda8a8391474bfb13dbee2fde2cd3dd0a3dda4c4c"],
  ["s19",37,7991,3712,7990,0,25,0,"2063930021194273758","a6b2161ec03589f9985c63de2102a7a87771503ffcdc0cf62f7466aae4df8c62"],
  ["s18",37,9017,3826,9016,0,26,0,"1652150245255936549","9c17266952a406c2654bb6694df407898f737db5aaaa27d49ff099ed378f3fbd"],
  ["s17",37,6773,3505,6772,0,17,0,"2063646010423029462","9697de33a5f3c5e942bf48c14e6db28a3120e5313aa495df712e603e43e16aae"],
  ["s16",37,9844,4417,9844,1,21,0,"493961892206544906","2458133b0bb1b93bdb957ff6d3209be823898efbc6882b3e46e9afc49848a17c"],
  ["s15",37,4655,1922,4657,3,21,0,"871929856525871477","8bb879325c8d7efb8a2c9fb38dc6cd5a66d39c345542bec77bee826480678ba2"],
  ["s14",37,6916,3210,6915,0,26,0,"1139319287370032149","2a38d4c75dda4f2b72f24798ea5bc8533bc3191bf154c83995fd154dfe767bd1"],
  ["s13",37,3976,1658,3975,0,21,0,"445622719542951668","7f8711ae636c75f3714db8bb9ddeddc5f14710fbd8882f5b4c89f5f5362962ea"],
  ["s12",37,7471,3289,7476,6,22,0,"1904936739180556944","a8aa946d86d7abbf887d40958785bfc6a6f2c2d5950932c835bb2f86d56a00f1"],
  ["s11",37,3379,1452,3378,0,21,0,"1775255585021657889","5d87fbbe3c051a2b978f36623f727c19fe376e8249635479eabb94e0c023e842"],
  ["s10",37,7056,3092,7055,0,21,0,"1304596043640800010","ca5c550c19f379144f69667c216faa509f4ef125b88c373148c3012f61f15d6b"],
  ["s9",37,4612,1960,4612,1,22,0,"1883751115185522599","476cc579bf9bbd00fab4fa4d5a67bdb29b1bf12f60b739e9d6b02536fa762315"],
  ["s8",37,4235,1899,4234,0,19,0,"487497206678163226","2320f1ae5a83054e436c2bcf8e53e1b72e1ae12588447900b94a27e058e94b51"],
  ["s7",37,9622,4192,9622,1,20,0,"1929530681900917164","e3d451b931f4666987b81994917264d34c0e9bfc55bb24006740a1bf1c5fff66"],
  ["s6",37,9200,4138,9203,4,24,0,"1000116592571092278","7b5d65268092beaa5e496b1889292031675ad1b93a9b20116011d15d249b51e9"],
  ["next37",37,5880,2485,5887,8,31,0,"1263106188178129711","82cf57bd7c2ef6adfa2f38dea40e1f15e23d32a1710dfd62f35e58b90b4ced1b"]
];

const sourceFile = process.argv[2];
if (!sourceFile) throw new Error('Pass the path to the pinned canonical H2 Lean file');
const source = readFileSync(sourceFile, 'utf8');
const sourceHash = sha256(source);
if (![manifest.original_file_sha256, manifest.restored_file_sha256].includes(sourceHash)) {
  throw new Error('Input SHA256 does not match either recorded source');
}
const { parts, overrides } = parseComponents(source);
const guard = makeGuard(readTables(source));
const requestedPart = process.argv[3];
const selected = requestedPart ? parts.filter(p => p.name === requestedPart) : parts;
if (!selected.length) throw new Error('No matching component');
const expected = new Map(checkpoints.map(row => [row[0], row]));
let states = 0, leaves = 0, links = 0;
for (const part of selected) {
  const v = verifyComponent(part, overrides, guard, sha256);
  const row = [v.name,v.side,v.states,v.leaves,v.edges,v.holes,v.maximum_depth,v.verified_overrides,
    v.stream_checksum_mod_2305843009213693951,v.guard_transcript_sha256];
  deepStrictEqual(row, expected.get(part.name));
  states += v.states; leaves += v.leaves; links += v.holes;
}
if (!requestedPart) {
  deepStrictEqual([selected.length, states, leaves, links], [117, 839847, 374851, 115]);
}
console.log(JSON.stringify({
  verified: 'exact integer arithmetic and ordered branch coverage',
  input_sha256: sourceHash, components: selected.length, states, leaves, joined_boundaries: links,
  checkpoint_table_sha256: sha256(JSON.stringify(checkpoints) + '\n'),
  kernel_verdict: null,
}, null, 2));
