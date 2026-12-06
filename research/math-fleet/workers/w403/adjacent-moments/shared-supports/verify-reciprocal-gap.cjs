function integerSqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) >> 1n;
    if (y >= x) return x;
    x = y;
  }
}

function restoringSqrtTwo(bits) {
  let root = 1n, remainder = 1n;
  for (let i = 0; i < bits; i++) {
    root *= 2n;
    remainder *= 4n;
    const increment = 2n * root + 1n;
    if (remainder >= increment) {
      remainder -= increment;
      root++;
    }
  }
  return root;
}

function checkLowBlock(h, mode) {
  const jStop = 485 + 18 * h;
  const precision = Math.floor(jStop / 2) + h + 2;
  const radicand = 1n << BigInt(2 * precision + 1);
  const root = mode === 'newton' ? integerSqrt(radicand) : restoringSqrtTwo(precision);
  if (!(root * root <= radicand && (root + 1n) ** 2n > radicand)) throw Error('inexact root');
  const dyadic = 1n << BigInt(h), scale = dyadic ** 2n;
  const counts = { odd_exponents: 0, odd_orders: 0, excluded_rows: 0, survivors: [] };
  for (let j = 2003; j < jStop; j += 2) {
    counts.odd_exponents++;
    const m = (j - 1) / 2;
    const p = (root >> BigInt(precision - m)) - 1n;
    if (p % 2n === 0n) continue;
    counts.odd_orders++;
    const centre = (2n * p + 3n) * dyadic;
    const low = centre - dyadic / 2n - 1n, high = centre + dyadic / 2n + 1n;
    const clamp = x => x < low ? low : (x > high ? high : x);
    const exp = j + 2*h + 2, q = 1n << BigInt(exp);
    let survivor;
    if (mode === 'newton') {
      const below = root >> BigInt(precision - m - h - 1);
      const candidates = new Set([clamp(below), clamp(below + 1n)]);
      for (const x of candidates) {
        const d = x*x - q;
        if (-14n*scale < d && d < 36n*scale) survivor = true;
      }
    } else {
      // Determine the full integer interval for q−8·4^h < X² < q+31·4^h.
      // Values outside [low,high] cannot come from an admissible signed prefix.
      const base = root >> BigInt(precision - m - h - 1);
      if (low*low >= q + 36n*scale || high*high <= q - 14n*scale) {
        survivor = false;
      } else {
        // Locate the first admissible square above the strict lower endpoint.
        let left = low > base - (100n*scale / base + 2n) ? low : base - (100n*scale / base + 2n);
        let right = high < base + (100n*scale / base + 2n) ? high : base + (100n*scale / base + 2n);
        if (left > low && left*left > q - 14n*scale) throw Error('lower search bound');
        if (right < high && right*right < q + 36n*scale) throw Error('upper search bound');
        if (left <= right) {
          while (left < right) {
            const mid = (left + right) >> 1n;
            if (mid*mid > q - 14n*scale) right = mid;
            else left = mid+1n;
          }
          survivor = q-14n*scale < left*left && left*left < q+36n*scale;
        }
      }
    }
    if (survivor) counts.survivors.push(j);
    else counts.excluded_rows++;
  }
  return { prefix_limit: h, first_j: 2003, j_upper_exclusive: jStop, ...counts };
}

const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const vm = require('node:vm');
function loadPinned(name, expectedSHA, start, end, entry) {
  const file = path.join(__dirname, '..', 'sparse-cardinalities', name);
  const data = fs.readFileSync(file);
  if (crypto.createHash('sha256').update(data).digest('hex') !== expectedSHA) {
    throw Error('unexpected source ' + name);
  }
  const text = data.toString('utf8');
  const a = text.indexOf(start), b = text.indexOf(end, a);
  if (a < 0 || b <= a || text.indexOf(start,a+1) >= 0) throw Error('verification entry '+name);
  return vm.runInNewContext(text.slice(a,b) + '\n' + entry, {}, {filename:name});
}

function verifier() {
  const h = 2048;
  const grid = checkLowBlock(h, 'newton');
  const independent = checkLowBlock(h, 'restoring');
  if (JSON.stringify(grid) !== JSON.stringify(independent)) throw Error('square interval disagreement');
  const sweep = loadPinned('sparse-cardinality.js','17c6671f9976acc7345ab722433e8d7e1fcaee9fe1c53b53810e53e9d153f04c',
    'function isqrt', '\nconst result=', 'sweep');
  const bounded = loadPinned('sparse-bounded.js','975ba10e4683af0c2cc4422136dac51dbd4346337f2784a75659cb57c7ecb019',
    'function isqrt','const root=__dirname','check');
  const block = loadPinned('sparse-block.js','fd21e43f64d47c11ea49d2b90bc1e28eb1e5456b666af6421e86a74d618f541d',
    'function isqrt','module.exports','check');
  const first = grid.survivors.map(J => {
    const j = (J-1)/2;
    return sweep(j,j,5n,1500,120);
  });
  const directed = first.flatMap(r => r.runs);
  const pending = directed.filter(r => r.unresolved || r.hits || r.zero_prefixes);
  const second = pending.map(r => bounded(r.j,r.ord,r.R,12000,420));
  const third = second.filter(r=>r.open || r.zero_residue).map(r=>block(r.j,r.ord,r.R,14000,1250));
  const fourth = third.filter(r=>r.open || r.zero_residue).map(r=>block(r.j,r.ord,r.R,60000,3150));
  const finalOpen = fourth.filter(r=>r.open || r.zero_residue);
  if (finalOpen.length) throw Error('unresolved rows: '+JSON.stringify(finalOpen));
  return { precision:h, bound:'p*dist(D,2^-2048 Z)>3',
    unrestricted_order_bound:'p <= 6*2^2048', strict_norm_coefficients:[-14,36],
    prior_quadratic_limit:'2^1001',
    grid, first, second, third, fourth,
    summary:{directions:directed.length, first_nodes:directed.reduce((a,r)=>a+r.nodes,0),
    second_nodes:second.reduce((a,r)=>a+r.nodes,0),
    third_nodes:third.reduce((a,r)=>a+r.nodes,0), fourth_nodes:fourth.reduce((a,r)=>a+r.nodes,0),
    final_open:0} };
}
if (require.main === module) {
  const ledger = verifier();
  if (process.argv[2]) {
    const expected = JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
    if (JSON.stringify(expected) !== JSON.stringify(ledger)) throw Error('ledger mismatch');
    process.stdout.write(JSON.stringify(ledger.summary,null,2)+'\n');
  } else process.stdout.write(JSON.stringify(ledger,null,2)+'\n');
}
