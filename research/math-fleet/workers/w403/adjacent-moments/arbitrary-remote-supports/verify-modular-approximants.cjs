'use strict';

function requireTrue(ok, message) {
  if (!ok) throw new Error(message);
}

function powMod(base, exponent, modulus) {
  let power = base % modulus;
  let result = 1n % modulus;
  for (let i = exponent; i > 0n; i >>= 1n) {
    if (i & 1n) result = result * power % modulus;
    power = power * power % modulus;
  }
  return result;
}

function orderOfTwo(m) {
  if (m === 1n) return 1;
  let n = 1, power = 2n % m;
  while (power !== 1n) {
    n++;
    power = (2n * power) % m;
  }
  return n;
}

// Build the ordinary masks at increasing grades. The rows are elementary
// symmetric polynomials, separately indexed by subset size and total grade.
function construct(P, H) {
  const modulus = 1n << BigInt(H), mask = modulus - 1n;
  const degree = P.length - 1, limit = (2 * H - 1) * degree;
  const factorial = [1n];
  while (factorial.at(-1) !== 0n) {
    factorial.push(factorial.at(-1) * BigInt(factorial.length) & mask);
  }
  factorial.pop();
  const rows = factorial.map(() => Array(limit + 1).fill(0n));
  rows[0][0] = 1n;
  const marks = [];
  for (let j = 1; j <= limit; j++) {
    let old = 0n;
    for (let q = 1; q < rows.length; q++) old += factorial[q] * rows[q][j];
    const bits = ((P[j] || 0n) - old) & mask;
    for (let e = 0; e < H; e++) {
      if (!(bits & (1n << BigInt(e)))) continue;
      requireTrue(2 * e * degree >= j - degree, 'valuation induction');
      marks.push([j,e]);
      for (let q = rows.length - 1; q >= 1; q--) {
        for (let g = j; g <= limit; g++) {
          rows[q][g] = (rows[q][g] + (rows[q-1][g-j] << BigInt(e))) & mask;
        }
      }
    }
  }
  return marks;
}

function addGroup(groups, speed, residue, count = 1n) {
  if (!count) return;
  const key = speed + '/' + residue;
  const old = groups.get(key);
  if (old) old.count += count;
  else groups.set(key, {speed, residue, count});
}

// Verify the entire polynomial using binomial expansion of equal-residue
// groups. Terms of still larger subset size have (d)_q divisible by N.
function moments(groups, d, N) {
  const multipliers = [1n];
  while (multipliers.at(-1) !== 0n) {
    multipliers.push(multipliers.at(-1) * BigInt(d + multipliers.length - 1) % N);
  }
  multipliers.pop();
  const Q = multipliers.length - 1;
  const rows = Array.from({length: Q + 1}, () => new Map());
  rows[0].set(0,1n);
  for (const {speed, residue, count} of groups.values()) {
    if (residue === 0n) continue;
    let choose = 1n, power = 1n;
    const terms = [];
    for (let i = 1; i <= Q && BigInt(i) <= count; i++) {
      choose = choose * (count - BigInt(i-1)) / BigInt(i);
      power = power * residue % N;
      const value = choose % N * power % N;
      if (value) terms.push([i,value]);
    }
    for (let q = Q; q >= 1; q--) {
      for (const [i,value] of terms) {
        if (i > q) break;
        for (const [g,old] of rows[q-i]) {
          const target = g + i*speed;
          rows[q].set(target, ((rows[q].get(target) || 0n) + old*value) % N);
        }
      }
    }
  }
  const sums = new Map();
  for (let q = 0; q <= Q; q++) {
    for (const [g,x] of rows[q]) sums.set(g, ((sums.get(g)||0n)+multipliers[q]*x)%N);
  }
  return sums;
}

function checkTarget(P,H) {
  const N = 1n << BigInt(H);
  const groups = new Map(), marks = construct(P,H);
  for (const [v,e] of marks) addGroup(groups,v,1n<<BigInt(e));
  const sums = moments(groups,1,N);
  const top = marks.reduce((s,[v]) => s+v,0);
  for (let i = 0; i <= Math.max(top,P.length-1); i++)
    requireTrue((sums.get(i)||0n) === ((P[i]||0n)%N+N)%N,'target coefficient '+i);
  return {marks:marks.length,top};
}

function checkCRT(H, mSmall) {
  const m = BigInt(mSmall), order = orderOfTwo(m);
  const N = (1n << BigInt(H)) * m;
  const S = construct([1n,3n],H);
  const T = [[1,0],[1,H],[1,H+1]];
  let A = 2 * order;
  const need = 4 * (Math.max(S.length,T.length) + 3);
  while (((1n<<BigInt(A))-1n)/m < BigInt(need)) A += 2*order;
  const classes = ((1n<<BigInt(A))-1n)/m;
  requireTrue(classes*m === (1n<<BigInt(A))-1n, 'cardinality');
  // One invisible mark at speed 3 and one for equalizing total speed.
  const side = marks => {
    const list = marks.map(([v,e]) => ({v,e,c:1n}));
    const e = Math.ceil((H+2)/order)*order;
    list.push({v:3,e,c:1n},{v:1,e,c:1n});
    list.push({v:1,e,c:classes-BigInt(marks.length+2)});
    return list;
  };
  const s = side(S), t = side(T);
  const total = a => a.reduce((n,x) => n + BigInt(x.v)*x.c,0n);
  const difference = total(s) - total(t);
  if (difference > 0n) t[T.length+1].v += Number(difference);
  if (difference < 0n) s[S.length+1].v += Number(-difference);
  requireTrue(total(s) === total(t), 'leading degree');
  const group = list => {
    const groups = new Map();
    for (const {v,e,c} of list) {
      const old = powMod(2n,BigInt(e),N);
      const high = e + Math.max(1,Math.ceil((H-e)/order))*order;
      addGroup(groups,v,old,c);
      addGroup(groups,v,powMod(2n,BigInt(high),N),(m-1n)*c);
    }
    return groups;
  };
  const ordinary = moments(group(s),1,N), exceptional = moments(group(t),3,N);
  const grades = new Set([...ordinary.keys(), ...exceptional.keys()]);
  for (const g of grades)
    requireTrue((ordinary.get(g)||0n) === (exceptional.get(g)||0n),'CRT coefficient');
  for (const a of [s,t]) {
    const low = a.reduce((n,x) => n+(x.v===1?x.c:0n),0n);
    requireTrue(4n*low >= 3n*classes,'least-speed majority');
  }
  return {H,m:mSmall,A,supportedGrades:grades.size,ordinaryTemplateMarks:S.length};
}

function replay() {
  let targets = 0, marks = 0, coefficients = 0;
  for (let H = 1; H <= 32; H++) {
    for (const P of [[1n,3n],[1n,-5n,7n],[1n,8n,0n,-9n]]) {
      const result = checkTarget(P,H);
      targets++; marks += result.marks; coefficients += result.top + 1;
    }
  }
  const crt = [];
  for (const H of [1,2,4,8,12,16])
    for (const m of [1,3,5,7,9,11,13,15,21,25]) crt.push(checkCRT(H,m));
  return {targets,ordinaryMarks:marks,wholePolynomialCoefficients:coefficients,
    mixedModulusChecks:crt.length,crt};
}

module.exports = {construct,checkTarget,checkCRT,replay};
if (require.main === module) console.log(JSON.stringify(replay(),null,2));
