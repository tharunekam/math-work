const assert = b => {if (!b) throw Error('rational hinge certificate');};

// The physical G is multiplied by eight fifths; the tilted linear term shares the exact dyadic denominator.
// All box centers and half widths have the common integer denominator 2*D.
const D = 32768;
const den = 2 * D;
const directions = [1, -1];
const hinges = [];
for (let i = 0; i < 5; i++) {
  for (const d of directions) {
    const row = Array(5).fill(0);
    row[i] = row[(i + d + 5) % 5] = 2;
    row[(i + 2 * d + 10) % 5] = 1;
    hinges.push(row);
  }
}

function innerProduct(a, b) {
  return a.reduce((sum, x, i) => sum + x * b[i], 0);
}

function determinant(rows) {
  if (rows.length === 1) return rows[0][0];
  return rows[0].reduce((total, x, i) => {
    const minor = rows.slice(1).map(row => row.filter((_, j) => i !== j));
    return total + (i % 2 ? -1 : 1) * x * determinant(minor);
  }, 0);
}

function derivativeNorm() {
  const signs = Array.from({length: 5}, (_, i) =>
    Array.from({length: 5}, (_, j) => +(i === j)));
  const rows = [...signs, ...hinges];
  let nondegenerate = 0;
  let equalityRays = 0;
  function enumerate(active, first) {
    if (active.length === 4) {
      const ray = Array.from({length: 5}, (_, j) => {
        const minor = active.map(row => row.filter((_, k) => k !== j));
        return (j % 2 ? -1 : 1) * determinant(minor);
      });
      const norm = ray.reduce((sum, x) => sum + Math.abs(x), 0);
      if (!norm) return;
      nondegenerate++;
      const total = hinges.reduce((sum, row) => sum + Math.abs(innerProduct(row, ray)), 0);
      assert(4 * total >= 5 * norm);
      if (4 * total === 5 * norm) equalityRays++;
      return;
    }
    for (let j = first; j < rows.length; j++) enumerate([...active, rows[j]], j + 1);
  }
  enumerate([], 0);
  assert(equalityRays > 0);
  return {nondegenerate, equalityRays, exactMinimumRatio: '5/8'};
}

function inspectBoxes(requiredDenominator, tilt) {
  const counts = {visits: 0, uniform: 0, template: 0, interval: 0, maxDepth: 0};
  function divide(lo, hi, depth) {
    counts.visits++;
    counts.maxDepth = Math.max(depth, counts.maxDepth);
    if (lo.every(x => 20 * x >= 7 * D) && hi.every(x => 20 * x <= 9 * D)) {
      counts.uniform++;
      return;
    }
    for (let i = 0; i < 5; i++) {
      const inside = lo.every((x, j) =>
        (j === i || j === (i + 1) % 5) ? 16 * x >= 15 * D : 16 * hi[j] <= D);
      if (inside) {
        counts.template++;
        return;
      }
    }
    const center = lo.map((x, i) => x + hi[i]);
    const radius = lo.map((x, i) => hi[i] - x);
    const energy = center.reduce((sum, x, i) => sum + x * center[(i + 2) % 5], 0);
    let value = 30 * energy - 24 * den * den - tilt * (center.reduce((a,b)=>a+b,0) - 2 * den) * den;
    const gradient = center.map((_, i) => 30 * (center[(i + 2) % 5] + center[(i + 3) % 5]) - tilt * den);
    for (const row of hinges) {
      const hinge = 2 * den - innerProduct(row, center);
      if (hinge > 0) {
        value += 4 * hinge * den;
        row.forEach((x, i) => { gradient[i] -= 4 * den * x; });
      }
    }
    const loss = gradient.reduce((sum, x, i) =>
      sum + Math.abs(x) * radius[i] + 30 * radius[i] * radius[(i + 2) % 5], 0);
    const lower = requiredDenominator * (value - loss);
    assert(Number.isSafeInteger(lower));
    if (lower >= den * den) {
      counts.interval++;
      return;
    }
    const width = Math.max(...radius);
    assert(width >= 2);
    const axis = radius.indexOf(width);
    const cut = (lo[axis] + hi[axis]) / 2;
    assert(Number.isInteger(cut));
    const firstHi = [...hi];
    const secondLo = [...lo];
    firstHi[axis] = secondLo[axis] = cut;
    divide(lo, firstHi, depth + 1);
    divide(secondLo, hi, depth + 1);
  }
  divide(Array(5).fill(0), Array(5).fill(D), 0);
  assert(counts.visits === 2 * (counts.uniform + counts.template + counts.interval) - 1);
  return counts;
}


function checkPhysicalDual() {
  const N=2000, counts={rows:0},pos=x=>Math.max(0,x);
  function val(n,m,s,k,z,eta) {
    // All input coordinates are multiples of 1/N.  Scale physical coefficient by 2000*N*N.
    return 80*N*N+400*m*N-800*n*N+(1000*n-300*N)*s+(1000*m-600*N)*k-eta*z*N;
  }
  const list=[[1000,500,0],[1000,500,100],[1050,600,150]];
  for(let s=0;s<=N;s+=100)for(let k=-2*N;k<=2*N;k+=137)for(let z=-N;z<=N;z+=143){
    const B=k+s-800,U=k+2*z;
    const rows=list.map(([m,n,e])=>val(n,m,s,k,z,e));
    const expect=[40*N*N+50*s*N-100*B*N,60*N*N-50*(U+B)*N,50*N*N-75*U*N];
    assert(rows.every((v,i)=>Number.isSafeInteger(v)&&v===expect[i]));counts.rows++;
  }
  // With lambda=L/100, multiply the three candidates by 8000.
  const cut1=-60, cut2=-40;
  for(let L=-200;L<=200;L++){
    const up=Math.min(360,240-2*L,200-3*L);
    const imposed=Math.max(cut1,L),d=imposed<=cut2?240-2*imposed:200-3*imposed;
    assert(up===d);
  }
  assert(147*4*40===21*160*7&&147*16*10===3*160*49);
  return {integer_degree_and_net_edit_identity_cases:counts.rows,marked_occupancy_laws:[{values:['1/2'],weights:['1']},{values:['0','4/7'],weights:['13/160','147/160']}],
    planes:['9/200','3/100-lambda/40','1/40-3lambda/80'],sharp_at_lambda_zero:'3125/128',positive_mean_deficit_surcharge_coefficients:['1/20','1/40','3/80']};
}
const report={physical_dual:checkPhysicalDual(),physical_means:["1/2","21/40"],analytic_uniform_width:"1/20",analytic_template_width:"1/16",scaled_complement_margin:"1/80",derivative:derivativeNorm(),half:inspectBoxes(80,4),mixture:inspectBoxes(80,3)};
console.log(JSON.stringify(report,null,2));
