"use strict";

function prime(n) {
  if (n < 2) return false;
  for (let k = 2; k * k <= n; k++) if (n % k === 0) return false;
  return true;
}

function nextPrime(n) {
  for (let p = Math.floor(n) + 1; ; p++) if (prime(p)) return p;
}

// Costs are C times the exact real D. All inputs in this replay are integers.
function candidates(x, H, C) {
  const M = Math.floor(H / (2*x)), rows = [];
  for (let m = 1; m <= M + 1; m++) {
    const p = nextPrime(Math.max(x, Math.floor(H / (2*m))));
    const cost = Math.max(C*(p-x), 2*m*p-H);
    rows.push({m, p, cost});
  }
  return rows;
}

// Search by prime. For a given prime only the least positive multiple above H
// needs checking. A prime with C(p-x) above the incumbent cannot improve it.
function direct(x, H, C) {
  let best = Infinity;
  for (let p = x + 1; C*(p-x) <= best; p++) {
    if (!prime(p)) continue;
    const m = Math.floor(H/(2*p)) + 1;
    best = Math.min(best, Math.max(C*(p-x), 2*m*p-H));
  }
  return best;
}

function compare(x, H, C) {
  const rows = candidates(x,H,C), M=rows.length-1;
  const min = Math.min(...rows.map(r => r.cost));
  if (min !== direct(x,H,C)) throw Error("finite minimum");
  const p = rows[M-1].p, gNum = 2*M*p-H;
  // t=H/(2M), gNum=2M*g, so the two simple bounds test without division.
  const sufficient = M===1 || ((M-1)*gNum <= H && 2*M*(M-1)*gNum <= C*H);
  const actualTwo = Math.min(rows[M-1].cost, rows[M].cost) === min;
  if (sufficient && !actualTwo) throw Error("dominance");
  return {sufficient, actualTwo, min};
}

function replay() {
  let cases=0, twoSufficient=0, twoActual=0, firstCounterexample=null;
  for (let x=2; x<=95; x++) {
    for (let H=2*x; H<=18*x+3; H+=1) {
      for (const C of [1,2,3,5,11]) {
        const v = compare(x,H,C);
        cases++; twoSufficient+=Number(v.sufficient); twoActual+=Number(v.actualTwo);
        if (!v.actualTwo && !firstCounterexample) firstCounterexample={x,H,C,rows:candidates(x,H,C)};
      }
    }
  }
  const examples = [[105533,769551,2],[79,199,2]].map(([x,H,C]) =>
    ({x,H,C,rows:candidates(x,H,C),...compare(x,H,C)}));
  return {cases,twoSufficient,twoActual,firstCounterexample,examples};
}

console.log(JSON.stringify(replay(),null,2));
