"use strict";

const { agreesDirectly, agreesAtCircumference } = require("./progression.js");

function thresholdLoss(s) {
  let current = 265n;
  let losses = 0n;
  while (current <= s) {
    if (current - 1n > BigInt(s.toString(2).length)) return losses + 1n;
    current += 1n << (current - 1n);
    losses++;
  }
  return losses;
}

function inverseOdd(a, m) {
  if (m === 1n) return 0n;
  let x = 0n, y = 1n, old = m, cur = a % m;
  while (cur > 0n) {
    const q = old / cur;
    [old, cur] = [cur, old - q * cur];
    [x, y] = [y, x - q * y];
  }
  if (old !== 1n) throw new Error("The step must be odd");
  return (x % m + m) % m;
}

function progression(r, a, u, D) {
  const K = 1n << r, B = D + K;
  if (a < B || u <= 0n || u % 2n !== 1n) throw new Error("Unsupported inputs");
  let s = B > 9n ? B : 9n;
  while (2n * s + 7n - thresholdLoss(s) < 2n * B) s++;
  while (s > 9n && s > r &&
         2n * (s - 1n) + 7n - thresholdLoss(s - 1n) >= 2n * B) s--;
  const t = D + K - (a + D) % K;
  const Q = 1n << (s - r), M = 1n << s;
  const j = (Q - ((a + t) / K * inverseOdd(u, Q)) % Q) % Q;
  if (a + t + j*K*u === 0n || (a + t + j*K*u) % M !== 0n) throw new Error("Wrong class");
  return {s, Q, t, j};
}

function frontRecords(maxExponent) {
  const width = 2 * maxExponent + 80;
  const mask = (1n << BigInt(width)) - 1n;
  let b = 1n, next = 1, s = 0;
  const records = [];
  for (let t = 1; t <= 2 ** maxExponent; t++) {
    b ^= ((b << 1n) | (b << 2n)) & mask;
    if (t === next) {
      const different = b ^ 1n;
      if (different === 0n) throw new Error("Increase the checked width");
      const e = (different & -different).toString(2).length - 1;
      if (s >= 9 && BigInt(e) + thresholdLoss(BigInt(s)) < 2n * BigInt(s) + 7n)
        throw new Error("Dyadic prefix check failed at " + s);
      records.push(e);
      s++;
      next *= 2;
    }
  }
  return records;
}

function run() {
  const e = frontRecords(16);
  if (e[8] !== 24 || e[9] !== 25) throw new Error("Dyadic pins");
  let arithmeticChecks = 0;
  for (let r = 0n; r <= 9n; r++) {
    for (const D of [0n,1n,3n,8n,37n,260n]) {
      const K = 1n << r;
      for (const shift of [0n,1n,K/2n,K-1n]) {
        const a = D + K + shift;
        for (const u of [1n,3n,17n,501n]) {
          const {s,Q,t,j} = progression(r,a,u,D);
          for (const c of [0n,1n,7n]) {
            for (const z of new Set([0n,D/2n,D])) {
              const h = a + (j+c*Q)*K*u + z;
              const test = t-z;
              if (test<1n || test>h || (h+test)%(1n<<s)!==0n ||
                  2n*test>2n*s+7n-thresholdLoss(s)) throw new Error("Failed translated point");
              arithmeticChecks++;
            }
          }
        }
      }
    }
  }
  let physicalChecks = 0;
  for (const s of [5,6,7,8,9]) {
    const period = 2 ** s;
    for (const q of [1,2]) {
      for (let t=1;t<=Math.floor(e[s]/2);t++) {
        if (agreesDirectly(period*q-t)) throw new Error("Unexpected physical agreement");
        physicalChecks++;
      }
    }
  }
  let joinedCircumferences = 0;
  for (const s of [5,6,7,8,9]) {
    const multiple = 2 ** s;
    const length = Math.floor(e[s]/2);
    for (let n = 2*(multiple-length)-1; n <= 2*multiple-1; n++) {
      if (agreesAtCircumference(n)) throw new Error("Unexpected first-wrap agreement at circumference " + n);
      joinedCircumferences++;
    }
  }
  return {rightFrontRecords:e, arithmeticChecks, physicalChecks, joinedCircumferences,
          valuationEightIndexExponent:Number(progression(8n,256n,1n,0n).s-8n)};
}

module.exports = {run,thresholdLoss,progression,frontRecords};
if (require.main === module) console.log(JSON.stringify(run(),null,2));
