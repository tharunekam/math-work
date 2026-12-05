#!/usr/bin/env node
"use strict";

function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

function lcm(a, b) {
  return a / gcd(a, b) * b;
}

// For k remaining periods, at least one normalized orbit has length at
// most b*k. Including that representative multiplies the accumulated
// joint period by an integer in [1,b*k]. Every genuine lcm occurs here.
function candidateJoints(b, k) {
  let products = new Set([1]);
  for (let i = 1; i <= k; i++) {
    const next = new Set();
    for (const prior of products) {
      for (let q = 1; q <= b*i; q++) next.add(prior*q);
    }
    products = next;
  }
  return [...products].sort((a, b) => a-b);
}

function census(b, k) {
  const tuples = [];
  const histogram = {};
  const candidates = candidateJoints(b, k);
  let tested = 0;
  let fullCapacityPassed = 0;
  for (const M of candidates) {
    const divisors = [];
    for (let d = 1; d <= M; d++) if (M % d === 0) divisors.push(d);
    const values = [];
    const selectedLcm = new Array(1 << k).fill(1);
    const normalizedContribution = new Map(divisors.map(d => [d,
      new Map(divisors.map(r => [r, b*(M/(r/gcd(r,d)))]))]));
    function enumerate(start, joint, sum) {
      const n = values.length;
      if (n === k) {
        if (joint !== M) return;
        tested++;
        if (sum < M) return;
        fullCapacityPassed++;
        // A mask denotes precisely the representatives preserved in the fiber.
        // The full set has an empty complement, so it imposes no inequality.
        for (let mask = 1; mask < (1 << k)-1; mask++) {
          const bit = mask & -mask;
          const j = 31-Math.clz32(bit);
          const L = lcm(selectedLcm[mask-bit], values[j]);
          selectedLcm[mask] = L;
          const row = normalizedContribution.get(L);
          let total = 0;
          for (let i = 0; i < k; i++)
            if (!(mask & (1 << i))) total += row.get(values[i]);
          if (total < M) return;
        }
        histogram[M] = (histogram[M] || 0)+1;
        tuples.push(values.slice());
        return;
      }
      for (let i = start; i < divisors.length; i++) {
        const r = divisors[i];
        values.push(r);
        enumerate(i, lcm(joint, r), sum+b*(M/r));
        values.pop();
      }
    }
    enumerate(0, 1, 0);
  }
  const joints = Object.keys(histogram).map(Number);
  const maxJoint = Math.max(...joints);
  const maximal = tuples.filter(xs => xs.reduce(lcm, 1) === maxJoint);
  return {b,k,possible_joint_products:candidates.length,tested,full_capacity_passed:fullCapacityPassed,
    surviving_multisets:tuples.length,distinct_joints:joints.length,maximum_joint:maxJoint,
    maximum_individual:Math.max(...tuples.map(xs=>xs[k-1])),maximal,histogram,tuples};
}

if (typeof require === "function" && require.main === module) {
  const k = Number(process.argv[2]);
  if (!Number.isInteger(k) || k < 1 || k > 5) throw Error("Use k = 1, 2, 3, 4 or 5");
  process.stdout.write(JSON.stringify(census(2,k), null, 2)+"\n");
}
