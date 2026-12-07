"use strict";

const fs = require("node:fs");

function assert(test, message) {
  if (!test) throw new Error(message);
}

function exact(value) {
  assert(Number.isSafeInteger(value), "operation exceeded the exact integer range");
  return value;
}

function mod(value, modulus) {
  return ((exact(value) % modulus) + modulus) % modulus;
}

// A signed suffix and its low digit determine all unsigned jumps at this width.
function unsignedSuffix(q, e, digit) {
  e = mod(e, q);
  let word = 0;
  for (let place = 1; place < q; place *= 10) {
    const upper = mod(digit + e, 10);
    const jump = upper - digit;
    word += place * Math.abs(jump);
    e = (e - jump) / 10;
    digit = upper;
  }
  return word;
}

function boundaryProfiles(r, lower, sign) {
  const rho = r / 5;
  const all = [];
  for (let p = 0; p < 9; ++p) for (let v = 0; v < 9; ++v) {
    if (mod(r + 200*p + 400*v + 8000*sign, 3)) continue;
    const signed = [-25*rho*p, -5*(10*p*p+rho*v), -2*p*v,
      -(2*v*v+sign*rho), -4*sign*p, -8*sign*v];
    let digit = mod(r*r, 9);
    const profile = [];
    for (const e of signed) {
      profile.push(digit === 0 ? (1 | (1<<9)) : 1<<digit);
      digit = mod(digit + e, 9);
    }
    assert(digit === 8 && (profile[0] & (1<<lower)), "inconsistent boundary digit");
    all.push(profile);
  }
  assert(all.length === 27, "incorrect boundary profile count");
  return all;
}

// Keep every low digit d for which e with boundary d emits b at this width.
function maskLookup(q) {
  const cache = new Map();
  return function matchingDigits(signed, unsigned) {
    const e = mod(signed, q), b = mod(unsigned, q);
    if (!cache.has(e)) {
      const masks = new Map();
      for (let d = 0; d < 10; ++d) {
        const value = unsignedSuffix(q, e, d);
        masks.set(value, (masks.get(value) || 0) | (1<<d));
      }
      cache.set(e, masks);
    }
    return cache.get(e).get(b) || 0;
  };
}

// Read unsigned digits in the reverse direction. Enumerate all physical digit walks
// from each prospective upper endpoint, recording every signed residue and low digit.
function reverseMaskLookup(q) {
  const cache = new Map();
  return function matchingDigits(signed, unsigned) {
    const e = mod(signed,q), b = mod(unsigned,q);
    if (!cache.has(b)) {
      const masks = new Map();
      function walk(digit, place, sum) {
        if (place === 0) {
          const key = mod(sum,q);
          masks.set(key,(masks.get(key) || 0) | (1<<digit));
          return;
        }
        const jump = Math.floor(b/place)%10;
        const nextPlace = Math.floor(place/10);
        if (digit >= jump) walk(digit-jump,nextPlace,sum+place*jump);
        if (jump > 0 && digit+jump <= 9) walk(digit+jump,nextPlace,sum-place*jump);
      }
      for (let upper=0; upper<10; ++upper) walk(upper,q/10,0);
      cache.set(b,masks);
    }
    return cache.get(b).get(e) || 0;
  };
}

function lift(row, crossCheck) {
  const {s, r, digit} = row, rho = r/5, y = (2*s+1)/5;
  assert(Number.isInteger(rho) && Number.isInteger(y), "terminal divisibility failed");
  const profiles = new Map([-1, 1].map(sign => [sign, boundaryProfiles(r, digit, sign)]));
  let previous = 1;
  let states = [[0,0,0,0,0,-1], [0,0,0,0,0,1]];
  const counts = [];
  for (let width = 1; width <= 6 && states.length; ++width) {
    const q = 10**width, direct = maskLookup(q), kept = [];
    const inverse = crossCheck ? reverseMaskLookup(q) : null;
    function mask(e,b) {
      const result = direct(e,b);
      if (inverse) assert(result===inverse(e,b),"opposite signed-word walks disagree");
      return result;
    }
    for (const [p0,v0,d0,c0,a0,sign] of states) {
      for (let P=p0; P<q; P+=previous) {
        const first = unsignedSuffix(q, -25*rho*P, digit);
        for (let A=a0; A<q; A+=previous) {
          if ((A-P)%2) continue;
          const validFirst = mod(25*y*A,q)===first;
          if (inverse) assert(validFirst===Boolean(inverse(-25*rho*P,25*y*A)&(1<<digit)),
            "opposite group-one walks disagree");
          if (!validFirst) continue;
          for (let V=v0; V<q; V+=previous) {
            if ((V-A)%2===0 || V%5===0) continue;
            for (let D=d0; D<q; D+=previous) {
              if (D%2===0) continue;
              const m2=mask(-5*(10*P*P+rho*V), 5*(A*A+5*y*D));
              if (!m2) continue;
              for (let C=c0; C<q; C+=previous) {
                if ((C-A)%2 || C%5===0) continue;
                const m6=mask(-8*sign*V,8*C*C);
                if (!m6) continue;
                const m3=mask(-2*P*V,A*D+y*C);
                if (!m3) continue;
                const m4=mask(-(2*V*V+sign*rho),5*D*D+4*A*C);
                if (!m4) continue;
                const m5=mask(-4*sign*P,4*D*C);
                if (m5 && profiles.get(sign).some(p =>
                    (p[1]&m2) && (p[2]&m3) && (p[3]&m4) && (p[4]&m5) && (p[5]&m6))) {
                  kept.push([P,V,D,C,A,sign]);
                }
              }
            }
          }
        }
      }
    }
    counts.push(kept.length);
    states = kept;
    previous = q;
  }
  assert(states.length === 0, "a phase 8000 residue survived");
  return {s,r,digit,counts};
}

function complete(prior, crossCheck) {
  assert(prior.independentTerminalListsMatch, "two-direction terminal agreement is required");
  assert(prior.phase400.length === prior.phase400CandidateCount &&
         prior.phase8.length === prior.phase8CandidateCount, "candidate count mismatch");
  for (const list of [prior.phase400, prior.phase8]) for (const row of list) {
    assert(row.s >= 0 && row.s <= prior.limit && row.counts.at(-1) === 0,
      "earlier phase has an invalid terminal or a surviving residue");
  }
  const rows = prior.phase8.filter(row => (2*row.s+1)%5 === 0);
  const phase8000 = rows.map(row => lift(row, crossCheck));
  return {limit:prior.limit, phase400CandidateCount:prior.phase400.length,
    phase8CandidateCount:prior.phase8.length, phase8000CandidateCount:phase8000.length, ...(crossCheck ? {oppositeDigitWalksChecked:true} : {}), phase8000};
}

const input = process.argv[2] || "quartic-terminal-range-1000000.json";
console.log(JSON.stringify(complete(JSON.parse(fs.readFileSync(input,"utf8")),process.argv.includes("--cross-check")),null,2));
