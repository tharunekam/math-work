"use strict";

// Conditional inference from the linear F_2 sign-flip code. This program does
// not search for signed factorizations or require a witness.
function parity(x) {
  x ^= x >> 4;
  x ^= x >> 2;
  x ^= x >> 1;
  return x & 1;
}
const support = new Uint8Array(10080);
support[0] = 1;
for (let k = 1; k <= 9; ++k)
  for (let n = k; n < support.length; ++n) support[n] ^= support[n-k];

function transition(state, bit) {
  const even = bit ^ parity(state & 177);
  const odd = bit ^ parity(state & 198);
  return {next: ((state << 1) | bit) & 255, even, odd};
}

// h_m=0 before "start". Track whether any h_m from start to last, inclusive,
// has changed. Once all such flagged states vanish, every surviving flip
// pattern agrees throughout the requested interval.
function requiredLookahead(start, last) {
  let states = new Set([0]);
  for (let m = start; 2*m+1 < support.length; ++m) {
    const next = new Set();
    for (const encoded of states) {
      const state = encoded & 255, changed = encoded >= 256;
      for (const bit of [0,1]) {
        const step = transition(state,bit);
        if ((step.even && !support[2*m]) || (step.odd && !support[2*m+1])) continue;
        const flag = changed || (bit && m <= last);
        next.add(step.next + (flag ? 256 : 0));
      }
    }
    states = next;
    if (m >= last && Array.from(states).every(x => x < 256)) return m;
  }
  throw Error("no forced agreement in the tested period");
}

// The minimum weight of a nonzero input word followed by eight zeroes is the
// least cost of returning to state zero after the first nonzero input bit.
// Removing the sparse support constraints can only decrease that cost.
const costs = Array(256).fill(Infinity), settled = Array(256).fill(false);
costs[1] = 2;
while (!settled[0]) {
  let state = -1;
  for (let i=0;i<256;++i)
    if (!settled[i] && (state<0 || costs[i]<costs[state])) state=i;
  if (state<0 || !Number.isFinite(costs[state])) throw Error("unreachable zero state");
  settled[state] = true;
  for (const bit of [0,1]) {
    const step=transition(state,bit);
    costs[step.next]=Math.min(costs[step.next],costs[state]+step.even+step.odd);
  }
}

const monomials=[];
for (let m=0;m+8<5040;++m) {
  if ([0,1,5,6,8].every(j=>support[2*(m+j)]) &&
      [0,2,3,7,8].every(j=>support[2*(m+j)+1])) monomials.push(m);
}
const ranges=[[1,33],[35,39],[41,59],[61,131],[164,277]];
const tested=ranges.map(([start,last])=>[start,last,requiredLookahead(start,last)]);
const expected=[[1,33,36],[35,39,57],[41,59,59],[61,131,139],[164,277,277]];
if (JSON.stringify(tested)!==JSON.stringify(expected) || costs[0]!==10 ||
    JSON.stringify(monomials)!=="[404,574,1112,1119,3890,3897,4435,4605]")
  throw Error("flip-code regression failed");
console.log(JSON.stringify({tested,minimumWeight:costs[0],monomials}));
