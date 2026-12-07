/* Terminal-index exclusion for the A087597 integral quartic phases |r4|=400 and 8.
 * Run with Node 18 or later. Both finite searches include their endpoints.
 */
"use strict";

const {phase8} = require('./quartic-phase-8-terminal-lift.cjs');
const MAX_WIDTH = 6;

function insist(condition, why) {
  if (!condition) throw new Error(why);
}
function exact(n) {
  insist(Number.isSafeInteger(n), "integer outside exact arithmetic range");
  return n;
}
function mod(n, q) {
  return ((n % q) + q) % q;
}
function squareRoot(n) {
  if (n < 0) return null;
  exact(n);
  let r = Math.floor(Math.sqrt(n));
  while (exact((r+1)*(r+1)) <= n) ++r;
  while (exact(r*r) > n) --r;
  return r*r === n ? r : null;
}
function order(a, b) {
  return a.s-b.s || a.r-b.r || a.digit-b.digit;
}

// One search scans every possible positive odd centered root. The exact
// signed constant and its known lower digit determine all higher digits.
function fromRoots(limit) {
  const rows = [];
  const yMax = 2*limit+1;
  const rootSquareBound = exact(10*yMax*yMax);
  for (let r=1; exact(r*r)<rootSquareBound; r+=2) {
    if (r%5 === 2 || r%5 === 3) continue;
    const t = (9-r*r)/8;
    let digit = mod(t, 10);
    let e = (t-digit)/10;
    let unsigned = 0;
    let place = 1;
    while (e !== 0) {
      const next = mod(digit+e, 10);
      const jump = next-digit;
      unsigned = exact(unsigned + place*Math.abs(jump));
      e = (e-jump)/10;
      place = exact(10*place);
      digit = next;
    }
    const Y = squareRoot(exact(8*unsigned+1));
    if (Y === null || Y%2 !== 1) continue;
    const s = (Y-1)/2;
    if (s<=limit) rows.push({s, r, digit});
  }
  return rows.sort(order);
}

// The independent search scans all terminal indices and reads their unsigned
// triangular words from the opposite end, branching over all ten upper digits.
function fromIndices(limit) {
  const rows = [];
  let viableDigitWords=0;
  const edges = Array.from({length:1024}, (_,mask) =>
    Array.from({length:10}, (_,d) => ((mask<<d) | (mask>>d)) & 1023));
  for (let s=0; s<=limit; ++s) {
    const word = String(exact(s*(s+1))/2);
    let mask=1023;
    for (let j=0; j<word.length && mask; ++j) {
      mask=edges[mask][word.charCodeAt(j)-48];
    }
    if (!mask) continue;
    ++viableDigitWords;
    let paths=Array.from({length:10}, (_,d) => [d,d,0]);
    for (let j=0; j<word.length; ++j) {
      const distance=word.charCodeAt(j)-48;
      const next=[];
      for (const [top, current, signed] of paths) {
        if (current>=distance) next.push([top, current-distance, 10*signed+distance]);
        if (distance && current+distance<10) next.push([top, current+distance, 10*signed-distance]);
      }
      paths=next;
    }
    for (const [digit, bottom, signed] of paths) {
      const n=exact(9-8*(10*signed+bottom));
      if (n<=0 || (n%5!==1 && n%5!==0)) continue;
      const r=squareRoot(n);
      if (r!==null && r%2===1) rows.push({s,r,digit});
    }
  }
  return {rows:rows.sort(order), viableDigitWords};
}

function unsignedSuffix(q, e, digit) {
  let unsigned=0;
  e=mod(e,q);
  for (let place=1; place<q; place*=10) {
    const next=mod(digit+e,10);
    const jump=next-digit;
    unsigned+=place*Math.abs(jump);
    e=(e-jump)/10;
    digit=next;
  }
  return unsigned;
}

// Cache all possible unsigned suffixes when a group starts at an unknown digit.
function unknownDigitTest(q, cache, signed, unsigned) {
  const e=mod(signed,q);
  if (!cache.has(e)) {
    const values=new Set();
    for (let d=0; d<10; ++d) values.add(unsignedSuffix(q,e,d));
    cache.set(e,values);
  }
  return cache.get(e).has(mod(unsigned,q));
}

function liftTerminal(row, caches) {
  const {s,r,digit}=row;
  const Y=2*s+1;
  let prior=1;
  let states=[[0,0,0,0,0,-1],[0,0,0,0,0,1]];
  const counts=[];
  for (let width=1; width<=MAX_WIDTH && states.length; ++width) {
    const q=10**width;
    if (!caches.has(q)) caches.set(q,new Map());
    const cache=caches.get(q);
    const allowed=(e,b)=>unknownDigitTest(q,cache,exact(e),exact(b));
    const kept=[];
    // Lift A as a separate residue. This includes every solution when 5 divides Y.
    for (const [oldU,oldZ,oldB,oldC,oldA,sign] of states) {
      for (let U=oldU; U<q; U+=prior) {
        const group1=unsignedSuffix(q,-r*U,digit);
        for (let A=oldA; A<q; A+=prior) {
          if (A%5===0 || exact(Y*A)%q!==group1) continue;
          for (let z=oldZ; z<q; z+=prior) {
            if (z%2===0 || (z%5!==2 && z%5!==3)) continue;
            for (let B=oldB; B<q; B+=prior) {
              if (B%2===0 || !allowed(-(20*U*U+r*z),2*A*A+5*Y*B)) continue;
              for (let C=oldC; C<q; C+=prior) {
                if (C%5!==2 && C%5!==3) continue;
                if (allowed(-4*U*z,2*(Y*C+A*B)) &&
                    allowed(-(2*z*z+sign*r),5*B*B+8*A*C) &&
                    allowed(-4*sign*U,4*B*C) &&
                    allowed(-4*sign*z,8*C*C)) {
                  kept.push([U,z,B,C,A,sign]);
                }
              }
            }
          }
        }
      }
    }
    counts.push(kept.length);
    states=kept;
    prior=q;
  }
  return {...row, counts};
}

module.exports = {liftTerminal};

if (require.main === module) {
  const LIMIT = Number(process.argv[2] || 1000000);
  if (!Number.isInteger(LIMIT) || LIMIT<0 || LIMIT>10000000) throw new RangeError('limit must be an integer in [0, 10000000]');
  const direct=fromRoots(LIMIT);
  const inverse=fromIndices(LIMIT);
  insist(JSON.stringify(direct)===JSON.stringify(inverse.rows),
         "the independent terminal searches disagree");
  const caches=new Map();
  const terminal=direct.filter(row=>row.r%5!==0).map(row=>liftTerminal(row,caches));
  const other=direct.filter(row=>row.r%5===0).map(row=>phase8(row,MAX_WIDTH,{mod,exact,unsignedSuffix}));
  insist(other.every(row=>row.counts.at(-1)===0), 'a phase 8 residue survived');
  insist(terminal.every(row=>row.counts.at(-1)===0), "a residue class survived the last width");
  console.log(JSON.stringify({limit:LIMIT, phase400CandidateCount:terminal.length, phase8CandidateCount:other.length,
    viableDigitWords:inverse.viableDigitWords, independentTerminalListsMatch:true, phase400:terminal, phase8:other},null,2));
}
