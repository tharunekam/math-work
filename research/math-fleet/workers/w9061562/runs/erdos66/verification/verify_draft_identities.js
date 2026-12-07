'use strict';

function assert(condition, detail) {
  if (!condition) throw Error(detail);
}

function multiplicityLists(width) {
  return Array.from({length: 3 ** width}, (_, code) => {
    const values = [];
    for (let d = 0; d < width; d++) {
      const count = code % 3;
      code = Math.floor(code / 3);
      for (let i = 0; i < count; i++) values.push(d);
    }
    return values;
  });
}

function orderedCounts(values, length) {
  const counts = Array(length).fill(0);
  for (const a of values) for (const b of values) counts[a+b]++;
  return counts;
}

function prefix(values, upper) {
  return values.slice(0, upper + 1).reduce((s, x) => s + x, 0);
}

let cumulativeCases = 0;
for (let m = 1; m <= 4; m++) {
  for (const digits of multiplicityLists(m)) {
    const low = orderedCounts(digits, 2*m);
    for (const blocks of multiplicityLists(3)) {
      const high = orderedCounts(blocks, 7);
      const direct = orderedCounts(blocks.flatMap(q => digits.map(d => q*m+d)), 6*m+1);
      for (let q = 0; q <= 5; q++) {
        for (let r = 0; r < m; r++) {
          const n = (q+1)*m+r;
          const prediction = prefix(high,q-1)*digits.length**2
            + high[q]*prefix(low,m+r) + high[q+1]*prefix(low,r);
          assert(prediction === prefix(direct,n), 'cumulative product ' + [m,q,r]);
          cumulativeCases++;
        }
      }
    }
  }
}

let carryCases = 0;
let attainedNonzeroBound = 0;
for (let code = 0; code < 4**4; code++) {
  const f = Array.from({length: 4}, (_, i) => Math.floor(code/4**i)%4);
  const bound = Math.max(...f);
  for (let a = 0; a <= 6; a++) {
    for (let b = 0; b <= 6; b++) {
      for (let v = -4; v <= 4; v++) {
        const box = shift => {
          let sum = 0;
          for (let i=0; i<a; i++) for (let j=0; j<b; j++) sum += f[((shift-i-j)%4+4)%4];
          return sum;
        };
        const change = Math.abs(box(v)-box(v-1));
        const cap = bound*Math.min(a,b);
        assert(change <= cap, 'integer carry ' + [code,a,b,v]);
        if (change && change === cap) attainedNonzeroBound++;
        carryCases++;
      }
    }
  }
}

let mixedCases = 0;
let truncatedEndpointFailures = 0;
for (let y = 0; y < 40; y++) for (let w = 0; w < 40; w++) {
  for (let n = 0; n < 80; n++) for (let b = 0; b < 20; b++) {
    const a = n-b;
    const direct = a >= 0 && y<a && a<=y+w;
    const lower = Math.max(0,n-(y+w))<=b;
    assert(direct === (lower && b+y<n), 'dense interval ' + [y,w,n,b]);
    if (n >= y+w) {
      const closed = lower && b<=Math.max(0,n-y-1);
      if (closed !== direct) {
        assert(w === 0 && n === y && b === 0, 'unexpected endpoint failure');
        truncatedEndpointFailures++;
      }
    }
    mixedCases++;
  }
}
console.log(JSON.stringify({cumulativeCases, carryCases, attainedNonzeroBound, mixedCases, truncatedEndpointFailures},null,2));
