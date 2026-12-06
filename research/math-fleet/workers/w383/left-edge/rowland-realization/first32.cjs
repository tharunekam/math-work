"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

// Each stack item is a phase of a joint temporal prefix. White is the zero bit.
// The low bit in (a,b) is the cell at time zero; earlier columns are already periodic.
function search() {
  const stack = [{column:2, period:1, a:0, b:1, choices:""}];
  const leaves = [], forks = [];
  let steps = 0;
  while (stack.length) {
    let {column, period, a, b, choices} = stack.pop();
    for (; column <= 1000000; ++column) {
      ++steps;
      let z=0, o=1, zeroWord=0, oneWord=0;
      for (let t=0; t<period; ++t) {
        zeroWord |= z << t;
        oneWord |= o << t;
        const older=(a>>>t)&1, previous=(b>>>t)&1;
        z=older ^ (previous|z);
        o=older ^ (previous|o);
      }
      let next;
      if (z === o) {
        next = z ? oneWord : zeroWord;
      } else if (z === 1) {
        if (period === 16) {
          leaves.push({first32:column,path:choices});
          break;
        }
        const old = period;
        period *= 2;
        a |= a << old;
        b |= b << old;
        next = zeroWord | (oneWord << old);
      } else {
        forks.push([column,choices]);
        stack.push({column:column+1, period, a:b, b:oneWord, choices:choices+"1"});
        next = zeroWord;
        choices += "0";
      }
      a=b;
      b=next;
    }
    if (column>1000000) throw Error("unresolved branch");
  }
  return {leaves,forks,steps};
}

const result = search();
const expected = JSON.parse(fs.readFileSync(path.join(__dirname,"tree16.json"),"utf8"));
assert.deepEqual(result,expected);
console.log(JSON.stringify(result,null,2));
