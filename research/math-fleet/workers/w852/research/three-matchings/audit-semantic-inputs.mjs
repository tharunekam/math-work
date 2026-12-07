import {readFileSync} from "node:fs";

function auditInputClauses(rows) {
  const permutations = [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]];
  const sameEdge = (a,b) => a[0] === b[0] && a[1] === b[1];
  const apart = (a,b) => a[0] !== b[0] && a[1] !== b[1];
  let assignments = 0, excludedPermutations = 0, rainbowWitnesses = 0, badMatchingPairs = 0;
  function check(edges) {
    const atoms = [];
    for (let axis = 0; axis < 2; axis++) {
      for (let left = 0; left < 9; left++) {
        for (let right = left+1; right < 9; right++) atoms.push(edges[left][axis] === edges[right][axis]);
      }
    }
    const expected = Array(504).fill(true); // All transitivity consequences of actual label equality.
    for (const axis of [0,1]) {
      for (const start of [0,3,6]) {
        for (const [i,j] of [[0,1],[0,2],[1,2]]) {
          const good = edges[start+i][axis] !== edges[start+j][axis];
          expected.push(good);
          if (!good) badMatchingPairs++;
        }
      }
    }
    for (const [a,b] of [[0,3],[0,6],[3,6]]) {
      for (const permutation of permutations) {
        const different = permutation.some((j,i) => !sameEdge(edges[a+i], edges[b+j]));
        expected.push(different);
        if (!different) excludedPermutations++;
      }
    }
    for (let i = 0; i < 3; i++) {
      for (let j = 3; j < 6; j++) {
        for (let k = 6; k < 9; k++) {
          const rainbow = apart(edges[i],edges[j]) && apart(edges[i],edges[k]) && apart(edges[j],edges[k]);
          expected.push(!rainbow);
          if (rainbow) rainbowWitnesses++;
        }
      }
    }
    if (expected.length !== 567) throw Error("Wrong input count");
    for (let i = 0; i < expected.length; i++) {
      const represented = rows[i].some(l => l % 2 ? !atoms[l >> 1] : atoms[l >> 1]);
      if (represented !== expected[i]) throw Error("Input clause mismatch at " + i);
    }
    assignments++;
  }
  let seed = 0x17eacc1;
  function random(n) {
    seed = (Math.imul(seed,1664525) + 1013904223) >>> 0;
    return (seed >>> 8) % n;
  }
  for (let j = 0; j < 9000; j++) {
    const n = 3 + j % 7;
    const edges = Array.from({length: 9}, () => [random(n),random(n)]);
    if (j % 11 === 0) edges.splice(3,3,...edges.slice(0,3).reverse());
    check(edges);
  }
  const diagonal = [[0,0],[1,1],[2,2]];
  for (const offset of [1,2]) {
    const cycle = [0,1,2].map(i => [i,(i+offset)%3]);
    for (let single = 0; single < 3; single++) {
      check([0,1,2].flatMap(which => which === single ? cycle : diagonal));
    }
  }
  return {assignments, comparisons: assignments * 567, badMatchingPairs, excludedPermutations, rainbowWitnesses};
}

const packet = JSON.parse(readFileSync(new URL("./certificate.json", import.meta.url), "utf8"));
if (packet.inputCount !== 567) throw Error("Unexpected input count");
console.log(JSON.stringify(auditInputClauses(packet.clauses), null, 2));
