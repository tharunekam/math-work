"use strict";

// Independent verifier: ordinary residue lists, cyclic addition, and sorted-list unions.
// The JSON supplies only row order, candidate node statements, and backward links.
function checkCertificate(c) {
  function check(b, why) { if (!b) throw Error(why); }
  function same(a,b) {
    return Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
      a.every((x,i) => x === b[i]);
  }
  function sorted(xs) { return [...new Set(xs)].sort((a,b) => a-b); }
  const M = 75, W = 111;
  check(c && c.schema === "cyclic-row-rejection-1" && c.modulus === M && c.width === W,
    "unrecognized theorem parameters");
  check(Array.isArray(c.seeds), "missing seeds");
  const primes = [];
  for (let p = 2; p <= 59; p++) {
    let prime = true;
    for (let d = 2; d*d <= p; d++) if (p%d === 0) prime = false;
    if (prime) primes.push(p);
  }
  const all = new Map();
  for (const p of primes) {
    const orbit = [];
    for (let a = 0; a < M; a++) {
      const row = [];
      let z = a;
      for (let j = p; j <= W; j += p) { row.push(z); z = (z+p)%M; }
      orbit.push(sorted(row));
    }
    all.set(p,orbit);
  }
  // Compare sets as integers encoded by their binary characteristic digits.
  // The generator sorts BigInts, but this checker uses only arrays of small integers.
  function compareSupports(a,b) {
    let i=a.length-1, j=b.length-1;
    while (i>=0 && j>=0 && a[i]===b[j]) {i--;j--;}
    return (i<0 ? -1 : a[i]) - (j<0 ? -1 : b[j]);
  }
  let scan=0, states=0, links=0, emptyRoots=0, singleton=0, split=0;
  const byK = [];
  for (let k = 2; k <= primes.length; k++) {
    const startSeed=scan, startStates=states, startLinks=links;
    for (let h = 0; h+k <= primes.length; h++) {
      const base=all.get(primes[h])[0], budget=k-1-base.length;
      if (budget<0) continue;
      const s=c.seeds[scan++];
      check(s && s.k===k && s.prime===primes[h], "missing or out-of-order seed");
      const optional = new Map();
      let need=k;
      for (const p of primes.slice(h)) {
        const options = new Map();
        for (const row of all.get(p)) {
          const t=row.filter(v => !base.includes(v));
          if (t.length<=budget) options.set(t.join(","),t);
        }
        if (options.has("")) need--;
        else if (options.size) optional.set(p,[...options.values()]);
      }
      check(Array.isArray(s.order) && same([...s.order].sort((a,b) => a-b), [...optional.keys()]),
        "row order is not a permutation of all undecided directions");
      const rows=s.order.map(p => optional.get(p));
      check(Array.isArray(s.nodes), "invalid node table");
      const used=new Set();
      const keys=new Set();
      function validReference(id,i,n,x,ceiling) {
        check(Number.isSafeInteger(id), "non-integer edge");
        check(n>0, "positive demand required");
        if (n>rows.length-i) {check(id===-1, "cardinality cutoff required");return;}
        check(id>=0 && id<ceiling, "edge is not a strict backward reference");
        const child=s.nodes[id];
        check(child[0]===i && child[1]===n && same(child[2],x), "child has wrong state");
        used.add(id);
      }
      for (let id=0; id<s.nodes.length; id++) {
        const a=s.nodes[id];
        check(Array.isArray(a) && a.length===4, "invalid node shape");
        const [i,n,x,refs]=a;
        check(Number.isSafeInteger(i)&&i>=0&&i<rows.length
          &&Number.isSafeInteger(n)&&n>=1&&n<=rows.length-i, "invalid row depth or demand");
        check(Array.isArray(x)&&x.length<=budget
          &&x.every(v => Number.isSafeInteger(v)&&v>=0&&v<M&&!base.includes(v))
          &&same(x,sorted(x)), "invalid additional residues");
        const key=[i,n,x.join(",")].join(":");
        check(!keys.has(key),"duplicate node");keys.add(key);
        check(Array.isArray(refs), "missing edge array");
        let at=0;
        function expect(n2,x2) { validReference(refs[at++],i+1,n2,x2,id); }
        if (rows[i].some(t => t.every(v => x.includes(v)))) {
          singleton++;expect(n-1,x);
        } else {
          split++;
          const children=new Map();
          for (const t of rows[i]) {
            const u=sorted([...x,...t]);
            if (u.length<=budget) children.set(u.join(","),u);
          }
          for (const u of [...children.values()].sort(compareSupports)) expect(n-1,u);
          if (n<rows.length-i) expect(n,x);
        }
        check(at===refs.length,"extra edges");
        links+=refs.length;
      }
      validReference(s.root,0,need,[],s.nodes.length);
      if (s.root===-1) emptyRoots++;
      check(used.size===s.nodes.length, "unused nodes");
      states+=s.nodes.length;
    }
    byK.push({k,seeds:scan-startSeed,states:states-startStates,links:links-startLinks});
  }
  check(scan===c.seeds.length, "extra seeds");
  return {theorem:"Hall for all 17 independently translated prime progressions modulo 75",
    modulus:M,width:W,primeCount:primes.length,seedPairs:136,oversizedSeeds:136-scan,
    feasibleSeeds:scan,emptyRoots,states,links,alreadyFits:singleton,branchStates:split,byK};
}

if (typeof module!=="undefined") {
  module.exports={checkCertificate};
  if (require.main===module) {
    const fs=require("node:fs"), f=process.argv[2];
    if (!f) throw Error("Pass the certificate JSON path");
    const proof=JSON.parse(fs.readFileSync(f,"utf8"));
    process.stdout.write(JSON.stringify(checkCertificate(proof))+"\n");
  }
}
