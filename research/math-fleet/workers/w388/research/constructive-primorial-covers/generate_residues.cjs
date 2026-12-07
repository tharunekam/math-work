'use strict';
/* Deterministic constructive lower bounds for the primorial Jacobsthal function.
 * Supply a whitespace-separated index, even gap target, and unsigned 32-bit seed.
 * Output one residue class per prime on the ordinary integer interval.
 */
function firstPrimes(count) {
  let bound = Math.max(16, Math.ceil(2*count*(Math.log(count)+Math.log(Math.log(count)))));
  for (;;) {
    const composite = new Uint8Array(bound+1);
    const primes = [];
    for (let p = 2; p <= bound; p++) {
      if (composite[p]) continue;
      primes.push(p);
      if (primes.length === count) return primes;
      for (let v = p*p; v <= bound; v += p) composite[v] = 1;
    }
    bound *= 2;
  }
}
function build(count, targetGap, seed) {
  if (!Number.isSafeInteger(count) || count<2 || !Number.isSafeInteger(targetGap) ||
      targetGap<4 || targetGap%2 || !Number.isSafeInteger(seed)) throw Error('bad input');
  const primes = firstPrimes(count);
  const boardSize = targetGap/2-1;
  let holes = Array.from({length:boardSize}, (_,i) => i);
  let state = seed>>>0;
  const compressed = Array(primes.length).fill(0);
  let repaired = 0;
  for (let j=1; j<primes.length; j++) {
    if (holes.length <= primes.length-j) {
      repaired = holes.length;
      for (let k=0; k<holes.length; k++) compressed[j+k] = holes[k]%primes[j+k];
      holes = [];
      break;
    }
    const p=primes[j];
    const hits = new Uint32Array(p);
    const touched = [];
    let top = 0;
    for (const h of holes) {
      const r = h%p;
      if (hits[r] === 0) touched.push(r);
      top = Math.max(top,++hits[r]);
    }
    const tied = touched.filter(r => hits[r]===top);
    if (!tied.length) throw Error('empty maximum');
    state = (Math.imul(state,1664525)+1013904223)>>>0;
    const r=tied[Math.floor(state/4294967296*tied.length)];
    compressed[j]=r;
    holes=holes.filter(h=>h%p!==r);
  }
  if (holes.length) throw Error(holes.length+' sites remain in this construction');
  const residues=primes.map((p,j)=>j===0?1:(2*(compressed[j]+1))%p);
  // The two outer sites may also be covered by the existing assignments.
  let l=0, u=targetGap;
  const covered = n => primes.some((p,j)=>((n%p)+p)%p===residues[j]);
  while (covered(l)) l--;
  while (covered(u)) u++;
  const shifted=residues.map((r,j)=>((r-l)%primes[j]+primes[j])%primes[j]);
  return {prime_count:count,last_prime:primes.at(-1),target_gap:targetGap,seed,
    final_singleton_repairs:repaired,left_extra:-l,right_extra:u-targetGap,
    gap:u-l,covered_interval:[1,u-l-1],residues:shifted};
}
if (typeof module!=='undefined' && require.main===module) {
  const [n,b,s]=process.argv.slice(2).map(Number);
  console.log(JSON.stringify(build(n,b,s)));
}
