// Count maximum-length residue covers using exact BigInt arithmetic.
function enumerateLongest(cutoff, length) {
  const primes = Array.from({length:cutoff-1}, (_,j) => j+2)
    .filter(p => { for (let d=2; d*d<=p; d++) if (p%d===0) return false; return true; });
  if (primes.length > 30 || cutoff < 5 || length < 0) throw Error("unsupported input");
  function pop(x) {
    x -= (x >>> 1) & 0x55555555;
    x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
    return Math.imul((x + (x >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
  }
  // Assign the first three primes before representing the surviving sites as two 32-bit words.
  const modulus = primes.slice(3);
  const assignments = [], profiles = [];
  for (let a=0; a<2; a++) for (let b=0; b<3; b++) for (let c=0; c<5; c++) {
    const rows = modulus.map(p => ({lo:new Uint32Array(p),hi:new Uint32Array(p)}));
    const sites = [];
    for (let n=1; n<=length; n++) {
      if (n%2===a || n%3===b || n%5===c) continue;
      const j=sites.length;
      if (j>=64) throw Error("profile exceeds 64 sites");
      for (let i=0;i<modulus.length;i++) {
        const halves = j<32 ? rows[i].lo : rows[i].hi;
        halves[n%modulus[i]] |= 1 << (j%32);
      }
      sites.push(n);
    }
    const nbits = k => k>=32 ? 0xffffffff : (2**Math.max(k,0))-1;
    const lo0=nbits(sites.length), hi0=nbits(sites.length-32), initial=(1<<modulus.length)-1;
    const injectiveCache = new Map();
    let nodes=0, terminals=0;
    // Once all remaining rows are injective on the residual sites, their identities no
    // longer matter. A state j records how many of the required sites have been hit.
    function injective(needed, mask) {
      if (needed>pop(mask)) return 0n;
      const key=mask*128+needed;
      if(injectiveCache.has(key)) return injectiveCache.get(key);
      const h=Array(needed+1).fill(0n); h[0]=1n;
      for(let i=0;i<modulus.length;i++) if(mask & (1<<i)) {
        for(let j=needed;j>=0;j--) {
          h[j] *= BigInt(modulus[i] - needed + j);
          if (j) h[j] += h[j-1]*BigInt(needed-j+1);
        }
      }
      injectiveCache.set(key,h[needed]);
      return h[needed];
    }
    // Active moduli may still hit multiple sites. Free moduli have already become
    // injective and can be processed together at a terminal node.
    function count(lo,hi,active,free) {
      nodes++;
      const needed=pop(lo)+pop(hi);
      if(!needed) return injective(0,active|free);
      let capacity=pop(free), pick=-1, best=-1, least=Infinity;
      for(let i=0;i<modulus.length;i++) if(active & (1<<i)) {
        let max=1, several=0;
        const rs=rows[i];
        for(let r=0;r<modulus[i];r++) {
          const k=pop(rs.lo[r]&lo)+pop(rs.hi[r]&hi);
          if (k>1) { several++; max=Math.max(max,k); }
        }
        capacity+=max;
        if(!several) { active ^= 1<<i; free |= 1<<i; }
        else if(max>best || (max===best && several<least)) { pick=i; best=max; least=several; }
      }
      if (capacity<needed) return 0n;
      if(pick<0) { terminals++; return injective(needed,free); }
      // Unused rows have capacity at most capacity-best after removing this modulus.
      const lower=needed-capacity+best, rest=active^(1<<pick), rs=rows[pick];
      let result=0n, empty=0;
      for(let r=0;r<modulus[pick];r++) {
        const l=rs.lo[r]&lo,h=rs.hi[r]&hi;
        if(!(l||h)) { empty++; continue; }
        if(pop(l)+pop(h)>=lower) result+=count(lo^l,hi^h,rest,free);
      }
      if(empty&&lower<=0) result+=BigInt(empty)*count(lo,hi,rest,free);
      return result;
    }
    const total=count(lo0,hi0,initial,0);
    profiles.push({fixed:[a,b,c],count:total.toString(),nodes,terminals});
    // Rebuild every actual residue vector in increasing-modulus order. Keep only
    // prefixes whose exact continuation count is positive.
    function emit(lo,hi,i,partial) {
      if(i===modulus.length) {
        if(lo||hi) throw Error("invalid recovered tuple");
        assignments.push([a,b,c,...partial]); return;
      }
      const rest=initial & ~((1<<(i+1))-1);
      for(let r=0;r<modulus[i];r++) {
        const l=lo & ~rows[i].lo[r], h=hi & ~rows[i].hi[r];
        if(count(l,h,rest,0)>0n) emit(l,h,i+1,[...partial,r]);
      }
    }
    let prior=assignments.length;
    if(total) emit(lo0,hi0,0,[]);
    if(BigInt(assignments.length-prior)!==total) throw Error("reconstruction count differs");
  }
  for(const rs of assignments) for(let n=1;n<=length;n++)
    if(!primes.some((p,i)=>n%p===rs[i])) throw Error("purported assignment has a hole");
  return {cutoff,length,primes,profiles,assignments};
}

const values = process.argv.slice(2).map(Number);
if (values.length !== 2 || !values.every(Number.isSafeInteger)) {
  throw new Error('Usage: node rebuild-extremal.mjs cutoff length');
}
console.log(JSON.stringify(enumerateLongest(...values), null, 2));
