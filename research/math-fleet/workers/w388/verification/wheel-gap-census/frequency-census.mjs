import {check,gcd,reducedGaps} from './wheel-census.mjs';

// Compare the cyclic-count formulas against all old units in a complete enlarged period.
function directJoinedCounts(P, q) {
  let joined = 0, multiple = 0, removed = 0, current = 0;
  for (let x = 2; x <= P*q + 1; ++x) {
    if (gcd(x,P) !== 1) continue;
    if (x % q === 0) {
      ++removed;
      ++current;
    } else {
      if (current >= 1) ++joined;
      if (current >= 2) ++multiple;
      current = 0;
    }
  }
  return {joined, multiple, removed};
}

function frequencies(P, q, factors) {
  const gaps = reducedGaps(P), m = gaps.length;
  const marked = gaps.filter(g => g%q === 0).length;
  const multiple = gaps.filter((g,i) => g%q === 0 && gaps[(i+m-1)%m]%q !== 0).length;
  const observed = directJoinedCounts(P,q);
  check(observed.removed === m && observed.joined === m-marked && observed.multiple === multiple,
    "direct traversal disagrees with cyclic join counts");
  check(multiple <= marked, "more multi-joins than divisible old gaps");
  const elementary = P%2 === 0 && q%2 === 1 && factors.every(p => p < q);
  if (elementary) {
    const Q=BigInt(q), M=BigInt(m), B=BigInt(marked), H=BigInt(multiple), period=BigInt(P);
    check(2n*Q*B <= period, "marked gap width lower bound failed");
    check(period*period <= 4n*(Q-2n)*M*M, "totient telescoping bound failed");
    check(Q*Q*H*H <= (Q-2n)*M*M, "multi-join frequency bound failed");
  }
  return {P,q,oldPopulation:m,marked,multiple,joined:observed.joined,
    newPopulation:(q-1)*m,elementaryBoundApplies:elementary};
}

function runFrequencyCensus() {
  const primes=[2,3,5,7,11,13];
  let checked=0, restricted=0, totalMultiple=0, restrictedMultiple=0;
  for (let mask=0;mask<1 << primes.length;++mask) {
    const fs=primes.filter((_,i)=>(mask&(1<<i))!==0);
    const P=fs.reduce((v,p)=>v*p,1);
    if (P>5000) continue;
    for (const q of primes) {
      if (P%q===0) continue;
      const row=frequencies(P,q,fs);
      ++checked;
      totalMultiple+=row.multiple;
      if(row.elementaryBoundApplies) {
        ++restricted;
        restrictedMultiple+=row.multiple;
      }
    }
  }
  const primorials=[], fs=[];
  let P=1;
  for (const q of [2,3,5,7,11,13,17,19]) {
    primorials.push(frequencies(P,q,fs));
    fs.push(q); P*=q;
  }
  return {checked,restricted,totalMultiple,restrictedMultiple,primorials};
}

console.log(JSON.stringify(runFrequencyCensus(), null, 2));
