function cellOrders(rank){const M=rank.modulus,P=rank.primes,orbit=[],rows=[];let a=0,b=1;do{orbit.push(a);[a,b]=[b,(a+b)%M]}while(a!==0||b!==1);for(let r of rank.zero.minimumResidues){let bestSingle=-1,bestBottleneck=-1,ex1=null,ex2=null;for(let s=0;s<orbit.length;s++){let support=P.filter(q=>(r-orbit[s])%q===0);if(!support.length)throw Error("class lacks zero cover");let q=Math.min(...support);if(q>bestBottleneck){bestBottleneck=q;ex2={s,primes:support}}if(support.length===1&&q>bestSingle){bestSingle=q;ex1={s,primes:support}}}rows.push({residue:r,bestSingle,bestBottleneck,lowerCell:ex1,upperAttainingCell:ex2})}return rows}

function checkLargeBlocker(wheel) {
  const target = BigInt(wheel.target_decimal), modulus = BigInt(wheel.modulus_decimal);
  let fib = 0n, next = 1n;
  for (let s = 0; s < 1986; s++) [fib, next] = [next, fib + next];
  let a = (target - fib) % modulus, b = modulus;
  while (b) [a, b] = [b, a % b];
  const prime = Number(a < 0n ? -a : a);
  if (prime !== 12315241) throw Error("Unexpected common divisor");
  for (let d = 2; d*d <= prime; d++)
    if (prime % d === 0) throw Error("Composite common divisor");
  return {index: 1986, solePrime: prime, trialDivisionThrough: Math.floor(Math.sqrt(prime)),
          exponent: Math.log((prime + 1)/2) / Math.log(prime)};
}

import {readFileSync} from 'node:fs';
const read = path => JSON.parse(readFileSync(new URL(path, import.meta.url),'utf8'));
const rank = read('../../search/global-phase-rank/all-phases.json');
const wheel = read('../joint-row-covers/five-shifts/factored/zero-plus-four-receipt.json');
console.log(JSON.stringify({orders:cellOrders(rank),large:checkLargeBlocker(wheel)},null,2));
