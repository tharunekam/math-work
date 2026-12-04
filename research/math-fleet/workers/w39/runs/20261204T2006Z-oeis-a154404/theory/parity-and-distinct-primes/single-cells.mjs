function singlyBlocked(rank){const primes=rank.primes, M=rank.modulus, orbit=[];let a=0,b=1;do{orbit.push(a);[a,b]=[b,(a+b)%M]}while(a!==0||b!==1);if(orbit.length!==720)throw Error("unrecognized period");let cells=[];for(let residue of rank.zero.minimumResidues){let witness=null;for(let j=0;j<orbit.length;j++){const factors=primes.filter(q=>(residue-orbit[j])%q===0);if(factors.length===0)throw Error("not blocked");if(factors.length===1 && !witness)witness={residue,indexClass:j,soleBlockingPrime:factors[0]}}if(!witness)throw Error("no singleton");cells.push(witness)}return cells}

import { readFileSync } from 'node:fs';
const rank = JSON.parse(readFileSync(new URL('../../search/global-phase-rank/all-phases.json', import.meta.url), 'utf8'));
console.log(JSON.stringify(singlyBlocked(rank), null, 2));
