import { originalClasses,periodRanks } from './original-class-fields.mjs';
import { firstSieve } from './single-orbit-exponent-sieve.mjs';
import { balancedOrbits } from './balanced-pell-orbits.mjs';

const checks=[
  {t:10936,extra:[109**2],cap:65000,prime:90000,stages:950,expected:['168','10936','43745','360496235532596602610096'],orbits:56,work:267784},
  {t:47905,extra:[],cap:3500000,prime:65000,stages:900,expected:['9961','47905','191621','581320187851966350726792545'],orbits:208,work:346025},
];
for(const job of checks) {
  const b=12*job.t+7,abc=[1,b,(job.t+1)*b+1],cache=new Map;
  const signatures=originalClasses(abc,job.extra),classes=[],marks=new Set;
  let orbits=0,work=0;
  for(const row of signatures) {
    row.per=periodRanks(row,job.cap,cache);
    if(!Number.isFinite(Math.min(...row.per))) throw Error('A fundamental period was not resolved');
    const checked=firstSieve(row,job.prime,job.stages,150000,balancedOrbits);
    for(const x of checked.solutions) marks.add(x);
    orbits+=checked.orbits;
    work+=checked.work;
    classes.push({squarefree:row.ds,period:Math.min(...row.per),orbits:checked.orbits,stage:checked.at});
  }
  const found=[...marks].sort((u,v)=>BigInt(u)<BigInt(v)?-1:1);
  if(String(found)!==String(job.expected)||orbits!==job.orbits||work!==job.work)throw Error('Fiber replay mismatch');
  console.log(JSON.stringify({t:job.t,abc,classes,orbits,modular_tests:work,marks:found}));
}
