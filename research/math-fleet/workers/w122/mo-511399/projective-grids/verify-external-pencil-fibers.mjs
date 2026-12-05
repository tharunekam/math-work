import {readFileSync} from 'node:fs';
import {solve,checkAll} from './complete-three-fibers.mjs';
import {originalClasses,periodRanks} from './original-class-fields.mjs';
import {balancedOrbits} from './balanced-pell-orbits.mjs';
import {firstSieve} from './single-orbit-exponent-sieve.mjs';

const models=JSON.parse(readFileSync(new URL('pencil-external-models.json',import.meta.url),'utf8'));
let classCount=0,pairs=0,singleCount=0,orbitCount=0;
for(const {abc,marks} of models){
  const found=new Set,cache=new Map,rows=originalClasses(abc);
  for(const row of rows){
    row.per=periodRanks(row,30000,cache);
    const split=row.D.includes('1'),ordered=[...row.per].sort((a,b)=>a-b);
    let solutions;
    if(split||ordered[1]<=8000){
      const center=split?0:[2,1,0][row.per.indexOf(Math.max(...row.per))];
      const indices=[center,...[0,1,2].filter(i=>i!==center)];
      const A=indices.map(i=>abc[i]),D=indices.map(i=>row.ds[i]);
      const result=solve(A,D,true),verified=checkAll(A,[result],[D]);
      pairs+=verified.pairs;
      solutions=result.sol;
    }else{
      if(!Number.isFinite(ordered[0]))row.per=periodRanks(row,3000000,cache);
      if(!Number.isFinite(Math.min(...row.per)))throw Error('A first period remains unresolved');
      const result=firstSieve(row,65000,850,100000,balancedOrbits);
      singleCount++;
      orbitCount+=result.orbits;
      solutions=result.solutions;
    }
    classCount++;
    for(const x of solutions)found.add(x);
  }
  const actual=[...found].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  if(String(actual)!==String(marks))throw Error('Unexpected input for '+abc);
  console.log(JSON.stringify({abc,marks:actual,classes:rows.length}));
}
if(models.length!==29||classCount!==480||pairs!==73824||singleCount!==120||orbitCount!==222)throw Error('Incomplete cover');
