import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {solve,checkAll} from '../projective-grids/complete-three-fibers.mjs';
import {period,field} from '../projective-grids/nine-unrestricted-fibers.mjs';
import {firstSieve} from '../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../projective-grids/balanced-pell-orbits.mjs';
import {fac} from '../projective-grids/retained-mark-completions.mjs';

function sf(n) {
  let result = 1n;
  for (const p of fac(n)) result = result % p === 0n ? result / p : result * p;
  return result;
}

function solveQuarticReplacements(t, periodLimit=500) {
  const B=t*t+2, C=B**4-4*B**3+5*B**2-3*B+1;
  const marks=[B-1,(t*t-t+1)**2-1,(t*t+t+1)**2-1,(t**3+t)**2-2];
  const models=[1,B,C], results=[];
  for(const c of models) {
    const fixed=models.filter(a=>a!==c);
    const classes=marks.map(x=>sf(1n+BigInt(c)*BigInt(x)));
    for(let omitted=0;omitted<4;omitted++) {
      const X=marks.filter((_,i)=>i!==omitted), ds=classes.filter((_,i)=>i!==omitted).map(String);
      const D=[[0,1],[0,2],[1,2]].map(([i,j])=>String(field(field(sf(BigInt(X[i])),sf(BigInt(X[j]))),field(ds[i],ds[j]))));
      const per=D.map(d=>period(BigInt(d),periodLimit));
      const split=D.includes('1');
      const row={t,fixed,c,X,ds,D};
      let method;
      try {
        if(split||per.filter(Number.isFinite).length>=2) {
          const center=split?0:[2,1,0][per.indexOf(Math.max(...per))];
          const idx=[center,...[0,1,2].filter(i=>i!==center)];
          const A=idx.map(i=>X[i]), classes=idx.map(i=>ds[i]);
          const z=solve(A,classes,true), checked=checkAll(A,[z],[classes]);
          method={method:'paired',pairs:checked.pairs,maxIndex:checked.max_index,solutions:z.sol};
        } else if(per.some(Number.isFinite)) {
          const s=firstSieve({X,ds,D,per},65000,850,100000,balancedOrbits);
          method={method:'single',orbits:s.orbits,tests:s.work,stage:s.at,solutions:s.solutions};
        } else {
          method={method:'deferred',reason:'period'};
        }
      } catch(e) {method={method:'deferred',reason:e.message}}
      if(method.solutions&&!method.solutions.includes(String(c))) throw Error('Missing known coefficient');
      if(method.solutions) method.solutions.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
      results.push({...row,...method});
    }
  }
  return results;
}

const receipt = JSON.parse(readFileSync(new URL('quartic-effective-fibers.json',import.meta.url),'utf8'));
for (const {t,certificate} of receipt.fibers) {
  const b=t*t+2;
  const actual=genericCover([1,b,b**4-4*b**3+5*b*b-3*b+1]);
  if (!isDeepStrictEqual(actual,certificate)) throw Error('Fiber certificate at '+t);
}
let triples=0, four=0;
for (const batch of receipt.replacements) {
  const rows=solveQuarticReplacements(batch.t);
  const closed=rows.filter(row=>row.solutions);
  if (!isDeepStrictEqual(closed,batch.closed)) throw Error('Replacement certificate at '+batch.t);
  if (closed.some(row=>row.solutions.length!==1 || row.solutions[0]!==String(row.c))) throw Error('Extra coefficient');
  const sources=new Set(closed.map(row=>row.c));
  if (sources.size!==3) throw Error('Unresolved four-mark replacement');
  triples+=closed.length;
  four+=sources.size;
}
console.log(JSON.stringify({fibers:receipt.fibers.length,closedThreeMarkProjections:triples,allFourMarkChoices:four}));
