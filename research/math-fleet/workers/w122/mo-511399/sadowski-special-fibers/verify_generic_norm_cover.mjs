import { root, inv, factor, solve, checkAll } from '../projective-grids/complete-three-fibers.mjs';
import { originalClasses,periodRanks } from '../projective-grids/original-class-fields.mjs';
import { balancedOrbits } from '../projective-grids/balanced-pell-orbits.mjs';
import { firstSieve } from '../projective-grids/single-orbit-exponent-sieve.mjs';

import {pathToFileURL} from 'node:url';

const Z=BigInt;
function modPrimeSquare(A,D,p){const P=Z(p),a=A.map(v=>v%p),ds=D.map(BigInt),d=ds.map(v=>Number(v%P)),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;let invs=a.map(v=>v?Number(inv(Z(v),P)):0),di=d.map((v,i)=>v?Number(inv(Z(v),P)):Number(inv((ds[i]/P)%P,P)));let xlo=0,xhi=p-1;for(let i=0;i<3;i++)if(!d[i]){if(!a[i])return false;let x=(p-invs[i])%p;if((xlo!==0||xhi!==p-1)&&x!==xlo)return false;xlo=xhi=x}for(let x=xlo;x<=xhi;x++){let zeros=[],ok=true;for(let i=0;i<3;i++){let n=(1+a[i]*x)%p;if(!n)zeros.push(i);else if(!d[i]||!sq[n*di[i]%p]){ok=false;break}}if(!ok)continue;if(!zeros.length)return true;let forced=null,need=[];for(let i of zeros){let w=Number(((1n+Z(A[i])*Z(x))/P)%P);if(d[i]){let t=(p-w)*invs[i]%p;if(forced!==null&&t!==forced){ok=false;break}forced=t}else need.push([w,a[i],di[i]])}if(!ok)continue;if(!need.length)return true;for(let t=forced??0;t<=(forced??(p-1));t++)if(need.every(([w,a,b])=>sq[((w+a*t)%p)*b%p]))return true}return false}
export function genericCover(abc, localObstruction = undefined) {
  if(abc.length!==3||abc.some(n=>!Number.isSafeInteger(n)||n<=0)||!(abc[0]<abc[1]&&abc[1]<abc[2])) {
    throw Error('Expected three increasing positive exact integer coefficients');
  }
  const differences=abc.flatMap((u,i)=>abc.slice(i+1).map(v=>v-u));
  const primes=[...new Set([...abc,...differences].flatMap(n=>factor(n).map(([p])=>p)))].filter(p=>p>2&&p<=2000);
  const cache=new Map, classes=[], values=new Set;
  for(const row of originalClasses(abc)) {
    if(!primes.every(p=>modPrimeSquare(abc,row.ds,p))) continue;
    const obstruction = localObstruction?.(row);
    if (obstruction) {
      classes.push({ squarefree: row.ds, ...obstruction });
      continue;
    }
    row.per=periodRanks(row,2500,cache);
    const split=row.D.includes('1');
    if(!split&&!Number.isFinite(Math.min(...row.per))) row.per=periodRanks(row,3000000,cache);
    if(!split&&!Number.isFinite(Math.min(...row.per))) throw Error('No first period within the verifier limit');
    const omitted=row.per.indexOf(Math.max(...row.per));
    const center=split?0:[2,1,0][omitted];
    const order=[center,...[0,1,2].filter(i=>i!==center)];
    const A=order.map(i=>abc[i]), D=order.map(i=>row.ds[i]);
    const [a,b,c]=A.map(BigInt);
    const harmonic=2n*b*c===a*(b+c);
    let paired=split;
    if(!paired&&!harmonic&&[...row.per].sort((a,b)=>a-b)[1]<=2500) {
      const pairs=[[0,1],[0,2],[1,2]];
      let orbitPairs=1;
      for(let i=0;i<3;i++) {
        if(i===omitted) continue;
        const [j,k]=pairs[i];
        orbitPairs*=balancedOrbits(BigInt(row.D[i]),BigInt(Math.abs(abc[j]-abc[k]))).rs.length;
      }
      paired=orbitPairs<=900;
    }
    let points;
    if(paired) {
      const result=solve(A,D,true), check=checkAll(A,[result],[D]);
      points=result.sol;
      classes.push({squarefree:row.ds,method:'paired',orbit_pairs:check.pairs,max_index:check.max_index});
    } else {
      let result;
      try { result=firstSieve(row,251,15,100000,balancedOrbits) }
      catch(error) {
        if(!String(error).includes('has not reached')) throw error;
        result=firstSieve(row,65000,850,100000,balancedOrbits);
      }
      points=result.solutions;
      classes.push({squarefree:row.ds,method:'single',orbits:result.orbits,stage:result.at,modular_tests:result.work});
    }
    for(const x of points) values.add(x);
  }
  const marks=[...values].map(BigInt).sort((a,b)=>a<b?-1:1).map(x=>{
    const n=abc.reduce((v,a)=>v*(1n+x*BigInt(a)),1n), y=root(n);
    if(x<=0n||y*y!==n) throw Error('Invalid integral input');
    return [String(x),String(y)];
  });
  return {method:'effective-pell-orbits',abc,classes,marks};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(genericCover(process.argv.slice(2).map(Number))));
}
