import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {solveCNF} from '../../solve.mjs';
import {verifyRUP} from '../../check-rup.mjs';
import {weakSixSystem,weakCount} from './formula.mjs';
import {countTop,countByBranches,extendAtTop,anchoredCheck} from './anchored-extensions.mjs';
import {directFormula,verifyCube} from '../literal-chains.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const z=read('anchored-summary.json'),r=read('../fifteen.json').filter(r=>typeof r[4]==='string'&&r[4].length===455);
const rows=read('anchored-873.json'),C=weakSixSystem(17);
assert.equal(new Set(r.map(x=>x[4])).size,873);
let n=0n,props=0,conflicts=0,decisions=0;
for(const [i,base] of r.entries()){
 const c=countTop(15,base[4]),d=countByBranches(15,base[4]);assert.equal(c.total,d);
 const q=anchoredCheck(C,15,base[4],17000+i,solveCNF,verifyRUP);assert.equal(q[0],true);
 assert.deepEqual(rows[i],[base[0],c.total,c.freeClasses,c.recursiveCalls,...q.slice(1)]);
 n+=BigInt(d);conflicts+=q[1];decisions+=q[2];props+=q[3];
}
assert.equal(String(n),z.distinct16);assert.deepEqual([conflicts,decisions,props],[z.conflicts,z.decisions,z.rupPropagations]);
for(const [v,encoded,k] of z.bruteSmall){const t=encoded.toString(2).padStart(v*(v-1)*(v-2)/6,'0');let sum=0;
 for(let mask=0;mask<2**(v*(v-1)/2);mask++)if(!weakCount(v+1,extendAtTop(v,t,BigInt(mask))).some(Boolean))sum++;
 assert.equal(sum,k);assert.equal(countTop(v,t).total,String(k));}
const core=z.core,units=(cnf,pattern)=>pattern.map(([a,b,c,s])=>s*cnf.ids.get('o'+[a,b,c].join(',')));
const C13=weakSixSystem(13);assert.equal(verifyRUP(C13.vars,C13.clauses,units(C13,core.pattern),[[]]),core.n13.propagations);
assert.deepEqual(weakCount(12,core.n12.table),[0,0,0,0,0]);const C12=weakSixSystem(12);
for(const l of units(C12,core.pattern))assert.equal(core.n12.table[Math.abs(l)-1],l>0?'1':'0');
const C15=directFormula(15),cube=z.cube70;assert.equal(cube.free.length,70);verifyCube(C15,cube.base,cube.free,15);
for(const [i,j,k,s] of core.pattern){const key='o'+[i,j,k].map(v=>core.orderedLabels[v]).join(',');
 const id=C15.ids.get(key);assert(!cube.free.includes(id));assert.equal(cube.base[id-1],s===1?'1':'0');}
console.log(JSON.stringify({distinct16:String(n),anchoredTables:r.length,conflicts,decisions,rupPropagations:props}));
