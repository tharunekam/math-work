import { readFileSync } from 'node:fs';
import { buildRationalPointPool } from '../projective-grids/rational-origin-search.mjs';
import gcdSieve from './common-origin-gcd.cjs';

function read(relative) {
  return JSON.parse(readFileSync(new URL(relative,import.meta.url),'utf8'));
}
const models=[...read('../b6-vieta/positive-chart-sources.json'),...read('./marked-additional-sources.json')];
const expected=read('./marked-pool-results.json');
if(models.length!==36||expected.rows.length!==36)throw Error('Source coverage');
const counts=Array(7).fill(0);
let coordinates=0;
for(const [i,model] of models.entries()){
  const [a,b,c]=model.abc.map(BigInt),product=a*b*c;
  const starts=[[0n,product],...model.marks.map(([x,y])=>[product*BigInt(x),product*BigInt(y)])];
  const pool=buildRationalPointPool([-a*b,-a*c,-b*c],starts,8);
  const result=gcdSieve.compatibleSubsets(pool,6);
  const row={abc:model.abc.map(String),coordinates:pool.values.length,eligible:result.points.length,compatible:result.counts};
  if(JSON.stringify(row)!==JSON.stringify(expected.rows[i]))throw Error('Pool mismatch on '+model.abc.join(','));
  if(row.compatible[4]!==1||row.compatible[5]!==0)throw Error('Unexpected compatible size');
  coordinates+=row.coordinates;
  row.compatible.forEach((v,j)=>counts[j]+=v);
}
if(JSON.stringify({coordinates,counts})!==JSON.stringify(expected.totals))throw Error('Census total');
console.log(JSON.stringify({coordinates,counts},null,2));
