import {readFileSync} from 'node:fs';
import {pool} from './two-marked-family.mjs';

const [first=0,count=95,radius=6] = process.argv.slice(2).map(Number);
if (![first,count,radius].every(Number.isSafeInteger) || first<0 || count<1 || radius<1) {
  throw Error('Expected nonnegative start and positive integer count and radius');
}
const candidates = JSON.parse(readFileSync(new URL('./chebyshev-general-b-candidates.json',import.meta.url),'utf8')).rows;
const results = [];
for (const model of candidates.slice(first,first+count)) {
  const marks = pool(...model.abc.map(BigInt),[0n,...model.fixed.map(BigInt)],radius);
  const extra = marks.filter(x => !model.marks.includes(x));
  results.push({...model,marks,radius,extra});
}
console.log(JSON.stringify({first,count:results.length,radius,results}));
