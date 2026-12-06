import {writeFileSync} from 'node:fs';
import {compactPrimary} from '../all-vector-190/compact-primary.mjs';
const [number,out]=process.argv.slice(2),k=Number(number);
if(![1660,1664].includes(k)||!out)throw Error('Usage: node export-conditional-bank.mjs 1660|1664 target.txt');
const {bank}=compactPrimary(k),rows=bank.map(r=>[r.support,r.id,...r.cells.flat()].join(' '));
writeFileSync(out,rows.join('\n')+'\n');
console.log(JSON.stringify({primary:k,rows:rows.length}));
