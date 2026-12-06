import {readFileSync} from 'node:fs';
import {integerSquareRoot} from './verify.mjs';
import {markedInputs} from './coefficient-incidences.mjs';
import {completeBoundedClasses} from './trillion-input-projection.mjs';

const [first=0,count=100000,inputLimit=10000000]=process.argv.slice(2).map(Number);
const all=JSON.parse(readFileSync(new URL('deformed-strong-models.json',import.meta.url),'utf8')).curves;
const rows=[];
for(const m of all.slice(first,first+count)){
  const cs=m.abc.map(BigInt);
  for(const t of m.marks){
    const x=BigInt(t),z=cs.reduce((p,c)=>p*(1n+c*x),1n);
    if(integerSquareRoot(z)**2n!==z)throw Error('Invalid marked seed');
  }
  const exact=markedInputs(cs,inputLimit),seen=new Set(exact);
  for(const t of m.marks)if(BigInt(t)<=BigInt(inputLimit)&&!seen.has(t))throw Error('Direct search lost an input');
  let large=null;
  if(cs[0]<=512n&&cs[2]<=10000000000000n){
    large=completeBoundedClasses(m.abc,1000000000000);
    const larger=new Set(large.marks.map(t=>t[0]));
    for(const t of exact)if(!larger.has(t))throw Error('Square-class result lost an input');
  }
  rows.push({abc:m.abc,known:m.marks,direct:exact,large});
}
console.log(JSON.stringify({first,count:rows.length,inputLimit,rows}));
