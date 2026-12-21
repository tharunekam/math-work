import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {screenInterval} from './screened-interval.mjs';

const bytes=readFileSync(process.argv[2]), prefix=Buffer.from('blob '+bytes.length+'\0');
const blob=createHash('sha1').update(prefix).update(bytes).digest('hex');
if (blob!=='2150a04f5e8de94335121fa6b1e97b2f2e2515d3') throw Error('canonical R2 blob '+blob);
const parent=bytes.toString('utf8'),unit=10n**17n,rows=[];
mkdirSync('residual-evidence',{recursive:true});
for(let j=10;j<100;j++){
 const row=screenInterval(parent,BigInt(j)*unit,BigInt(j+1)*unit);
 rows.push(row);
 writeFileSync('residual-evidence/shard-'+j+'.json',JSON.stringify(row,null,2)+'\n');
 console.log(j,row.canonical,row.afterPrimality,row.afterLinear,row.uncovered.length);
}
const sum=k=>rows.reduce((s,r)=>s+r[k],0);
const out={parentBlob:blob,parentSha256:createHash('sha256').update(bytes).digest('hex'),
  exclusiveLower:rows[0].lo,inclusiveUpper:rows.at(-1).hi,shards:rows.length,
  canonical:sum('canonical'),afterFirst:sum('afterFirst'),afterPrimality:sum('afterPrimality'),
  afterComplement:sum('afterComplement'),afterLinear:sum('afterLinear'),
  uncovered:rows.flatMap(x=>x.uncovered)};
writeFileSync('residual-evidence/summary.json',JSON.stringify(out,null,2)+'\n');
console.log(JSON.stringify(out)); if(out.uncovered.length)process.exitCode=1;
