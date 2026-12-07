import assert from 'node:assert/strict';
import fs from 'node:fs';
import {realize} from './reciprocal.mjs';
const [path,where]=process.argv.slice(2);
const histogram={},marks={},rich=[];
for(const line of fs.readFileSync(path,'utf8').trim().split('\n').filter(Boolean)){
 const [kx,ky,r,s,count,...rr]=line.split(' '),row={ka:kx,kb:ky,ratio:r+'/'+s,rows:rr.map(z=>z.split('/'))};
 assert.equal(row.rows.filter(x=>BigInt(x[0])>BigInt(x[1])).length,Number(count));
 const ans=realize(row),maximum=ans.charts.reduce((m,a)=>Math.max(m,a.marks.length),0);
 histogram[count]=(histogram[count]||0)+1;marks[maximum]=(marks[maximum]||0)+1;
 if(maximum>=2)rich.push({ka:kx,kb:ky,ratio:row.ratio,count:Number(count),...ans});
}
fs.writeFileSync(where,JSON.stringify({histogram,marks,rich})+'\n');
console.log(JSON.stringify({histogram,marks,count:rich.length}));
