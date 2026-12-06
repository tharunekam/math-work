import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
const rows=JSON.parse(readFileSync(new URL('./prefix-190000.json',import.meta.url),'utf8'));
let completed=0;
for(const row of rows){
 const name=String(row.chunk*10000).padStart(5,'0')+'-'+String(row.chunk*10000+9999).padStart(5,'0');
 const text=gunzipSync(readFileSync('catalog-output/'+name+'.jsonl.gz'));
 if(createHash('sha256').update(text).digest('hex')!==row.outputSHA256)throw Error('full output hash '+name);
 const points=text.toString('utf8').trim().split('\n').map(line=>JSON.parse(line));
 if(points.length!==row.rank1+row.rank2||points.length!==row.completed||row.failures.length)throw Error('coverage');
 const charts=points.filter(v=>v.five.length).map(v=>[v.label,v.five]);
 if(JSON.stringify(charts)!==JSON.stringify(row.five))throw Error('chart census');
 for(const [,models] of charts) for(const {abc,marks} of models) for(const [sx,sy]of marks){const x=BigInt(sx),y=BigInt(sy);if(abc.reduce((r,a)=>r*(1n+BigInt(a)*x),1n)!==y*y)throw Error('square root');}
 completed+=points.length;
}
console.log(JSON.stringify({curves:completed}));
