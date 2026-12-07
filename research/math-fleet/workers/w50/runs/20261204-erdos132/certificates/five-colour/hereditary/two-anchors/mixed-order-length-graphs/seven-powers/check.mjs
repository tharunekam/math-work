import {readFileSync,writeFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {audit} from './fans.mjs';
import {audit as triples} from './triples.mjs';
const [a='2',first='0',count='Infinity',kind='all',out]=process.argv.slice(2);
const results=(kind==='triples'?triples:audit)(7,Number(a),Number(first),Number(count));
if(results.rows.some(r=>r.bad||r.maxNonleaf>2))throw Error('uncertified fan found');
if(Number(a)===2&&Number(first)===0&&Number(count)===Infinity&&kind==='all'){
 deepStrictEqual(results,JSON.parse(readFileSync(new URL('order196.json',import.meta.url),'utf8')));
}
if(out)writeFileSync(out,JSON.stringify(results)+'\n');
console.log(JSON.stringify({order:results.n,total:results.possible,first:results.first,verified:results.rows.length,maxNonleaf:Math.max(...results.rows.map(r=>r.maxNonleaf))}));
