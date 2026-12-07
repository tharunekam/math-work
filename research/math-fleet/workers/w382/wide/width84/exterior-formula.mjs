import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {buildCapacityCNF,verifyCapacityCNF} from '../../census/opposed20/capacity/capacity_cnf.mjs';

const [a,b] = process.argv.slice(2,4).map(Number), output=process.argv[4];
const ref=JSON.parse(readFileSync(new URL('exterior-formulas.json',import.meta.url),'utf8')).find(
  r=>r.a===a && r.b===b);
assert.ok(ref && output);
const f=buildCapacityCNF(45,21,21);
verifyCapacityCNF(f);
for(const right of [false,true]) for(let j=0;j<6;j++){
  const site=right?89-j:j, sign=((right?b:a)>>>j)&1 ? 1 : -1;
  assert.deepEqual(f.tags[site],[right,'point',site-(right?45:0)]);
  f.rows.push({origin:['endpoint',right,j],clause:[sign*(site+1)]});
}
const dimacs='p cnf '+f.tags.length+' '+f.rows.length+'\n'+f.rows.map(r=>r.clause.join(' ')+' 0\n').join('');
const files={'formula.cnf':dimacs,'origins.json':JSON.stringify(f.rows),'tags.json':JSON.stringify(f.tags)};
const hash=x=>createHash('sha256').update(x).digest('hex');
assert.equal(hash(files['formula.cnf']),ref.cnf_sha256);
assert.equal(hash(files['origins.json']),ref.origins_sha256);
assert.equal(hash(files['tags.json']),ref.tags_sha256);
assert.equal(f.tags.length,ref.variables);
assert.equal(f.rows.length,ref.rows);
mkdirSync(output,{recursive:true});
for(const [name,contents] of Object.entries(files))writeFileSync(join(output,name),contents);
console.log(JSON.stringify(ref));
