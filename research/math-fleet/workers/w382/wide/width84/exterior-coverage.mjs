import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {buildCapacityCNF,intervalCaps} from '../../census/opposed20/capacity/capacity_cnf.mjs';
import {renderCoverage} from '../../census/opposed20/coverage/render.mjs';

const dir=process.argv[2];
const refs=JSON.parse(readFileSync(new URL('exterior-formulas.json',import.meta.url),'utf8'));
const base=buildCapacityCNF(45,21,21);
base.capacities=intervalCaps;
const output=renderCoverage(base);
assert.equal(base.rows.length,24191);
assert.equal(output.pages.length,95);
const source=['import WindowFormula','import ExteriorCNF','','namespace Erdos142Interval90.ExteriorInstances',
  'open FourTermInterval FourTermInterval.Capped Std.Sat WindowFormula','',
  'private theorem points : ∀ i < 90, tags i = OpposedCNF.point 45 i := by',
  '  intro i hi','  unfold tags OpposedCNF.point',
  '  by_cases early : i < 45 <;> simp [early, hi]',''];
for(const row of refs) {
  const {a,b}=row,key=a+'_'+b;
  const clauses=base.rows.map(entry=>entry.clause);
  for(const side of [false,true])for(let j=0;j<6;j++){
    const point=side?89-j:j,mask=side?b:a;
    clauses.push([((mask>>>j)&1?1:-1)*(point+1)]);
  }
  const dimacs='p cnf '+base.tags.length+' '+clauses.length+'\n'+clauses.map(c=>c.join(' ')+' 0\n').join('');
  assert.equal(createHash('sha256').update(dimacs).digest('hex'),row.cnf_sha256);
  source.push('def formula'+key+' : CNF Nat := ExteriorCNF.formula rows '+a+' '+b,'',
    'theorem exclude'+key+' (known : CapsValid capacities) (refuted : formula'+key+'.Unsat)',
    '    {s : Nat → Bool} (free : Free s 90) (left : 21 ≤ count s 0 45) (right : 21 ≤ count s 45 45)',
    '    (fixed : ExteriorCNF.Fixed s '+a+' '+b+') : False :=',
    '  ExteriorCNF.exclude known coverage points refuted free left right fixed','');
}
source.push('end Erdos142Interval90.ExteriorInstances','');
output.files.ExteriorInstances=source.join('\n');
mkdirSync(dir,{recursive:true});
const manifest={};
for(const [name,contents] of Object.entries(output.files)) {
  writeFileSync(join(dir,name+'.lean'),contents);
  manifest[name]=createHash('sha256').update(contents).digest('hex');
}
writeFileSync(join(dir,'source-hashes.json'),JSON.stringify(manifest,null,2)+'\n');
console.log(JSON.stringify({pages:output.pages.length,rows:base.rows.length,instances:refs.length}));
