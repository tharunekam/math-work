import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const base = path.dirname(fileURLToPath(import.meta.url));
const read = file => JSON.parse(fs.readFileSync(path.join(base, file), 'utf8'));
const charts = read('four-coefficient-spokes.json');
const fields = read('exact-projective-fields.json').filter(row => row.k === 4);
const pages = new Map();
for (const row of fields) {
  const id = row.id;
  const index = charts.findIndex(c => c.id === id && c.index === 0);
  if (index < 0 || ![1,2].includes(row.fields.length)) throw Error('root '+id);
  const page = String(Math.floor(index/8)).padStart(2, '0');
  if (!pages.has(page)) pages.set(page, []);
  const ns = 'Erdos132.ElevenSpectrum.Root' + id;
  let s = 'theorem excluded_'+id+' : RootExcluded '+row.n+' '+ns+'.spectrum.word := by\n'+
    '  intro A x R context measured\n'+
    '  have core := Erdos132.FieldReparam.Gram.physical_'+id+' x (fun k => (R k.val)^2)\n'+
    '    context.square_injective context.square_positive measured\n';
  const terminate = i => 'exact context.exclude model_'+id+'_'+i+' indexing_'+id+'_'+i+' (by decide +kernel) (by decide +kernel) core\n';
  if (row.fields.length === 1) {
    s += '  ' + terminate(0);
  } else {
    s += '  rcases core with core|core\n  · ' + terminate(0) + '  · ' + terminate(1);
  }
  pages.get(page).push(s+'#print axioms excluded_'+id);
}
const output=path.join(base,'excluded-cores');
fs.mkdirSync(output,{recursive:true});
for (const [page,rows] of pages) fs.writeFileSync(path.join(output,'FieldExcludedPage'+page+'.lean'),
  'import FieldRootExcluded\nimport FieldPhysicalPage'+page+'\n\nnamespace Erdos132.FieldTables\n\n'+
    rows.join('\n\n')+'\n\nend Erdos132.FieldTables\n');
