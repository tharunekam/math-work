import {copyFile, mkdir, readFile, readdir, writeFile} from 'node:fs/promises';
import {execFileSync} from 'node:child_process';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {allWitnessRows} from './all-witnesses.mjs';

const [source,destination]=process.argv.slice(2);
if (!source || !destination || resolve(source)===resolve(destination))
  throw new Error('Use node build-expanded.mjs ORIGINAL_MODULES NEW_MODULES');
const here=dirname(fileURLToPath(import.meta.url));
const rows=[...allWitnessRows()].filter(([,cases])=>cases.length);
const input=await readFile(join(source,'SearchData.lean'),'utf8');
const witnesses=await readFile(join(source,'Witness.lean'),'utf8');
const cores=rows.map(([d,cases])=>'  | '+d+' => ['+cases.map(([k])=>k).join(', ')+']').join('\n');
const sets=rows.map(([d,cases])=>'  | '+d+' => ['+cases.map(([k,ds])=>
  '('+k+', {'+ds.join(', ')+'})').join(', ')+']').join('\n');
function replaceDeclaration(text,start,next,replacement) {
  const a=text.indexOf(start);
  const b=text.indexOf(next,a);
  if(a<0 || b<0)throw new Error('Expected original declaration boundaries for '+start);
  return text.slice(0,a)+replacement+text.slice(b);
}
const newData=replaceDeclaration(input,'def cores :','end W9061584.Search',
  'def cores : ℕ → List ℕ\n'+cores+'\n  | _ => []\n\n');
const newWitness=replaceDeclaration(witnesses,'def witnessRows :','def rowOK',
  'def witnessRows : ℕ → List (ℕ × Finset ℕ)\n'+sets+'\n  | _ => []\n\n');
await mkdir(destination,{recursive:true});
for (const name of await readdir(source)) {
  if (name.endsWith('.lean')) await copyFile(join(source,name),join(destination,name));
}
await writeFile(join(destination,'SearchData.lean'),newData);
await writeFile(join(destination,'Witness.lean'),newWitness);
execFileSync(process.execPath,[join(here,'build-shards.mjs'),destination,'400','--all-witnesses'],
  {stdio:'inherit'});
