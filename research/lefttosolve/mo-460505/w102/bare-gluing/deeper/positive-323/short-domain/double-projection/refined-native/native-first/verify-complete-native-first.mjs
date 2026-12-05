// Replay the complete specimen-323 exclusion for D(1297)=1834 in one checkout.
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {existsSync,mkdirSync,readFileSync,writeFileSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {allTemplateTables} from '../../../../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs';

const here=dirname(fileURLToPath(import.meta.url));
const data=resolve(here,'../../..'), refined=dirname(here);
const argv=process.argv.slice(2), preparedOnly=argv[0]==='--prepared';
if(argv.length!==(preparedOnly?2:1))throw Error('Usage: node verify-complete-native-first.mjs [--prepared] WORK_DIRECTORY');
const work=resolve(argv.at(-1)),cold=join(work,'cold'),base=join(cold,'inputs'),prepared=join(work,'prepared');
mkdirSync(work,{recursive:true});
const json=file=>JSON.parse(readFileSync(file)),sha=bytes=>createHash('sha256').update(bytes).digest('hex');
const requireEqual=(x,y,what)=>{if(JSON.stringify(x)!==JSON.stringify(y))throw Error(what);};
const check=(prog,args)=>execFileSync(prog,args,{stdio:'inherit',cwd:data,env:process.env});
const node=(...args)=>check(process.execPath,args);
const python=(...args)=>check(process.env.PYTHON||'python3',args);
const bank=join(work,'canonical-3744.bin'),bankHash='e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4';
if(!existsSync(bank))writeFileSync(bank,Uint8Array.from(allTemplateTables().balanced.flat()),{flag:'wx'});
requireEqual(sha(readFileSync(bank)),bankHash,'template bank');
process.env.W102_CANONICAL_TEMPLATE_BANK=bank;
process.env.W102_REVERSE_OWNER_AUDIT='1';

const geometry=join(cold,'geometry45.bin');
if(!preparedOnly){
  node(join(data,'reconstruct-1996-incidence-input.mjs'),base);
  node(join(here,'verify-primary-one-short.mjs'),base);
  python('verify-signed1834-short1322.py','--shared-input',base,'--work',join(work,'short1322'));
  for(const stage of ['44','45'])python('verify-signed1834-feedback.py','--shared-input',base,'--work',join(work,'feedback-'+stage),'--stage',stage);
  python('replay-signed850-hosts.py','--existing-inputs',base,'--work',cold,'--canonical-template-bank',bank);
  python('double-projection/prepare-double-projection.py',cold,data,prepared);
}
node(join(here,'verify-primary-one-short.mjs'),base);
const domain=json(join(here,'complete-domain.json'));
const manifest=json(join(here,'complete-obstruction.json'));
requireEqual([domain.sample,domain.condition,domain.total_cases],[323,[1297,1834],72],'domain identity');
requireEqual([manifest.sample,manifest.excluded,manifest.total_native_cases],[323,[1297,1834],72],'target identity');
const sourceRecords=new Map(manifest.records.map(e=>[e.primary+':'+e.index,e]));
if(sourceRecords.size!==72||manifest.records.length!==72)throw Error('duplicate or missing recorded branch');
let cases=0,tableChoices=0,pencilJoins=0;
for(const group of domain.primary_models){
  const k=group.primary,expected=k===1857?41:k===1861?31:0;
  if(!expected||group.possible_signed_tables.length!==expected)throw Error('unexpected native domain');
  const raw=JSON.parse(readFileSync(join(refined,'primary-'+k+'-native-17.json'))).family;
  requireEqual(raw.cases.filter(q=>q.witness===null).map(q=>q.cells),group.possible_signed_tables.map(o=>o.signed_cells),'enumerated native frontier');
  const flags=join(work,'fixed-'+k+'.bin'),classes=join(work,'fixed-classes-'+k+'.bin');
  if(!preparedOnly)node(join(refined,'saturate-primary-native.mjs'),geometry,prepared,String(k),join(refined,'primary-45-fixed-points.json'),flags,classes);
  node(join(refined,'verify-primary-native-census.mjs'),data,geometry,flags,join(refined,'primary-'+k+'-native-17.json'));
  for(let i=0;i<expected;i++){
    const entry=sourceRecords.get(k+':'+i),file=join(here,k+'-'+String(i).padStart(2,'0')+'.json'),bytes=readFileSync(file);
    if(!entry||sha(bytes)!==entry.certificate_sha256)throw Error('unrecognized certificate '+k+'/'+i);
    const c=JSON.parse(bytes);
    requireEqual([c.primary_template,c.native_index,c.fixed_native_table],[k,i,group.possible_signed_tables[i].signed_cells],'incorrect case');
    const stdout=execFileSync(process.execPath,[join(refined,'verify-native-first.mjs'),data,geometry,classes,flags,file],{encoding:'utf8',cwd:data,env:process.env});
    const verdict=JSON.parse(stdout.trim());
    requireEqual([verdict.primary,verdict.native_index,verdict.remaining],[k,i,0],'unrefuted case');
    requireEqual([verdict.table_choices??0,verdict.geometric_join_steps??verdict.off_line_joins],[entry.table_choices,entry.geometric_join_steps],'physical replay count');
    tableChoices+=entry.table_choices;pencilJoins+=entry.geometric_join_steps;cases++;
    console.log(JSON.stringify(verdict));
  }
}
requireEqual([cases,tableChoices,pencilJoins],[72,manifest.total_local_tables_checked,manifest.total_geometric_joins],'final counts');
console.log(JSON.stringify({sample:323,excluded:[1297,1834],signed_arms:[148,1266,1297],native_cases:cases,local_tables:tableChoices,geometric_joins:pencilJoins}));
