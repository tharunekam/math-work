import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {renderFrontier} from '../../next-frontiers/render.mjs';

const folder=dirname(fileURLToPath(import.meta.url));
const worker=join(folder,'../../..');
const section=JSON.parse(readFileSync(join(folder,'certificate.json'),'utf8'));
const id=section.receiver_target;
const signedParent="Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1";
const registered=readFileSync(join(worker,'fallback','reductions',signedParent+'.lean'),'utf8');
const start=registered.indexOf('    have fromFinite');
const end=registered.indexOf('    change (∃ W : Family',start);
if(start<0||end<0) throw new Error('Missing the signed finite-domain witness rules');
const rules=registered.slice(start,end).replace('letI : Decidable','haveI : Decidable')+
  readFileSync(join(folder,'../../next-frontiers/witness-glue.lean.inc'),'utf8');
const rendered=renderFrontier(section,section.direct_parent,registered,rules,section.proper_factor_rows);
if(rendered.id!==id||Buffer.byteLength(rendered.source)!==91280)
  throw new Error('The prime-383 reduction has changed');
const output=process.argv[2]||join(folder,'reductions');
mkdirSync(output,{recursive:true});
writeFileSync(join(output,id+'.lean'),rendered.source,'utf8');
