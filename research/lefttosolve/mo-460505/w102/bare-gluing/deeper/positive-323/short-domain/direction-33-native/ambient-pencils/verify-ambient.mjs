import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {signed33Inputs,equal} from '../verify-native-35.mjs';
import {project} from '../project-all-fragments.mjs';
import {reverseProject} from './reverse-all-fragments.mjs';
import {verifyTwoHostPencil} from '../../double-projection/refined-native/verify-row.mjs';
import {verifyPhysicalStatusPath} from '../../double-projection/refined-native/verify-physical-status-path.mjs';
import {prepareAugmented} from '../augmented-intersections/verify-augmented-leaves.mjs';
import {verifyMarkedLeaf} from '../fragment-intersection/verify-fragment-contradiction.mjs';

const sha=v=>createHash('sha256').update(v).digest('hex');
export function ambientStart(directory,k){
  const old=signed33Inputs(directory,k),E=prepareAugmented(k),g=old.g;
  const state=project(g,{K:old.state.K,flags:E.bare,hosts:[E.primary],extra:[]});
  const cert=JSON.parse(readFileSync(new URL('../primary-'+k+'-physical-delta.json',import.meta.url)));
  if(state.failure||sha(new Uint8Array(state.K.buffer))!==cert.class_sha256||sha(state.flags)!==cert.flags_sha256)
    throw Error('Augmented ambient primary does not match both checksums.');
  return {E,g,state};
}

export function replayAmbient(env,record){
 const {E,g,state}=env;
 if(record.sample!==323||String(record.signed)!=='1297,33'||record.original_state!==E.ledger_sha256)throw Error('Different signed hypothesis.');
 const root=E.cases[record.native_index];if(!root||root.outcome!=='retained')throw Error('Not a retained marked native alternative.');
 equal(record.secondary,root.cells,'Different marked signed 27-point plane');
 const second=root.cells,hosts=[E.primary,second];let current=state;
 for(const w of record.waves){const v=reverseProject(g,{...current,hosts,extra:[]});if(v.failure)throw Error('Physical contradiction occurs earlier');
   equal([sha(new Uint8Array(v.K.buffer)),sha(v.flags)],[w.classes,w.flags],'Reversed full pencil classes');current=v;}
 if(record.status==='bounded')return {status:'bounded',replayed_waves:record.waves.length};
 if(record.status!=='excluded'||!record.terminal)throw Error('Missing positive contradiction');
 const {kind,proof}=record.terminal;let out;
 if(kind==='pencil_cap'){out={joins:verifyTwoHostPencil({...g,native:g.D,flags:current.flags,primary:E.primary,secondary:second,additionalHosts:[],extra:[],witness:proof})};}
 else if(kind==='equality_conflict'){out=verifyPhysicalStatusPath(g,{...current,first:E.primary,second,extra:[],proof});}
 else if(kind==='translated_planes'){
   const positives=Array.from({length:g.F},()=>[]);for(let i=0;i<current.flags.length;i++)if(current.flags[i]===1)positives[Math.floor(i/g.N)].push(i%g.N);
   out=verifyMarkedLeaf({...E,bare:current.flags,positives,secondary:second},proof);
 }else throw Error('Unrecognized ambient contradiction');
 equal(out,record.replay,'Physical justification');return {status:'excluded',replayed_waves:record.waves.length,...out};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [inputs,k0,...files]=process.argv.slice(2),k=Number(k0);if(!inputs||![1660,1664].includes(k)||!files.length)throw Error('Usage: node verify-ambient.mjs INPUTS PRIMARY CASE.json ...');
 const env=ambientStart(inputs,k);for(const path of files){const record=JSON.parse(readFileSync(path));
 if(record.primary!==k)throw Error('Wrong primary selector');console.log(JSON.stringify({primary:k,index:record.native_index,...replayAmbient(env,record)}));}
}
