import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {signed33Inputs,verifyPrimaryNative,equal,json} from './verify-native-35.mjs';
import {reverseProject} from '../double-projection/refined-native/reverse-native-waves.mjs';
import {verifyTwoHostPencil} from '../double-projection/refined-native/verify-row.mjs';
import {verifyPhysicalStatusPath} from '../double-projection/refined-native/verify-physical-status-path.mjs';
import {verifyAdditionalNativeHosts} from './verify-joint-native.mjs';
const hash=x=>createHash('sha256').update(x).digest('hex');

export function activePencils(g,hosts){
 const focus=new Set([1,5,15,17,33,35,45,47,250]);
 for(const h of hosts)for(const[d,t]of h)focus.add(t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d);
 return [...focus].sort((a,b)=>a-b);
}

export function verifyContinuation(input,c) {
 const {g,first,mask,bank,here}=input,k=c.primary_template;
 equal([c.schema,c.sample,c.conditional_on,c.native_axis,c.native_sum,c.extra],['w102-general-native-first-v1',323,[1297,33],35,112,[]],'marked root');
 const root=json(join(here,'primary-'+k+'-native-35.json')).cases[c.native_index];
 if(!root||root.outcome!=='retained')throw Error('previously closed native root');equal(root.cells,c.fixed_native_table,'physical native table');
 const second=root.cells,hosts=[first,second],focus=activePencils(g,hosts);
 equal(focus,c.focus,'restricted pencils');const fail=c.direct;
 if(fail&&![1,2].includes(fail.wave))throw Error('unrecognized direct wave');
 equal(c.wave_hashes.length,fail?fail.wave-1:2,'wave count');let state=input.state;
 for(const digest of c.wave_hashes){state=reverseProject(g,{...state,hosts,extra:[],only:new Set(focus)});if(state.failure)throw Error('earlier conflict');equal(hash(state.flags),digest,'physical ledger');}
 if(fail){
  equal([hash(state.flags),hash(new Uint8Array(state.K.buffer))],[fail.prior_flags,fail.prior_classes],'physical hypotheses');
  if(fail.kind==='status')return verifyPhysicalStatusPath(g,{...state,first,second,extra:[],proof:fail.proof});
  if(fail.kind==='capacity')return {off_line_joins:verifyTwoHostPencil({...g,native:g.D,flags:state.flags,primary:first,secondary:second,additionalHosts:[],extra:[],witness:fail.proof})};
  throw Error('unknown signed physical contradiction');
 }
 if(c.translated_contradiction){
  const w=c.translated_contradiction,x=w.source_inside.slice(0,3),shift=w.translation,flag=(f,y,v)=>state.flags[f*g.N+y]===v;
  equal(w.source_inside.length,4,'source tuple');if(new Set(w.source_inside).size!==4||!w.source_inside.every(y=>flag(w.source,y,1)))throw Error('invalid source positives');
  const img=x.map(y=>g.add(y,shift));equal(img,w.target_inside,'target triple');if(!img.every(y=>flag(w.target,y,1)))throw Error('invalid target positives');
  equal(g.add(w.source_inside[3],shift),w.target_exterior,'separating translate');if(!flag(w.target,w.target_exterior,2))throw Error('missing exterior');
  const axes=[...new Set(x.map((y,i)=>g.rep[g.sub(y,x[(i+1)%3])]))].sort((a,b)=>a-b),t=g.add(x[0],g.add(x[1],x[2])),T=new Map([...first,...second]);
  equal([axes,t],[w.axes,w.sum],'physical common line');
  if(!axes.some(d=>{const i=g.N*d+t;return g.D[d]>=0&&g.D[d]!==t||T.has(d)&&T.get(d)!==t||(mask[i>>3]>>(i&7)&1);}))throw Error('permitted signed line');
  return {reason:'distinct_planes_force_forbidden_line'};
 }
 return verifyAdditionalNativeHosts({cert:c,flags:state.flags,first,secondary:second,native:g.D,templateBank:bank,negativeMask:mask,geometry:g});
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [inputs,kText,...files]=process.argv.slice(2),k=Number(kText);
 if(!inputs||![1660,1664].includes(k)||!files.length)throw Error('Usage: node verify-continuation.mjs BARE_INPUTS 1660|1664 CASE.json ...');
 const input=signed33Inputs(inputs,k);verifyPrimaryNative(k,input);
 for(const file of files){const c=json(file);equal(c.primary_template,k,'primary selector');console.log(JSON.stringify({primary:k,native_index:c.native_index,remaining:0,...verifyContinuation(input,c)}));}
}
