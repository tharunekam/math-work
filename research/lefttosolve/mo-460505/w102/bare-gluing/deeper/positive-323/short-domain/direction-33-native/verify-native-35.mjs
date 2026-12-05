import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {dirname,join,resolve} from 'node:path';
import {allTemplateTables} from '../../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs';
import {geometry} from '../double-projection/refined-native/two-native-waves.mjs';
import {reverseProject} from '../double-projection/refined-native/reverse-native-waves.mjs';
import {verifyTwoHostPencil} from '../double-projection/refined-native/verify-row.mjs';
import {verifyNativeGrades,checkCosetClash} from './marked-host-rules.mjs';

const here=dirname(fileURLToPath(import.meta.url)),home=dirname(here);
export const json=file=>JSON.parse(readFileSync(file));
const hash=b=>createHash('sha256').update(b).digest('hex');
export function equal(a,b,what){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(what);}
export function signed33Inputs(inputs,k){
  const spec=json(join(here,'primary-fixed-points.json')),model=spec.models.find(q=>q.template===k);
  if(!model||![1660,1664].includes(k))throw Error('unrecognized signed-33 primary');
  const raw=readFileSync(join(inputs,'labels.bin')),st=readFileSync(join(inputs,'flags.bin'));
  equal(hash(raw),spec.bare_labels_sha256,'bare class checksum');
  equal(hash(st),spec.bare_statuses_sha256,'bare class signs');
  if(new Uint8Array(Uint32Array.of(1).buffer)[0]!==1)throw Error('little-endian input required');
  const K=new Uint32Array(raw.buffer,raw.byteOffset,raw.byteLength/4);
  const g=geometry(readFileSync(join(inputs,'geometry.bin'))),{N,F,add,sub,rep,opp}=g;
  const catalogue=json(join(home,'direct-census.json')).sample_record,defects=new Int16Array(N).fill(-1);
  defects[1]=defects[2]=0;
  for(const tri of catalogue.specification){const p=tri.map((r,i)=>3*catalogue.rows[r].reduce((n,x)=>3*n+x,0)+(catalogue.phases[r]+Number(i===2))%3);
    const t=add(p[0],add(p[1],p[2]));for(const a of p)for(const b of p)if(a!==b)defects[sub(a,b)]=t;}
  if(defects.some((d,i)=>d!==g.D[i]))throw Error('different initial Bose signed values');
  const first=json(join(home,'vector-1297-rare-models.json')).find(q=>q.t===33&&q.template===k).table;
  const absolute=json(resolve(home,'../global-vector-hosts/absolute-signed-635324.json'));
  const mask=inflateSync(Buffer.from(absolute.bitmask_zlib_base64||absolute.data_zlib_base64||Object.values(absolute).find(v=>typeof v==='string'&&v.length>20000),'base64'));
  equal(hash(mask),spec.base_signed_sha256,'ambient signed premises');
  const bank=process.env.W102_CANONICAL_TEMPLATE_BANK?readFileSync(process.env.W102_CANONICAL_TEMPLATE_BANK):Uint8Array.from(allTemplateTables().balanced.flat());
  equal(hash(bank),'e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4','local signed tables');
  let state={K,flags:Uint8Array.from(K,(c,i)=>(Math.floor(i/N)===2?0:st[c]))};
  for(const row of model.rounds){state=reverseProject(g,{...state,hosts:[first],extra:[]});
    if(state.failure)throw Error('unexpected earlier obstruction');
    equal(hash(new Uint8Array(state.K.buffer)),row.groups,'primary equality classes');equal(hash(state.flags),row.flags,'primary physical signs');}
  if(model.rounds.at(-1).groups!==model.rounds.at(-2).groups||model.rounds.at(-1).flags!==model.rounds.at(-2).flags)throw Error('incomplete primary fixed point');
  return {g,first,mask,bank,state,home,here};
}
export function verifyPrimaryNative(k,input) {
  const {g,first,mask,bank,state}=input,{flags,K}=state;
  const c=json(join(here,'primary-'+k+'-native-35.json'));
  equal([c.specimen,c.signed_condition,c.primary_template,c.native_mark,c.conditional_signed_input],[323,[1297,33],k,[35,112],[]],'case identity');
  if(g.D[35]!==112)throw Error('native mark missing');
  const literal=verifyNativeGrades({...g,baseSigned:g.D,first,second:first,flags,negativeMask:mask,templateBank:bank,additional:[],axis:35,total:112,proof:c.table_grade});equal(literal,c.literal,'complete table count');
  const key=q=>q.map(x=>JSON.stringify(x.cells)).sort();equal(key(c.cases),key(c.table_grade.good),'all primitive physical alternatives');
  let retained=0,coset=0,capacity=0,joins=0;
  for(const row of c.cases){if(row.outcome==='retained'){retained++;continue;}
    if(row.outcome==='coset'){checkCosetClash(g,{K,flags,table:row.cells,witness:row.obstruction});coset++;continue;}
    if(row.outcome!=='capacity'||row.obstruction.reason!=='capacity')throw Error('unrecognized rejection');
    const n=verifyTwoHostPencil({...g,native:g.D,flags,primary:first,secondary:row.cells,additionalHosts:[],extra:[],witness:row.obstruction});
    equal(n,row.joins,'individual pencil joins');capacity++;joins+=n;
  }
  equal([retained,coset,capacity,joins],[c.retained,c.exclusions_through_coset_class,c.exclusions_through_pencil,c.total_geometric_joins],'frontier totals');return {primary:k,primitive:c.cases.length,retained,coset,capacity,joins};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [inputs,t]=process.argv.slice(2);if(!inputs||!t)throw Error('Usage: node verify-native-35.mjs BARE_INPUTS 1660|1664');const k=Number(t);
  console.log(JSON.stringify(verifyPrimaryNative(k,signed33Inputs(inputs,k))));
}
