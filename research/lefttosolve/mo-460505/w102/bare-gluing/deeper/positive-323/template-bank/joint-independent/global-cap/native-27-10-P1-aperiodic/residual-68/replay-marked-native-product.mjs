import {readFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {dirname,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {loadAncestorInputs} from './read-root-inputs.mjs';
import {projectNativeExtension} from './project-simultaneous-native-products.mjs';
import {replayFullNativeProjection} from './independent/verify-empty-simultaneous-product.mjs';
import {explainNativeGeometry} from '../../positive-native-packing/1812-forward/survey-forward-rows.mjs';
import {independentlyDerivePhysicalFacts} from '../secondary-four/independently-replay-support21.mjs';

export function prepareNativeProduct(A,p,old) {
 const {g,R,M,base,api}=A,N=g.N,positive=api.restrict(g,M);
 for(const x of p.marked.members)base[2*N+x]=1;
 const forced=[...p.marked.root_new_exterior,...p.marked.disproved_points].map(x=>[2,x]);
 const start=api.propagate(g,base,positive,[['new marked exteriors',forced]]).statuses;
 if(api.hash(start)!==p.after_marked_input_sha256)throw Error('Marked input checksum changed');
 const full=api.complete(g,start,positive,R,api);
 if(full.summary.final_physical_sha256!==p.final_physical_sha256||api.hash(full.positive)!==p.positive_sha256)
   throw Error('Previously certified native ancestor changed');
 return {...A,p,old,full};
}
const [id,s1,i1,s2,i2]=process.argv.slice(2).map(Number);
if(![2858,4316].includes(id)||![s1,i1,s2,i2].every(Number.isInteger))throw Error('usage: node replay-marked-native-product.mjs secondary first-support first-id second-support second-id');
const folder=dirname(fileURLToPath(import.meta.url)),read=p=>JSON.parse(readFileSync(resolve(folder,p),'utf8'));
const raw=read('../../hosted-76/results/secondary-'+id+'-pair.json'),bytes=inflateSync(Buffer.from(raw.json_zlib_base64,'base64')),A=loadAncestorInputs(id);
if(A.api.hash(bytes)!==raw.raw_sha256)throw Error('Earlier native-domain packet changed');
const parent=prepareNativeProduct(A,read('secondary-'+id+'.json'),JSON.parse(bytes.toString('utf8')));
const all=read('alternatives/legacy-support-products-'+id+'.json'),choices=[[s1,i1],[s2,i2]],row=all.cases.find(q=>JSON.stringify(q.choices)===JSON.stringify(choices));
if(!row||row.kind!=='bounded unresolved')throw Error('These exact choices do not require the projected-support pass');
const projection=projectNativeExtension(parent,row,choices),checker={...A.api,explain:explainNativeGeometry,reverse:independentlyDerivePhysicalFacts};
const independent=projection.empty.length?replayFullNativeProjection(parent,projection,checker):null;
console.log(JSON.stringify({projection,independent}));
