// Reconstruct the recorded parent, then check every original ID on its narrowest
// compulsory support. All coordinates and prior signed/physical checksums are retained.
import {readFileSync,writeFileSync,mkdirSync,renameSync,existsSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {loadAncestorInputs} from './read-root-inputs.mjs';
import {testRequiredNativeChildren} from './test-required-native-children.mjs';
import {makeSeedFragments,growMandatoryFragments} from '../../native-71-intrinsic/multiple-fragment-hull.mjs';
import {verifyPhysicalSeedCertificate} from '../../native-1553-marked-physical/verify-coordinate-28-point.mjs';
import {previousMandatoryOverflow,exhaustClosedTriangles} from '../../positive-native-packing/1812-forward/survey-forward-rows.mjs';
const here=dirname(fileURLToPath(import.meta.url)),parent=resolve(here,'..'),read=p=>JSON.parse(readFileSync(p,'utf8'));
const source='30891ae0b20df0f8d27a8a41165d89412a22aeb8';
function assert(b,m){if(!b)throw Error(m);}
function cold(base,g,p,id,api){
 const archive=read(join(parent,'secondary-four','conditional-'+id+'.json'));
 const prior=read(join(parent,'secondary-four','four-marked-membership-censuses.json')).results.find(r=>r.id===id);
 const additions=read(join(parent,'after-1462-and-1414.json')).stages.flatMap(x=>x.wholly_new_signed_orbits);
 const mask=new Uint8Array(p);for(const a of additions)for(const d of a.axes){const k=g.N*d+a.t;mask[k>>3]|=1<<(k&7);}
 const signed=api.restrict(g,mask);
 function decoded(a){const bytes=Buffer.from(a.base64,'base64');assert(api.hash(bytes)===a.bytes_sha256&&bytes.length===3*a.count,'packed data hash');return Array.from({length:a.count},(_,i)=>bytes.readUIntLE(3*i,3));}
 for(const x of prior.root_members)base[2*g.N+x]=1;for(const k of decoded(archive.exteriors))base[k]=2;
 assert(api.hash(base)===archive.physical_SHA256,'previous physical statuses');
 for(const k of decoded(archive.orbit_representatives)){const d=Math.floor(k/g.N),t=k%g.N;for(const q of t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d]){const v=g.N*q+t;signed[v>>3]&=~(1<<(v&7));}}
 assert(api.hash(signed)===archive.positive_signed_SHA256,'previous signed positives');
 return base;
}
function main(id,outdir){
 const {g,R,M,base,plane0,api}=loadAncestorInputs(id),name='secondary-'+id+'.json',a=read(join(here,name));
 assert(a.kind==='bounded projection'&&a.scope[0][0]===27&&a.scope[0][1]===10&&a.scope[1][0]===19&&a.scope[1][1]===id,'parent has no live bounded native domain');
 mkdirSync(outdir,{recursive:true});const file=join(outdir,name);if(existsSync(file)){const q=read(file);assert(q.source===source&&q.ancestor_physical_sha256===a.final_physical_sha256&&q.fixed[1][1]===id,'mismatched existing child set');return;}
 let init;
 if(a.marked){const initial=new Uint8Array(base);for(const q of a.marked.members)initial[2*g.N+q]=1;
  const cases=[...a.marked.root_new_exterior,...a.marked.disproved_points].map(x=>[2,x]);
  init=api.propagate(g,initial,api.restrict(g,M),[['new marked exteriors',cases]]).statuses;
  assert(api.hash(init)===a.after_marked_input_sha256,'marked root flags');
 }else{assert(id===1413||id===1461,'missing fresh marked membership receipt');init=cold(base,g,M,id,api);}
 const s=a.narrowest[0][0];assert(a.remaining[s].length===a.narrowest[0][1],'inconsistent exact options');
 Object.assign(api,{seeds:makeSeedFragments,grow:growMandatoryFragments,overflow:previousMandatoryOverflow,triangles:exhaustClosedTriangles,verify:verifyPhysicalSeedCertificate});
 const q=testRequiredNativeChildren(g,init,[s,a.remaining[s]],a,{original:plane0,bank:R},api);
 q.source=source;q.parent_file=name;
 const tmp=file+'.'+process.pid+'.tmp';writeFileSync(tmp,JSON.stringify(q)+'\n',{flag:'wx'});renameSync(tmp,file);console.log(JSON.stringify({id,mandatory:s,checked:q.original_ids.length,residual:q.remaining}));
}
if(process.argv.length!==4)throw Error('usage: node replay-required-children.mjs parent_id output_directory');
main(Number(process.argv[2]),resolve(process.argv[3]));
