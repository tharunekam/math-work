import {readFileSync,writeFileSync,existsSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync,deflateSync} from 'node:zlib';
import {dirname,resolve,relative} from 'node:path';
import {fileURLToPath} from 'node:url';
import {sampleNativeData} from '../../../../native-1553-marked-physical/verify-coordinate-28-point.mjs';
import {rebuildScopedNativeTables} from '../../../../rebuild-scoped-native-tables.mjs';
import {nativeCapCsp} from './native-shape-arc.mjs';
import {verifyShapeArc} from './replay-native-shape-arc.mjs';

const here=dirname(fileURLToPath(import.meta.url)), base=resolve(here,'../../../..'), finite=[1104,2291,4115];
const [idRaw,requestPath,output]=process.argv.slice(2),id=Number(idRaw),read=p=>JSON.parse(readFileSync(p,'utf8')),hash=b=>createHash('sha256').update(b).digest('hex');
if(!finite.includes(id)||!requestPath||!output)throw Error('Only the three allocated support-19 roots are allowed');
const request=read(requestPath);
if(request.kind!=='projective-cap-arc' || request.condition!=='27#10' || request.science_base!=='5ea9282757d87fdb179e217d1c5426ac523ff0ee')throw Error('Wrong research request');
const starter=read(resolve(here,'shape-arc/ten-exhausted.json')).resumable_incomplete.find(([v])=>v===id)[1];
const expected=request.cases.find(x=>x.id===id);
if (!expected)process.exit(0);
let current=read(starter.path),generation=0;
const name=g=>resolve(here,'shape-arc/hosted-results/'+id+'-round-'+String(g).padStart(3,'0')+'.json');
while(existsSync(name(generation+1))){
 const next=read(name(++generation));
 if(next.condition?.[1]?.[1]!==id || next.predecessor_tree_sha256!==current.tree_sha256)throw Error('Broken predecessor chain');
 current=next;
}
if(current.exhausted || generation<expected.start_after_generation || generation>=expected.start_after_generation+request.max_waves)process.exit(0);
const prev=expected.start_after_generation===0?read(starter.path):read(name(expected.start_after_generation));
if(prev.tree_sha256!==expected.predecessor_tree_sha256 || !Number.isInteger(request.max_waves)||request.max_waves<1||request.max_waves>8)throw Error('Request not bound to a real predecessor');
const def=(r,key)=>{const b=inflateSync(Buffer.from(r[key+'_zlib_base64'],'base64'));if(hash(b)!==r[key+'_sha256'])throw Error('Corrupt '+key);return JSON.parse(b);};
const init=read(starter.path),catalogue=read(resolve(base,'native-short-equivalences-and-1996.json')).coordinate_catalogue;
const F=sampleNativeData(catalogue,[[27,10],[19,id]]),ids=def(init,'conditional_input_rows'),groups=def(init,'geometry_groups'),tree=def(current,'tree');
const masks=read(resolve(base,'native-36-rechecked-through-635483.json')).signed_domains.map(([s,n,enc])=>{const b=Buffer.from(enc,'base64'),v=Buffer.alloc(b.length);for(const id of ids[s]){const k=id-1;if(!(b[k>>3]&(1<<(k&7))))throw Error('unknown native row');v[k>>3]|=1<<(k&7);}return[s,ids[s].length,v.toString('base64')];});
const rows=rebuildScopedNativeTables(F,catalogue,masks),nonshort=new Uint8Array(F.N);for(const d of init.induced_nonshort)nonshort[d]=1;
const eq=[[38,85],[119,1310],[314,1260],[423,460],[870,884],[901,1367]],budget=35000;
const result=nativeCapCsp(F,rows,nonshort,eq,budget,tree),raw=Buffer.from(JSON.stringify(result.tree)),digest=hash(raw);
if(digest===current.tree_sha256){if(result.positive)process.exit(0);throw Error('No mathematical checkpoint progress');}
const independent=verifyShapeArc(F,rows,nonshort,eq,result.tree,groups);
if(independent.exhausted!==result.exhausted)throw Error('Independent replay disagrees');
const record={specimen:323,condition:init.condition,scope:'Necessary unsigned constraints on exact conditional native signed row domains',case_id:id,round:generation+1,base_input:starter,predecessor_tree_sha256:current.tree_sha256,search_program:'9432742e205b9a9672328cc8211ac131449f7044',replay_program:'9181ba9ea6b63f3eadcfb93fb8f4f7d3940d0daa',receipt_trigger:process.env.GITHUB_SHA,run:process.env.GITHUB_RUN_ID,nodes_in_wave:result.nodes,terminals_in_wave:result.terminal,deepest:result.depth,exhausted:result.exhausted,positive:result.positive,independent_replay:independent,tree_sha256:digest,tree_zlib_base64:deflateSync(raw,{level:9}).toString('base64')};
writeFileSync(name(generation+1),JSON.stringify(record)+'\n',{flag:'wx'});
writeFileSync(output,relative(process.cwd(),name(generation+1))+'\n');
console.log(JSON.stringify({id,round:generation+1,nodes:result.nodes,exhausted:result.exhausted,independent}));
