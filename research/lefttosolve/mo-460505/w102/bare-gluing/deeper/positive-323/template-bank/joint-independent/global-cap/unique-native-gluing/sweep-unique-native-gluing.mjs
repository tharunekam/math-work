import {readFileSync,writeFileSync,existsSync,renameSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {sampleNativeData} from './host.mjs';
import {replayNativeFragmentClosure} from './independent-kernel.mjs';
const read=p=>JSON.parse(readFileSync(p,'utf8')),sha=b=>createHash('sha256').update(b).digest('hex');
const start=Number(process.argv[2]),end=Number(process.argv[3]),out=process.argv[4];
const s=readFileSync('original-solve.mjs','utf8'),v=readFileSync('original-verify.mjs','utf8');
if(sha(s)!=='c9fc8add57e949d9beb7c7cbb4f781f4d2355f40773f1d37cc69002bd4169511'||sha(v)!=='7a498e1afedf9da2a8a73ba69f76a9222a9894d92d6ceddf60c3a1dbd4d3e0ae')throw Error('incorrect original signed gluing source');
const tools=Function(s.slice(s.indexOf('function growCatalogue'),s.indexOf('const c=loadInputs(),lo'))+';return {growCatalogue,ambiguousTriples,makeNegativeGroupHull,fastAxisInference}')();
const verify=Function(v.slice(v.indexOf('export function verifyNegativeGluing'),v.indexOf('export function replay')).replace('export function','function')+';return verifyNegativeGluing')();
const catalogue=read('cfg.json').coordinate_catalogue,bank=read('native-36-after-seven-fragment-obstructions.json'),nativeModels=read('single-native.json').cases;
if(!(start>=0&&end>start&&end<=nativeModels.length))throw Error('invalid slice');
const mask=inflateSync(Buffer.from(bank.global_zlib_base64,'base64'));if(sha(mask)!==bank.global_signed_sha256)throw Error('mask mismatch');
const g=sampleNativeData(catalogue,[]),A={plus:g.add,minus:g.sub,neg:g.opp,rep:g.rep,axis:(a,b)=>g.rep[g.sub(a,b)]},canon=(d,t)=>Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)])*2187+t;
const F={cat:tools.growCatalogue,amb:tools.ambiguousTriples,hull:(a,n,e,s)=>tools.makeNegativeGroupHull(a,n,e,s,mask)};
const results=[];
for(let i=start;i<end;i++){
 const row=nativeModels[i],native=new Map;for(let d=1;d<2187;d++)if(g.rep[d]===d&&g.D[d]>=0)native.set(d,g.D[d]);
 const antecedent=row.uniquely_implied_by[0],d=Math.floor(antecedent/2187),t=antecedent%2187;
 const selected=[...new Set(row.cells.filter(([j,u])=>!native.has(j)).map(([j,u])=>canon(j,u)))];
 if(!selected.includes(antecedent))throw Error('missing required native assignment');
 for(const k of selected)if(k!==antecedent){const x=Math.floor(k/2187),z=k%2187;for(const j of [x,g.rep[g.add(x,z)],g.rep[g.sub(x,z)]]){if(native.has(j)&&native.get(j)!==z)throw Error('inconsistent native realization');native.set(j,z);}}
 const c={A,native},geometry=tools.fastAxisInference(c,d,t,F),audit=verify(c,geometry,mask);
 const packet={index:i,host:[row.support,row.id],uniquely_forcing:row.uniquely_implied_by,antecedent,native_premises:{start:antecedent,previous:[antecedent],new_signed:selected.filter(k=>k!==antecedent)},geometry,audit};
 const [trace]=replayNativeFragmentClosure(catalogue,[packet],mask);
 results.push({index:i,host:packet.host,uniquely_forcing:row.uniquely_implied_by,terminal:trace.terminal,implied:trace.implied,proof:trace.terminal||trace.implied.length?packet:undefined,joins:trace.joins});
}
if(existsSync(out))throw Error('output already exists');
writeFileSync(out+'.partial',JSON.stringify({start,end,global_signed_sha256:bank.global_signed_sha256,results})+'\n');renameSync(out+'.partial',out);
console.log(JSON.stringify({interval:[start,end],excluded:results.filter(x=>x.terminal).length,implied:results.reduce((a,x)=>a+x.implied.length,0)}));
