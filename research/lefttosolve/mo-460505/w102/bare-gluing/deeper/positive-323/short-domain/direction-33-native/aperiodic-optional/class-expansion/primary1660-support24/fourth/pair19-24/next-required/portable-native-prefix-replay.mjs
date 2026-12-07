/* Pinned-source mathematical replay using injected read-only JSON, source bytes and hashing.
 * The CLI resume-unreserved-native-worlds.mjs uses the corresponding Node-backed environment. */
export const prepareNativePrefixReplay = env=>{
const {read,codec,source,inputs,mathRoot,methods,assert,step,checker}=env;
const functions=new Function(source.slice(source.indexOf('export function geometry'),source.indexOf('if (process.argv[1] &&')).replaceAll('export ','')+';return {geometry,enumerate}')();
const G=functions.geometry(inputs,codec),F=3481,N=G.N,flags=new Uint8Array(F*N);G.F=F;
for(const start of [0,1150,2300,3450]){const v=start?read('../../../../bare-physical-flags-'+start+'.json'):inputs.flags,raw=codec.inflate(v.flags_zlib_base64);assert.equal(codec.sha256(raw),v.sha256);flags.set(raw,start*N)}
const primary=read('../../../primary-1660-physical-delta.json');assert.equal(codec.sha256(flags),primary.bare_shard_aggregate_sha256);
for(const i of read('../../../../../nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json').new_exterior_indices){assert.notEqual(flags[i],1);flags[i]=2}
function delta(b64,signed){let index=-1,word=0,scale=1;for(const b of codec.decode(b64)){word+=(b&127)*scale;if(b&128){scale*=128;continue}index+=1+(signed?Math.floor(word/2):word);assert.equal(flags[index],0);flags[index]=signed?1+(word%2):2;word=0;scale=1}assert.equal(scale,1)}
delta(primary.delta_base64,true);assert.equal(codec.sha256(flags),primary.flags_sha256);delta(read('../primary-1660-physical.json').result.ordered_new_exteriors_base64,false);assert.equal(codec.sha256(flags),'794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954');
const negative=codec.inflate(read('../unique-primary-1660-forbidden-cells-full.json').zlib_base64);const sources=[read('complete.json').signed_inference.representatives,read('third/first-26-complete.json').additional_orbits,read('third/signed-after-26-638208.json').further_absolute,read('bare-forest/conditional-d33-18.json').consequences.map(r=>r.remaining),read('bare-forest/conditional-native-binaries.json').new_orbits.map(r=>r.forbidden)];for(const rows of sources)for(const[d,t]of rows)for(const a of G.arms(d,t)){const k=a*N+t;negative[k>>3]|=1<<(k&7)}assert.equal(codec.sha256(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
const code=methods.map(([name,p,bytes,digest])=>{const s=mathRoot(p),at=s.indexOf('export function '+name+'('),snippet=s.slice(at,at+bytes);assert.ok(at>=0);assert.equal(codec.sha256(Uint8Array.from(snippet,c=>c.charCodeAt(0))),digest);return snippet.replace('export ','')});
const ops=new Function('assert',code.join('\n')+';return {directPhysical,auditDirect,localLineFlags,solveMarkedIntersection,verifyMarkedLeaf}')(assert);
const rows=Array.from({length:F},()=>[]);for(let i=0;i<flags.length;i++)if(flags[i]===1)rows[i/N|0].push(i%N);
const pattern='const P=[],have=new Set(),proof=new Map();for(let x=0;x<N;x++)if(flags[f*N+x]===1){have.add(x);P.push(x);}const initial=P.length;';
assert.ok(code[0].includes(pattern));const bound=code[0].replace(pattern,'const P=rows[f].slice(),have=new Set(P),proof=new Map();const initial=P.length;');
const direct=new Function('assert','rows',bound+';return directPhysical;')(assert,rows),kit={G,flags,negative,assert,inputs,enumerate:functions.enumerate,ops,direct};
const E={...G,flags,negative,m:G.bank,f:ops},S=new Function(step.replaceAll('export ','')+';return {screenNext,packGroups}')();
const chk=new Function('assert',checker.slice(checker.indexOf('export function verifyDomains')).replace('export ','')+';return {verifyDomains,checkGeometry}')(assert);
return {kit,screen:S.screenNext,pack:S.packGroups,check:packet=>{const domains=chk.verifyDomains(packet,inputs,codec),physical=chk.checkGeometry(E,packet);const assigned=new Set(packet.groups.map(g=>g.original_signed_hosts.join('/'))),unresolved=physical.unclassified.filter(ks=>!assigned.has(ks.join('/')));return{domains,physical,unresolved}}};
};
