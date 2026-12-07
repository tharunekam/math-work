import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const base=path.resolve(path.dirname(fileURLToPath(import.meta.url)));
let corpus=base;
while(path.basename(corpus)!=='positive-323'){const next=path.dirname(corpus);if(next===corpus)throw Error('run inside the specimen 323 archive');corpus=next}
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const sha256=b=>createHash('sha256').update(b).digest('hex');
const N=2187;
const tile=new Uint16Array(81*81);
for(let i=0;i<81;i++)for(let j=0;j<81;j++)for(const k of [1,3,9,27])tile[81*i+j]+=(Math.floor(i/k)+Math.floor(j/k))%3*k;
const add=(i,j)=>tile[i%81*81+j%81]+81*tile[Math.floor(i/81)*81+Math.floor(j/81)];
const neg=Array.from({length:N},(_,i)=>add(i,i));
const sub=(x,y)=>add(x,neg[y]);
const rep=x=>Math.min(x,neg[x]);
const fam=(d,s)=>Math.min(rep(d),rep(add(d,s)),rep(sub(d,s)))*N+s;
function original(sample){let out=new Map([[1,0]]);for(const triple of sample.specification){const ps=triple.map((i,j)=>3*parseInt(sample.rows[i].join(''),3)+(sample.phases[i]+Number(j===2))%3),s=ps.reduce(add,0);for(let j=0;j<3;j++)for(let k=0;k<j;k++){let d=rep(sub(ps[j],ps[k]));if(out.has(d)&&out.get(d)!==s)throw Error('root mismatch');out.set(d,s)}}if(out.size!==109)throw Error('root count');return out}
function signedPlane(raw,labels,baseKeys,record){
 const state=new Uint8Array(raw),uses=new Uint8Array(N),events=[];
 const pars=[...labels].map(([d,t])=>[d,t,baseKeys.has(fam(d,t))?0:1]);
 for(let round=0;round<N;round++){
  let changed=0;for(let x=0;x<N;x++)if(state[x]===1){
   for(const [d,t,need] of pars)for(const delta of [d,neg[d]]){
    const y=add(x,delta),z=sub(t,add(x,y));if(y>=z)continue;
    for(const [u,v] of [[y,z],[z,y]]){if(!state[u])continue;
     if(state[v]!==0&&state[u]!==state[v])return {conflict:[x,u,v,d,t,state[u],state[v]],state,uses,events};
     if(!state[v]){state[v]=state[u];uses[v]=uses[x]|uses[u]|need;if(record)events.push([x,u,v,d,t,state[v]]);changed++}
    }
   }
  }if(!changed)break;
 }
 const inside=[];for(let i=0;i<N;i++)if(state[i]===1)inside.push(i);
 return {state,uses,events,inside}
}

function inspectTranslations(initial,states,points,signs,start,end,stopAfter){
 const count=points.reduce((s,p)=>s+p.length*(p.length-1)*(p.length-2)/2,0),head=new Int32Array(N*N);head.fill(-1);
 const next=new Int32Array(count),mark=new Uint16Array(count),anchor=new Uint16Array(count);let pos=0;
 const code=(x,a,b)=>{const u=sub(a,x),v=sub(b,x);return Math.min(u,v)*N+Math.max(u,v)};
 for(let f=0;f<points.length;f++){const ps=points[f];for(let i=0;i<ps.length;i++)for(let j=0;j<ps.length;j++)for(let k=j+1;k<ps.length;k++){
 if(i===j||i===k)continue;const h=code(ps[i],ps[j],ps[k]);mark[pos]=f;anchor[pos]=ps[i];next[pos]=head[h];head[h]=pos++;}}
 if(pos!==count)throw Error('wrong triangle count');let pairs=0,incidences=0,totalEqual=0;const seen=new Set,conflicts=[],equalities=[];
 for(let f=0;f<points.length;f++){const ps=points[f];for(let i=0;i<ps.length;i++)for(let j=0;j<ps.length;j++)for(let k=j+1;k<ps.length;k++){
 if(i===j||i===k)continue;const x=ps[i],h=code(x,ps[j],ps[k]);
 for(let t=head[h];t!==-1;t=next[t]){const g=mark[t],d=sub(x,anchor[t]);if(g>f||f===g&&(!d||d>neg[d]))continue;
 const key=(f*points.length+g)*N+d;if(seen.has(key))continue;seen.add(key);pairs++;
 const common=ps.filter(v=>states[g*N+sub(v,d)]===1);if(common.length<3)throw Error('inconsistent triangle index');
 let reason=common.length>=4?'four':'signed',bad=-1;
 if(common.length===3){const [a,b,c]=common,sum=add(a,add(b,c));for(const axis of [rep(sub(a,b)),rep(sub(a,c)),rep(sub(b,c))])if(signs.has(axis)&&signs.get(axis)!==sum){bad=axis;break}if(bad<0)continue;}
 totalEqual++;let op=null,posCells=0,negCells=0;for(let y=0;y<N;y++){const a=states[f*N+y],b=states[g*N+sub(y,d)];if(a&&b&&a!==b&&!op){op=[y,sub(y,d),a,b]}if(a===1&&!b||b===1&&!a)posCells++;if(a===2&&!b||b===2&&!a)negCells++;}equalities.push({f:start+f,g:start+g,d,common:common.slice(0,reason==="four"?4:3),reason,signed_axis:bad,posCells,negCells,op});
 const card=ps.length+points[g].length-common.length;
 if(op||card>27){conflicts.push({markF:start+f,markG:start+g,shift:d,common:common.slice(0,reason==='four'?4:3),reason,signed_axis:bad,opposite:op,union_size:card});if(stopAfter&&conflicts.length>=stopAfter)return {complete:false,triangles:count,checked_pairs:pairs,forced_equal:totalEqual,equalities,conflicts};}
 }}}
 return {complete:true,triangles:count,checked_pairs:pairs,forced_equal:totalEqual,equalities,conflicts};
}
function scanMarked(input,base,root,limit){
 const labels=new Map(base);const keys=new Set([...base].map(v=>fam(...v)));for(const h of root){const s=h%N,d=Math.floor(h/N);for(const a of [d,rep(add(d,s)),rep(sub(d,s))])labels.set(a,s)}
 const states=new Uint8Array(input.length),all=[];
 for(let i=0;i<input.length/N;i++){const r=signedPlane(input.subarray(i*N,(i+1)*N),labels,keys,false);if(r.conflict||r.inside.length>27)throw Error('occupied contradiction');states.set(r.state,i*N);all.push(r.inside)}
 return {states,all,report:inspectTranslations(input,states,all,labels,0,all.length,limit),labels}
}
function iteratePlanes(raw,base,hypotheses,roundBudget){
 let input=raw.slice();const stages=[];
 for(let index=0;index<roundBudget;index++){
   const r=scanMarked(input,base,hypotheses,1),q=r.report,states=r.states;
   let p=0,e=0;for(let i=0;i<states.length;i++){if(input[i]&&input[i]!==states[i])throw Error('non-monotone signed values');if(!input[i]){p+=states[i]===1;e+=states[i]===2;}}
   const stage={wave:index+1,input_sha256:sha256(input),signed_sha256:sha256(states),new_positive_from_signed_joins:p,new_exterior_from_signed_joins:e,triangles:q.triangles,translated_candidates:q.checked_pairs,all_credited_equalities:q.forced_equal,individual_conflicts:q.conflicts,complete_triangle_pass:q.complete,transfers:[],new_positive_from_equalities:0,new_exterior_from_equalities:0};
   if(q.conflicts.length){stages.push(stage);return {stages,outcome:'candidate contradiction',state:states};}
   for(const eq of q.equalities){const {f,g,d}=eq;let pos=0,negCount=0;for(let x=0;x<N;x++){
    const a=f*N+x,b=g*N+sub(x,d),u=states[a],v=states[b];if(u&&v&&u!==v){stage.transfers.push({...eq,discover:[x,sub(x,d),u,v]});stages.push(stage);return {stages,outcome:'candidate combined equality contradiction',state:states}}
    if(u&&!v){states[b]=u;pos+=u===1;negCount+=u===2;}else if(v&&!u){states[a]=v;pos+=v===1;negCount+=v===2}
   }if(pos+negCount)stage.transfers.push({...eq,new_inside:pos,new_outside:negCount});stage.new_positive_from_equalities+=pos;stage.new_exterior_from_equalities+=negCount;}
   stage.final_sha256=sha256(states);stages.push(stage);if(!stage.new_positive_from_equalities&&!stage.new_exterior_from_equalities)return {stages,outcome:'fixed point of within-plane signed joins and all translated common-triangle equalities',state:states};input=states;
 }
 return {stages,outcome:'budget reached with a retained larger ledger',state:input}
}
const [mode,output,ledgerPath]=process.argv.slice(2);
if(!['root','four-shorts'].includes(mode)||!output)throw Error('usage: node translated-closure.mjs root|four-shorts receipt.json [ledger.bin]');
const src=read(path.join(corpus,'short-domain/direct-census.json'));
const rooted=original(src.sample_record);
const flags=new Uint8Array(3481*N);
for(const offset of [0,1150,2300,3450]){
 const data=read(path.join(corpus,'short-domain','bare-physical-flags-'+offset+'.json')),raw=inflateSync(Buffer.from(data.flags_zlib_base64,'base64'));
 if(data.plane_start!==offset||sha256(raw)!==data.sha256||raw.length!==N*data.planes)throw Error('wrong physical block');
 flags.set(raw,offset*N);
}
const overlay=read(path.join(corpus,'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));
if(sha256(flags)!==overlay.baseline_sha256)throw Error('bare checksum');
for(const point of overlay.new_exterior_indices){if(flags[point])throw Error('overlapping overlay');flags[point]=2}
if(sha256(flags)!=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea')throw Error('point polarity checksum');

const hypotheses=mode==='root'?[246581]:[246581,1651185,1701486,1987983,2114829];
const checked=iteratePlanes(flags,rooted,hypotheses,6);
const receipt={scope:'all 3481 marked planes, marked signed closure and all potentially identical translated planes',hypotheses,outcome:checked.outcome,stages:checked.stages};
fs.writeFileSync(output,JSON.stringify(receipt)+'\n',{flag:'wx'});
if(ledgerPath)fs.writeFileSync(ledgerPath,checked.state,{flag:'wx'});
console.log(JSON.stringify({outcome:checked.outcome,stages:checked.stages.length,final_sha256:sha256(checked.state)}));
