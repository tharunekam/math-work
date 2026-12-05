'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const helpers=require('../../build-cases.cjs');
function narrowed(parameter){
 const {h,redLeft,blue}=parameter,off=new Set(blue),raw=[],cl=[],ids=[],seen=new Set();const T=140,F=141;
 function variable(x){if(x===278)return T;if(x===h)return redLeft?T:F;if(x===277-h)return redLeft?F:T;const i=Math.min(x,277-x);return off.has(i)?F:1+i}
 for(const [len,sign] of [[3,-1],[17,1]])for(let d=1;(len-1)*d<279;d++)for(let a=0;a+(len-1)*d<279;a++){
 const c=Array.from({length:len},(_,j)=>sign*variable(a+j*d));raw.push([...new Set(c)]);if(c.includes(T)||c.includes(-F))continue;const simp=[...new Set(c.filter(v=>v!==F&&v!==-T))].sort((x,y)=>x-y),key=simp.join(',');if(!seen.has(key)){seen.add(key);cl.push(simp);ids.push(raw.length)}}
 raw.push([T],[-F]);return {raw,cl,ids}
}
function oneLRAT(parameter,helpers){const {cl,raw,ids}=narrowed(parameter),u=raw.length-1,v=raw.length,steps=[],map=new Map(ids.map((id,i)=>[i+1,id]));let conflicts=0;
 const empty=cl.findIndex(c=>c.length===0);if(empty!==-1){steps.push({c:[],h:[u,v,ids[empty]]})}else{
 const res=helpers.solveCNF(cl,139,120000);if(res.result!==20)throw Error('not complete');conflicts=res.conflicts;
 if(!res.hints){let first=new Map();for(let i=0;i<cl.length;i++)if(cl[i].length===1){const l=cl[i][0];if(first.has(-l)){steps.push({c:[],h:[u,v,first.get(-l),ids[i]]});break}first.set(l,ids[i])}if(!steps.length)throw Error('no immediate conflict')}
 else{const proof=helpers.trim(cl,res);for(const row of proof.steps){let hints=row.h.map(id=>{if(!map.has(id))throw Error('unmapped '+id);return map.get(id)});steps.push({c:row.c,h:[u,v,...hints]});map.set(row.id,raw.length+steps.length)}}}
 const db=[null,...raw];let posHints=0;for(const step of steps){const falsified=new Set(step.c);for(let i=0;i<step.h.length;i++){const k=step.h[i];if(!db[k])throw Error('bad index');let missing=null;for(const lit of db[k]){if(falsified.has(-lit))throw Error('satisfied hint');if(!falsified.has(lit)){if(missing!==null)throw Error('nonunit');missing=lit}}
 if(i+1===step.h.length){if(missing!==null)throw Error('open')}else{if(missing===null)throw Error('early');falsified.add(-missing)}posHints++}db.push(step.c)}
 if(!steps.length||steps.at(-1).c.length)throw Error('not contradiction');return{steps,rawCount:raw.length,positiveHints:posHints,conflicts}
}
function generate(k,dir){const all=JSON.parse(fs.readFileSync(path.join(__dirname,'placements.json'))),p=all[k];if(!p)throw Error('no case '+k);const r=oneLRAT(p,helpers),lines=[],packed=[];for(let i=0;i<r.steps.length;i++){const s=r.steps[i];lines.push((r.rawCount+1+i)+' '+s.c.join(' ')+' 0 '+s.h.join(' ')+' 0');packed.push('('+helpers.pack(s.c.map(x=>2*Math.abs(x)+(x<0?1:0)),9)+','+helpers.pack(s.h,20)+')')}
const bytes=lines.join('\n')+'\n',hash=crypto.createHash('sha256').update(bytes).digest('hex'),parts=[],names=[];
for(let i=0;i<packed.length;i+=80){const n='words'+i;names.push(n);parts.push('private def '+n+' : Array (Nat × Nat) := #[\n  '+packed.slice(i,i+80).join(',\n  ')+'\n]')}
const mask=p.blue.reduce((m,i)=>m|(1n<<BigInt(i)),0n);const module='GapCase'+String(k).padStart(3,'0');const lean='import SingleRawCore\n\nnamespace Green17Mirror280.Single.C'+k+'\nopen Std.Tactic.BVDecide.LRAT\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+parts.join('\n\n')+'\nprivate def steps : Array IntAction := expand #['+names.join(',')+']\ntheorem checked : (source '+p.h+' '+mask+' '+p.redLeft+').Unsat := by\n  exact check_sound steps _ (by decide +kernel)\n#print axioms checked\nend Green17Mirror280.Single.C'+k+'\n';
const meta={id:k,steps:r.steps.length,positiveHints:r.positiveHints,rawBytes:Buffer.byteLength(bytes),sha256:hash};fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,module+'.lrat'),bytes);fs.writeFileSync(path.join(dir,module+'.lean'),lean);fs.writeFileSync(path.join(dir,module+'.json'),JSON.stringify(meta,null,2)+'\n');console.log(JSON.stringify(meta));}
if(require.main===module)generate(Number(process.argv[2]),process.argv[3]);
