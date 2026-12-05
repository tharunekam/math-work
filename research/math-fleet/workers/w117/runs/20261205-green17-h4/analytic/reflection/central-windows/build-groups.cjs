'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const helpers=require('../build-cases.cjs');
function groupFormula(p,ends){const set=new Set(p),rows=[],cnf=[],source=[],ids=[],seen=new Set(),positive=[];const label=x=>x>=139&&x<278&&set.has(277-x)?277-x:x;const known=new Map([[278,true],...(ends?[[276,false],[277,false]]:[])]);for(const [len,sgn]of [[3,-1],[17,1]])for(let d=1;(len-1)*d<279;d++)for(let a=0;a+(len-1)*d<279;a++){const r=Array.from({length:len},(_,j)=>sgn*(label(a+j*d)+1)),c=[...new Set(r)];rows.push(c);if(c.some(v=>known.get(Math.abs(v)-1)===(v>0)))continue;const q=c.filter(l=>!known.has(Math.abs(l)-1)).sort((a,b)=>a-b),key=q.join(',');if(!seen.has(key)){seen.add(key);cnf.push(q);ids.push(rows.length);if(sgn>0)positive.push({sourceId:rows.length,a,d,sites:q.map(x=>x-1)})}}
 positive.sort((a,b)=>a.sites.length-b.sites.length||a.sourceId-b.sourceId);return {p,rows,cnf,ids,best:positive[0],widthHist:positive.reduce((count,c)=>(count[c.sites.length]=(count[c.sites.length]||0)+1,count),{})}}
function groupNarrow(ps,ends,k){const m=groupFormula(ps,ends),red=m.best.sites[k],old=m.best.sites.slice(0,k),facts=[[278,true],...(ends?[[276,false],[277,false]]:[]),...old.map(x=>[x,false]),[red,true]],repl=new Map(facts),raw=m.rows,cl=[],ids=[],seen=new Set();for(let i=0;i<m.rows.length;i++){const c=m.rows[i];if(c.some(v=>repl.get(Math.abs(v)-1)===(v>0)))continue;const q=c.filter(v=>!repl.has(Math.abs(v)-1)).sort((a,b)=>a-b),key=q.join(',');if(!seen.has(key)){seen.add(key);cl.push(q);ids.push(i+1)}}const units=[];for(let [i,b]of facts){raw.push([(i+1)*(b?1:-1)]);units.push(raw.length)}return{cl,ids,raw,units}}
function groupLRAT(ps,ends,k,helpers,budget=240000){const {cl,raw,ids,units}=groupNarrow(ps,ends,k),steps=[],map=new Map(ids.map((id,i)=>[i+1,id]));let conflicts=0;
 const empty=cl.findIndex(c=>c.length===0);if(empty!==-1){steps.push({c:[],h:[...units,ids[empty]]})}else{
 const res=helpers.solveCNF(cl,279,budget);if(res.result!==20)throw Error('not complete');conflicts=res.conflicts;
 if(!res.hints){let first=new Map();for(let i=0;i<cl.length;i++)if(cl[i].length===1){const l=cl[i][0];if(first.has(-l)){steps.push({c:[],h:[...units,first.get(-l),ids[i]]});break}first.set(l,ids[i])}if(!steps.length)throw Error('no immediate conflict')}
 else{const proof=helpers.trim(cl,res);for(const row of proof.steps){let hints=row.h.map(id=>{if(!map.has(id))throw Error('unmapped '+id);return map.get(id)});steps.push({c:row.c,h:[...units,...hints]});map.set(row.id,raw.length+steps.length)}}}
 const db=[null,...raw];let posHints=0;for(const step of steps){const falsified=new Set(step.c);for(let i=0;i<step.h.length;i++){const k=step.h[i];if(!db[k])throw Error('bad index');let missing=null;for(const lit of db[k]){if(falsified.has(-lit))throw Error('satisfied hint');if(!falsified.has(lit)){if(missing!==null)throw Error('nonunit');missing=lit}}
 if(i+1===step.h.length){if(missing!==null)throw Error('open')}else{if(missing===null)throw Error('early');falsified.add(-missing)}posHints++}db.push(step.c)}
 if(!steps.length||steps.at(-1).c.length)throw Error('not contradiction');return{steps,rawCount:raw.length,positiveHints:posHints,conflicts}
}

function runChosen(prefixBase,ps,k,ends,dir,budget=150000){
 const base=groupFormula(ps,ends),cover=base.best.sites;
 if(k<0||k>=cover.length)throw Error('case outside original 17-AP cover');
 const out=groupLRAT(ps,ends,k,helpers,budget),libs=out.steps.map((q,i)=>(out.rawCount+1+i)+' '+q.c.join(' ')+' 0 '+q.h.join(' ')+' 0').join('\n')+'\n';
 const meta={k,ends,learned:out.steps.length,hints:out.positiveHints,bytes:libs.length,conflicts:out.conflicts,rawRows:out.rawCount,sha256:crypto.createHash('sha256').update(libs).digest('hex')};
 if(dir){fs.mkdirSync(dir,{recursive:true});const prefix=prefixBase+'C'+k;fs.writeFileSync(dir+'/'+prefix+'.lrat',libs);fs.writeFileSync(dir+'/'+prefix+'.json',JSON.stringify(meta,null,2)+'\n');
 const packed=out.steps.map(s=>'('+helpers.pack(s.c.map(x=>2*Math.abs(x)+(x<0?1:0)),10)+','+helpers.pack(s.h,20)+')'),defs=[],names=[];
 for(let i=0;i<packed.length;i+=80){names.push('p'+i);defs.push('private def p'+i+' : Array (Nat × Nat) := #[\n  '+packed.slice(i,i+80).join(',\n  ')+'\n]')}
 const mask=ps.reduce((m,i)=>m|1n<<BigInt(i),0n);
 const ns='Green17Mirror280.Groups.'+prefix,lean='import GroupsSource\nnamespace '+ns+'\nopen Std.Tactic.BVDecide.LRAT Green17Mirror280.Central\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+defs.join('\n\n')+'\nprivate def steps : Array IntAction := expand10 #['+names.join(',')+']\ntheorem checked : (condition (original '+mask+' '+ends+') ['+cover.slice(0,k).join(',')+'] '+cover[k]+').Unsat := by\n  exact check_sound steps _ (by decide +kernel)\n#print axioms checked\nend '+ns+'\n';fs.writeFileSync(dir+'/'+prefix+'.lean',lean)}
 console.log(JSON.stringify(meta));return meta}
function run(start,end,k,ends,dir,budget){return runChosen('Groups'+start+'To'+end,Array.from({length:end-start+1},(_,i)=>start+i),k,ends,dir,budget)}
if(require.main===module)run(Number(process.argv[2]),Number(process.argv[3]),Number(process.argv[4]),process.argv[5]==='true',process.argv[6],Number(process.argv[7]||150000));
module.exports={groupFormula,groupNarrow,groupLRAT,runChosen,run};
