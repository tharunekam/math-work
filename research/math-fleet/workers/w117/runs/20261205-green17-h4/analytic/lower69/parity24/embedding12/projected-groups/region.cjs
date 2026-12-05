'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const helpers=require('../../../../reflection/build-cases.cjs');
const {firstZeroFormula,rawLRAT}=require('../first-zero-lrat/search.cjs');
const {readInputs}=require('./catalogue-blockers.cjs');
function exactRegion(xs,known){const f=firstZeroFormula(1,true),types=new Set(['red','blue','prefix-up','increment','prefix-down','predecessor','window','true','false','at-most-twelve','final-blue']);const rows=f.rows.filter((_,i)=>types.has(f.types[i]));
rows.push([140+138*13+12-1]);let prev=-1;for(const x of known){for(let j=prev+1;j<x;j++)rows.push([-j-1]);rows.push([x+1]);prev=x}const picks=xs.filter(p=>known.every((x,i)=>p[i]===x));for(const p of picks)rows.push(p.map(x=>-x-1));return {rows,picks}}
function run(known,dir,cap){const {patterns}=readInputs(),local=patterns.filter(p=>!p.includes(138));if(local.length!==7258)throw Error('wrong terminal-blue catalogue');
 const {rows,picks}=exactRegion(local,known),q=rawLRAT(rows,1951,cap,helpers);if(q.outcome!==20)throw Error('region unresolved after '+q.conflicts+' conflicts, code '+q.outcome);
 const raw=q.steps.map((s,i)=>(rows.length+i+1)+' '+s.c.join(' ')+' 0 '+s.h.join(' ')+' 0').join('\n')+'\n',rec={known,profiles:picks.length,originalRows:rows.length,conflicts:q.conflicts,learned:q.steps.length,hints:q.hints,bytes:Buffer.byteLength(raw),SHA256:crypto.createHash('sha256').update(raw).digest('hex')};
 fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,'region.cnf'),'p cnf 1951 '+rows.length+'\n'+rows.map(c=>c.join(' ')+' 0').join('\n')+'\n');fs.writeFileSync(path.join(dir,'region.lrat'),raw);fs.writeFileSync(path.join(dir,'result.json'),JSON.stringify(rec,null,2)+'\n');console.log(JSON.stringify(rec))}
if(require.main===module)run(process.argv[2].split(',').map(Number),process.argv[3],Number(process.argv[4]||60000));module.exports={exactRegion,run};
