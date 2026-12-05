'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),cp=require('node:child_process');
const helpers=require('../../../../reflection/build-cases.cjs');
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
function physicalSupportFormula(red,blue=[]){const n=278,rows=[];for(let d=1;2*d<n;d++)for(let a=0;a+2*d<n;a++)rows.push([-(a+1),-(a+d+1),-(a+2*d+1)]);for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++)rows.push(Array.from({length:17},(_,i)=>1+a+i*d));for(const k of red)rows.push([2*k+1]);for(const k of blue)rows.push([-(2*k+1)]);return rows}
function makeGroups(text){const rows=text.trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number)),orbit=new Map(rows.map(x=>[x.join(','),x]));for(const r of rows){const b=r.map(x=>138-x).reverse();orbit.set(b.join(','),b)}
 const patterns=[...orbit.values()].sort((a,b)=>{for(let i=0;i<12;i++)if(a[i]!==b[i])return a[i]-b[i];return 0}),common=new Map();
 if(patterns.length!==7260)throw Error('wrong orbit');
 for(let i=0;i<patterns.length;i++){const a=patterns[i];for(let j=0;j<12;j++)for(let k=j+1;k<12;k++){const key=a.filter((_,q)=>q!==j&&q!==k).join(',');let z=common.get(key);if(!z){z=[];common.set(key,z)}z.push(i)}}
 const all=[...common].filter(x=>x[1].length>1).sort((a,b)=>b[1].length-a[1].length),used=new Set(),groups=[];
 function add(ids){const picks=ids.map(i=>patterns[i]),red=picks[0].filter(j=>picks.every(p=>p.includes(j))),blue=Array.from({length:139},(_,i)=>i).filter(j=>picks.every(p=>!p.includes(j)));groups.push({ids,red,blue});for(const i of ids)used.add(i)}
 for(const [,ids]of all){const fresh=ids.filter(i=>!used.has(i));if(fresh.length>=2)add(fresh)}
 for(let i=0;i<patterns.length;i++)if(!used.has(i))add([i]);if(groups.length!==2190)throw Error('wrong 10-point clustering');
 return {groups,patterns}
}
function sourceOnlyGroup(red,blue,budget,helpers,withTape=false){
 const base=physicalSupportFormula([],[]),truth=new Int8Array(279);
 for(const k of red)truth[2*k+1]=1;for(const k of blue)truth[2*k+1]=-1;
 const input=[],original=[],deps=[],duplicates=new Set();
 for(let i=0;i<base.length;i++){const row=base[i];
   if(row.some(l=>truth[Math.abs(l)]===Math.sign(l)))continue;
   const rest=row.filter(l=>truth[Math.abs(l)]===0).sort((a,b)=>a-b),key=rest.join(',');
   if(duplicates.has(key))continue;duplicates.add(key);input.push(rest);original.push(i+1);
   deps.push(row.filter(l=>truth[Math.abs(l)]===-Math.sign(l)))}
 const answer=helpers.solveCNF(input,278,budget);
 if(answer.result!==20)return {result:answer.result,conflicts:answer.conflicts};
 if(!answer.hints){
   const singles=new Map();let short=null;
   for(let i=0;i<input.length;i++){const row=input[i];if(!row.length){short=[i];break}if(row.length===1){if(singles.has(-row[0])){short=[singles.get(-row[0]),i];break}singles.set(row[0],i)}}
   if(!short)throw Error('missing immediate witness');answer.hints=[short.map(i=>i+1)];answer.proof=[[]]
 }
 const proof=helpers.trim(input,answer),db=[null,...base],mapping=new Map(),supports=new Map(),steps=[];let total=0;
 for(let i=0;i<input.length;i++){mapping.set(i+1,original[i]);supports.set(i+1,deps[i])}
 function replay(lemma,hints){const a=new Int8Array(279);
   for(const l of lemma){const v=Math.abs(l);if(a[v])throw Error('duplicate or opposing candidate');a[v]=-Math.sign(l)}
   for(let j=0;j<hints.length;j++){const row=db[hints[j]];if(!row)throw Error('absent original reason');let unit=0;
     for(const l of row){const v=a[Math.abs(l)]*Math.sign(l);if(v>0)throw Error('satisfied reason');if(!v){if(unit)throw Error('multiple free sites');unit=l}}
     if(j===hints.length-1){if(unit)throw Error('expected physical conflict')}else{if(!unit)throw Error('early conflict');a[Math.abs(unit)]=Math.sign(unit)}
   }}
 for(const step of proof.steps){const needed=new Set();for(const h of step.h){const d=supports.get(h);if(!d)throw Error('unknown support');for(const x of d)needed.add(x)}
   const support=[...needed].sort((a,b)=>Math.abs(a)-Math.abs(b)),c=[...step.c,...support],h=step.h.map(x=>mapping.get(x));replay(c,h);db.push(c);mapping.set(step.id,db.length-1);supports.set(step.id,support);steps.push({c,h});total+=h.length}
 const clause=steps.at(-1).c,local=clause.map(l=>Math.sign(l)*((Math.abs(l)-1)/2+1));if(local.some(x=>!Number.isInteger(x)))throw Error('wrong physical parity');
 return {result:20,conflicts:answer.conflicts,learned:steps.length,hints:total,clause:local,...(withTape?{steps}:{})}
}
function run(start,end,directory,writeRaw){const file=path.join(__dirname,'../uniform-7258/part-000'),compressed=fs.readFileSync(file);
 if(sha(compressed)!=='69a5ebd73d3cfac8535814856f42ccf1097295cfeeb36c075bd71084c7638ab1')throw Error('original archive mismatch');
 const catalogue=cp.execFileSync('tar',['-xJOf',file,'./full.uniform.txt'],{maxBuffer:2000000});
 if(sha(catalogue)!=='a55fb17325c2369bb961805617e3152ced23ab1eac50e0014a6ca37b493062e1')throw Error('original catalogue mismatch');
 const {groups,patterns}=makeGroups(catalogue.toString()),out=[];fs.mkdirSync(directory,{recursive:true});
 for(let i=start;i<Math.min(groups.length,end);i++){const g=groups[i],pr=sourceOnlyGroup(g.red,g.blue,20000,helpers,true);
   if(pr.result!==20){out.push({i,unclosed:pr,covered:g.ids.length});continue}
   const raw=pr.steps.map((s,j)=>(21461+j)+' '+s.c.join(' ')+' 0 '+s.h.join(' ')+' 0').join('\n')+'\n', {steps,...q}=pr;
   const matches=p=>q.clause.every(l=>p.includes(Math.abs(l)-1)===(l<0));
   if(!g.ids.every(k=>matches(patterns[k])))throw Error('uncovered physical pattern '+i);
   out.push({i,covered:g.ids.length,...q,bytes:Buffer.byteLength(raw),SHA256:sha(raw)});
   if(writeRaw)fs.writeFileSync(path.join(directory,'group'+i+'.lrat'),raw)
 }
 fs.writeFileSync(path.join(directory,'groups-'+start+'-'+end+'.json'),JSON.stringify(out)+'\n');return out
}
if(require.main===module)run(Number(process.argv[2]),Number(process.argv[3]),process.argv[4],process.argv.includes('--raw'));
module.exports={physicalSupportFormula,makeGroups,sourceOnlyGroup,run};
