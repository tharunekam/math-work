'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),cp=require('node:child_process');
const {makeGroups}=require('./physical-groups.cjs');
const {firstZeroFormula}=require('../first-zero-lrat/search.cjs');
function gateBlocker(rows,lookup,pattern,group,groupId,withHints=false){const gate=(i,k)=>k===0?1950:i===0?1951:140+(i-1)*13+k-1,red=new Set(pattern),assign=new Int8Array(1952),used=[];for(const k of pattern)assign[k+1]=1;
 const pp=[0];for(let i=0;i<139;i++)pp.push(pp[i]+(red.has(i)?1:0));if(pp[139]!==12)throw Error('count is not twelve');
 function enforce(c,desired){if(assign[Math.abs(desired)]===Math.sign(desired))return;
   const id=lookup.get(c.join(','));if(!id)throw Error('missing real counter rule '+c);
   let unit=0;for(const l of rows[id-1]){const v=assign[Math.abs(l)]*Math.sign(l);if(v>0)throw Error('satisfied hint');if(!v){if(unit)throw Error('not a unit');unit=l}}
   if(unit!==desired)throw Error('different forced literal');used.push(id);assign[Math.abs(desired)]=Math.sign(desired)}
 enforce([1950],1950);enforce([-1951],-1951);enforce([-gate(139,13)],-gate(139,13));
 for(let i=1;i<=139;i++){const k=pp[i],q=gate(i,k);if(red.has(i-1))enforce([-i,-gate(i-1,k-1),q],q);else enforce([-gate(i-1,k),q],q)}
 for(let i=139;i>=1;i--){const k=pp[i]+1,q=gate(i,k),lo=-gate(i-1,pp[i-1]+1);if(red.has(i-1))enforce([-i,lo,q],lo);else enforce([lo,q],lo)}
 for(const l of group){if(l>0){const i=l,k=pp[i]+1;enforce([-i,-gate(i-1,k-1),gate(i,k)],-i)}}
 for(const l of group)if(assign[Math.abs(l)]!==-Math.sign(l))throw Error('original physical exclusion fails to contradict');
 used.push(groupId);return withHints?used:used.length
}
function preparedGateBlockers(){const f=firstZeroFormula(1,true),keep=new Set(['prefix-up','increment','prefix-down','predecessor','true','false','at-most-twelve']),rows=f.rows.filter((_,i)=>keep.has(f.types[i])),lookup=new Map(rows.map((c,i)=>[c.join(','),i+1]));return {rows,lookup}}
function readInputs(){const p=path.join(__dirname,'../uniform-7258/part-000'),raw=cp.execFileSync('tar',['-xJOf',p,'./full.uniform.txt'],{maxBuffer:2000000});const h=crypto.createHash('sha256').update(raw).digest('hex');
 if(h!=='a55fb17325c2369bb961805617e3152ced23ab1eac50e0014a6ca37b493062e1')throw Error('wrong catalogue source');
 const {groups,patterns}=makeGroups(raw.toString()),dir=path.join(__dirname,'groups'),proof=fs.readdirSync(dir).sort().flatMap(f=>JSON.parse(fs.readFileSync(path.join(dir,f),'utf8')));
 const ph=crypto.createHash('sha256').update(JSON.stringify(proof)+'\n').digest('hex');if(ph!=='54868b2251b52d174c7ff36078eb5dc346c37a9702d44b4790a56ddde5a1d604')throw Error('incorrect full-domain blockers');
 return {groups,patterns,proof}}
function run(dir){const {groups,patterns,proof}=readInputs(),{rows,lookup}=preparedGateBlockers(),data=[];let n=0,min=1e9,max=0;
 for(let j=0;j<groups.length;j++)for(const i of groups[j].ids){const a=gateBlocker(rows,lookup,patterns[i],proof[j].clause,rows.length+1+j,true);data[i]=a;n+=a.length;min=Math.min(min,a.length);max=Math.max(max,a.length)}
 const raw=data.map((a,i)=>(rows.length+groups.length+1+i)+' '+patterns[i].map(k=>-k-1).join(' ')+' 0 '+a.join(' ')+' 0').join('\n')+'\n';
 const digest=crypto.createHash('sha256').update(raw).digest('hex');if(digest!=='b9cb0fd39a0378aff517d5a3533ddb8893af21ea2d9b0e872ec517cb9f09f884')throw Error('incorrect derivation');
 fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,'catalogue-blockers.lrat'),raw);const input=rows.concat(proof.map(q=>q.clause));fs.writeFileSync(path.join(dir,'count-and-original-guards.cnf'),'p cnf 1951 '+input.length+'\n'+input.map(c=>c.join(' ')+' 0').join('\n')+'\n');
 console.log(JSON.stringify({rows:rows.length,groups:groups.length,blocked:data.length,hints:n,min,max,bytes:Buffer.byteLength(raw),SHA256:digest}))}
if(require.main===module)run(process.argv[2]);module.exports={gateBlocker,preparedGateBlockers,readInputs,run};
