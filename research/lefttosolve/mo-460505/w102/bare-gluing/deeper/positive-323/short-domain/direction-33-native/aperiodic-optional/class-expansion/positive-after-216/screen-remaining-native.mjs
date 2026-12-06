import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,existsSync,mkdirSync} from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';

const [study0,out]=process.argv.slice(2);
if(!study0||!out)throw Error('Usage: node screen-remaining-native.mjs class-expansion output-directory');
const study=path.resolve(study0), read=p=>JSON.parse(readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex');
const {compactPrimary}=await import(pathToFileURL(path.join(study,'all-vector-190/compact-primary.mjs')));
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
const {g,bank,flags,primary}=compactPrimary(1664),N=2187,initial=Array.from({length:3481},(_,f)=>{
 const v=[];for(let x=0;x<N;x++)if(flags[f*N+x]===1)v.push(x);assert(v.length>=3&&v.length<=27);return v;});
const flagHash=sha(flags);assert.equal(flagHash,'c06ebab5b21691604ac12110697693e876b67596c67990f0c520d927144f2264');
const bankHash=sha(bank.map(r=>[r.support,r.id,...r.cells.flat()].join(' ')).join('\n')+'\n');
assert.equal(bankHash,'e705f7c22666efeeac7206b2f4feff599155d1bfdf6568dd04ce38060facd050');
const lookup=new Map(bank.map(m=>[m.support+':'+m.id,m.cells]));
const second=read(path.join(study,'../../primary-1664-native-35.json')).cases;
const roots=read(path.join(study,'remaining-after-216.json')).primary_models.find(s=>s.primary===1664).unclassified;
const stamp=new Uint32Array(N);let clock=0,joins=0;
const records=[],unresolved=[],stats={};
function inspect(original,native,prefix){
 const D=g.D.slice(),sec=second[original];assert.deepEqual(sec.unconditioned_row,[19,native]);const table=lookup.get(prefix.at(-1).join(':'));
 for(const [d,t] of [...primary,...sec.cells,...prefix.flatMap(k=>lookup.get(k.join(':')))]){assert(D[d]===-1||D[d]===t);D[d]=t;}
 const key={original,secondary_native:native,path:prefix,table};
 for(let f=0;f<3481;f++){
  const points=initial[f].slice(),steps=[];clock++;for(const p of points)stamp[p]=clock;
  for(let j=1;j<points.length;j++)for(let i=0;i<j;i++){
   const x=points[i],y=points[j],d=g.rep[g.sub(x,y)],t=D[d];if(t<0)continue;
   const z=g.sub(t,g.add(x,y));if(stamp[z]===clock)continue;
   stamp[z]=clock;points.push(z);steps.push([x,y,d,t,z]);
   if(flags[f*N+z]===2||points.length>27){
    const kind=flags[f*N+z]===2?'exterior':'capacity';joins+=steps.length;
    records.push({...key,kind,fragment:f,seed:initial[f],steps,terminal:kind==='exterior'?[z]:points});return;
   }
  }
 }
 unresolved.push([original,native,prefix]);
}
for(const [original,native] of roots){
 const dir=path.join(study,'after-153','1664-'+String(original).padStart(3,'0'));
 const root=read(path.join(dir,'root.json'));assert.deepEqual(root.native,[19,native]);assert.equal(root.primary,1664);assert.equal(root.original_case,original);
 const before=records.length,open=unresolved.length;function walk(pre,s,ids){
  assert.equal(new Set(ids).size,ids.length);
  for(const id of ids){
   const now=[...pre,[s,id]],file=path.join(dir,now.map(u=>u.join('-')).join('_')+'.json');
   if(!existsSync(file))inspect(original,native,now);
   else{const child=read(file);assert.deepEqual(child.path,now);if(child.leaf.status==='bounded'){assert(child.leaf.next?.length);walk(now,child.leaf.next_support,child.leaf.next);}}
  }
 }
 const r=root.receipt;assert.deepEqual(r.smallest_options,r.remaining_all_options[r.smallest_support]);walk([],r.smallest_support,r.smallest_options);
 stats[original]={excluded:records.length-before,unresolved:unresolved.length-open};
}
mkdirSync(out,{recursive:true});
const doc={specimen:323,condition:[1297,33],primary:1664,prior_partition:'113df1dc6626247e336905478ce4eadf2e1b829b',existing_tree_commit:'d1c70709f42be6f05393bb5625efdf7c3dc7ce31',primary_flags_sha256:flagHash,native_bank_sha256:bankHash,
 checked:records.length+unresolved.length,physical_joins:joins,exterior:records.filter(s=>s.kind==='exterior').length,capacity:records.filter(s=>s.kind==='capacity').length,by_original:stats,records,unresolved};
assert.equal(doc.checked,609);assert.equal(doc.physical_joins,5492);assert.equal(doc.exterior,307);assert.equal(doc.capacity,83);
writeFileSync(path.join(out,'verified-390.json'),JSON.stringify(doc)+'\n');writeFileSync(path.join(out,'flags.bin'),flags);
writeFileSync(path.join(out,'bank.txt'),bank.map(r=>[r.support,r.id,...r.cells.flat()].join(' ')).join('\n')+'\n');
console.log(JSON.stringify({...doc,records:records.length,unresolved:unresolved.length}));
