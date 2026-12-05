'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const helpers=require('../../../../reflection/build-cases.cjs');
const {sourceOnlyGroup,physicalSupportFormula}=require('./physical-groups.cjs');
const {readInputs}=require('./catalogue-blockers.cjs');
function bindGroups(proofs,coordinates,geometric,keep=true){const count=proofs.length,rows=geometric.map(r=>r.slice()),sourceN=rows.length;const sel=coords=>279+coords;
 const selectorRow=rows.push(Array.from({length:count},(_,k)=>sel(k))),selectors=[];
 function whole(l){return Math.sign(l)*(2*(Math.abs(l)-1)+1)}
 const implications=[];
 for(let i=0;i<count;i++){const ids=[];for(const l of coordinates[i])ids.push(rows.push([-sel(i),-whole(l)]));implications.push(ids)}
 const initial=rows.length,db=[null,...rows],actions=[];let hints=0;
 function step(c,h){const a=new Int8Array(279+count);
   for(const l of c){if(a[Math.abs(l)])throw Error('redundant learned literal');a[Math.abs(l)]=-Math.sign(l)}
   for(let i=0;i<h.length;i++){const row=db[h[i]];if(!row)throw Error('unknown reason '+h[i]);
     let u=0;for(const l of row){const v=a[Math.abs(l)]*Math.sign(l);if(v>0)throw Error('satisfied input');if(!v){if(u)throw Error('unresolved reason');u=l}}
     if(i+1===h.length){if(u)throw Error('expected contradiction')}else{if(!u)throw Error('expected unique unit');a[Math.abs(u)]=Math.sign(u)}}
   hints+=h.length;db.push(c);actions.push({c,h});return db.length-1}
 for(let i=0;i<count;i++){const offset=db.length-1;
  for(const p of proofs[i])step(p.c,p.h.map(h=>h<=sourceN?h:offset+h-sourceN));
  const result=coordinates[i].map(whole);if(db.at(-1).join(',')!==result.join(','))throw Error('different physical exclusion');
  selectors.push(step([-sel(i)],[...implications[i],db.length-1]))
 }
 step([],[...selectors,selectorRow]);return {initial,learned:actions.length,hints,rows:keep?rows:[],actions:keep?actions:[]}}
function planBlocks(info){const blocks=[];let lo=0,w=0;for(let i=0;i<info.length;i++){if(i>lo&&(w+info[i].learned>4800||i-lo>=72)){blocks.push([lo,i]);lo=i;w=0}w+=info[i].learned}if(lo<info.length)blocks.push([lo,info.length]);return blocks}

function build(id,dir){const {groups,proof}=readInputs(),plan=planBlocks(proof),[lo,hi]=plan[id],picked=groups.slice(lo,hi),answers=picked.map(g=>sourceOnlyGroup(g.red,g.blue,20000,helpers,true));const cs=answers.map(p=>p.clause),ar=bindGroups(answers.map(q=>q.steps),cs,physicalSupportFormula([],[]));
 if(cs.some((c,i)=>c.join(',')!==proof[lo+i].clause.join(',')))throw Error('wrong group table');
 const raw=ar.actions.map((a,j)=>(ar.initial+1+j)+' '+a.c.join(' ')+' 0 '+a.h.join(' ')+' 0').join('\n')+'\n';
 const receipt={batch:id,lo,hi,initial:ar.initial,learned:ar.learned,hints:ar.hints,profiles:proof.slice(lo,hi).reduce((n,x)=>n+x.covered,0),bytes:Buffer.byteLength(raw),SHA256:crypto.createHash('sha256').update(raw).digest('hex')};const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'select-batches.json'),'utf8'))[id];
 if(JSON.stringify(receipt)!==JSON.stringify(expected))throw Error('signed corpus mismatch');
 fs.mkdirSync(dir,{recursive:true});const write=(n,v)=>fs.writeFileSync(path.join(dir,n),v);write('receipt.json',JSON.stringify(receipt,null,2)+'\n');
 write('source.cnf','p cnf '+(278+cs.length)+' '+ar.initial+'\n'+ar.rows.map(c=>c.join(' ')+' 0').join('\n')+'\n');write('select.lrat',raw);
 const setName='SelectSet'+id,proofName='SelectProof'+id,rootName='SelectOriginal'+id,ns='Green17Projected.Batch'+id;
 write(setName+'.lean','import SelectRaw\nnamespace '+ns+'\ndef cubes : List (List Int) := [\n  '+cs.map(c=>'['+c.join(',')+']').join(',\n  ')+'\n]\nend '+ns+'\n');
 const packed=ar.actions.map(a=>'('+helpers.pack(a.c.map(x=>2*Math.abs(x)+(x<0?1:0)),12)+','+helpers.pack(a.h,20)+')'),names=[],defs=[];
 for(let i=0;i<packed.length;i+=64){names.push('p'+i);defs.push('private def p'+i+' : Array (Nat × Nat) := #[\n  '+packed.slice(i,i+64).join(',\n  ')+'\n]')}
 write(proofName+'.lean','import '+setName+'\nnamespace '+ns+'\nopen Std.Tactic.BVDecide.LRAT\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'+defs.join('\n\n')+'\nprivate def tape : Array IntAction := expand #['+names.join(',')+']\ntheorem checked : (source cubes).Unsat := by\n  exact check_sound tape _ (by decide +kernel)\n#print axioms checked\nend '+ns+'\n');
 write(rootName+'.lean','import '+proofName+'\nimport SelectMeaning\nnamespace '+ns+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nprivate theorem physical : ∀j : Fin cubes.length,(cubes[j.val]?.getD []).all (fun l => decide (cell l<278))=true := by decide +kernel\ntheorem original (f : Nat → Bool) (m : Green17Embed12.Coloring f) (j : Fin cubes.length) : ¬Matches f (cubes[j.val]?.getD []) := by\n  apply original_exclusions cubes checked f m j.val j.isLt\n  intro l mem\n  exact of_decide_eq_true (List.all_eq_true.mp (physical j) l mem)\n#print axioms original\nend '+ns+'\n');
 write('DumpSelect.lean','import '+setName+'\ndef main : IO Unit := do\n  for c in (Green17Projected.source '+ns+'.cubes).clauses do\n    let values:=c.map fun x => (if x.2 then "" else "-")++toString (x.1+1)\n    IO.println (String.intercalate " " (values++["0"]))\n');
 console.log(JSON.stringify(receipt))}
if(require.main===module)build(Number(process.argv[2]),process.argv[3]);module.exports={bindGroups,planBlocks,build};
