'use strict';
const fs=require('node:fs'),path=require('node:path'),readline=require('node:readline'),{once}=require('node:events');
const {parseLearned}=require('./strict-lrat.cjs'),{readInputs}=require('./catalogue-blockers.cjs');
const {pack}=require('../../../../reflection/build-cases.cjs');
async function emit(label,directory,distinct=false){const spectrum=/^width(84|93|115|124)$/.exec(label), corner=label==='corner139',pure=label==='pure133',name='External'+(spectrum?'Width'+spectrum[1]:corner?'Corner139':pure?'Floor133':'Case'+label.split('-').join('X')),ns='Green17FirstZero.External.'+name;
 const inputName=distinct?'Input'+name:'Instance',kernelName=distinct?'Proof'+name:'Kernel';
 let definitions='',expression;
 if(spectrum)expression='Green17FirstZero.SharpInterval.source '+spectrum[1]+' '+({84:6,93:7,115:9,124:10})[spectrum[1]];else if(corner)expression='Green17FirstZero.Boundary.source';else if(pure)expression='Green17FirstZero.Floor133.source';else{const known=label.split('-').map(Number),{patterns}=readInputs(),accepted=patterns.filter(p=>!p.includes(138)&&known.every((x,i)=>p[i]===x));definitions+='def known : List Nat := ['+known.join(',')+']\ndef alternatives : List (List Nat) := [\n  '+accepted.map(p=>'['+p.join(',')+']').join(',\n  ')+'\n]\n';expression='Green17FirstZero.Region.source known alternatives'}
 const write=(n,t)=>fs.writeFileSync(path.join(directory,n),t);
 write(inputName+'.lean','import '+(spectrum?'SharpIntervalRaw':corner?'BoundaryRaw':pure?'Floor133Raw':'RegionRaw')+'\nnamespace '+ns+'\n'+definitions+'def input : Std.Sat.CNF Nat := '+expression+'\nend '+ns+'\n');
 write('DumpNativeInput.lean','import '+inputName+'\ndef main : IO Unit := do\n  for c in '+ns+'.input.clauses do\n    let v:=c.map fun l=>(if l.2 then "" else "-")++toString (l.1+1)\n    IO.println (String.intercalate " " (v++["0"]))\n');
 const out=fs.createWriteStream(path.join(directory,kernelName+'.lean'));async function push(s){if(!out.write(s))await once(out,'drain')}
 await push('import '+inputName+'\nimport ExternalRaw\nnamespace '+ns+'\nopen Std.Tactic.BVDecide.LRAT\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n');
 const blocks=[];let literals=[];async function flush(){if(!literals.length)return;const key='p'+blocks.length;blocks.push(key);await push('private def '+key+' : Array (Nat × Nat) := #[\n  '+literals.join(',\n  ')+'\n]\n');literals=[]}
 for await (const ln of readline.createInterface({input:fs.createReadStream(path.join(directory,'strict.lrat')),crlfDelay:Infinity})){const q=parseLearned(ln);if(!q)continue;literals.push('('+pack(q.c.map(x=>2*Math.abs(x)+(x<0?1:0)),12)+','+pack(q.h,24)+')');if(literals.length===80)await flush()}
 await flush();await push('private def trace : Array IntAction := Green17FirstZero.External.program #['+blocks.join(',')+']\ntheorem checked : input.Unsat := by\n  exact check_sound trace _ (by decide +kernel)\n#print axioms checked\nend '+ns+'\n');out.end();await once(out,'finish');write('module-names.json',JSON.stringify({inputName,kernelName,ns})+'\n')}
if(require.main===module)emit(process.argv[2],process.argv[3],process.argv.includes('--distinct')).catch(e=>{console.error(e);process.exitCode=1});module.exports={emit};
