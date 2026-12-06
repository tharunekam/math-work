import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';

function generateCaseWitness(input){const pos=input.gap,points=input.points,omm=input.omitted,d=input.d,prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};if(points[0]!==0||points.at(-1)!==d||!points.slice(1).every((x,i)=>points[i]<x&&x-points[i]<=pos))throw Error('wrong walk');const rows=[];for(let q=3;q<=points.length;q+=2)if(prime(q)){let r=omm[q];if(r<0||r>=q||points.some(x=>x%q===r))throw Error('missing row '+q);rows.push([q,r])}for(let m=3;m<=points.length;m+=2)if(!rows.some(([q])=>m%q===0))throw Error('uncovered modulus '+m);const out={},ns='Fleet687.Component.Case'+pos,name='Case'+pos+'Witness',pieces=[];function emit(n,imports,body,reports){const options='set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n';out[n]={source:imports.map(n=>'import '+n).join('\n')+'\n\nnamespace '+ns+'\nopen Fleet687.Component Fleet687.Component.WitnessRows\n'+options+'\n'+body+'\n\n'+reports.map(n=>'#print axioms '+n).join('\n')+'\nend '+ns+'\n',reports:reports.map(n=>ns+'.'+n)}}const data=name+'Data',tail=JSON.stringify(points.slice(1));let dataSrc=`def witnessTail : List Nat := ${tail}\ndef witnessPoints : List Nat := 0 :: witnessTail\n`;for(let i=0;i<rows.length;i+=10){let k=i/10,chunk=rows.slice(i,i+10);dataSrc+=`def modulusRows${k} : Rows := [`+chunk.map(([a,b])=>`(${a}, ${b})`).join(', ')+']\n';pieces.push(k)}dataSrc+='def modulusRows : Rows := '+pieces.map(k=>'modulusRows'+k).join(' ++ ')+'\n';emit(data,['WitnessRows'],dataSrc,[]);for(const k of pieces){const n=name+'Rows'+String(k).padStart(2,'0');emit(n,[data],`theorem verifiedRows${k} : Sound witnessPoints modulusRows${k} :=\n  soundOfCheck (by decide +kernel)`,['verifiedRows'+k])}
const proofs = pieces.map(k => 'verifiedRows' + k);
// The list expression uses Lean's left-associative append notation.
const join = proofs.reduce((verified, next) => 'soundAppend (' + verified + ') ' + next);
const imports=pieces.map(k=>name+'Rows'+String(k).padStart(2,'0'));emit(name,imports,`theorem constructiveWitness : ∃ xs : List Nat, Walk ${pos} 0 xs ∧ ${d} ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by\n  refine ⟨witnessTail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩\n  change AvoidsOdd witnessPoints\n  have evidence : Sound witnessPoints modulusRows := ${join}\n  exact avoidsOddOfRows evidence (by decide +kernel)`,['constructiveWitness']);return{modules:out,rows:rows.length,chunks:pieces.length,points:points.length,checks:rows.length*points.length,diameter:d}}

const [original,which,manifest,output]=process.argv.slice(2);
const gap=Number(which),bytes=readFileSync(original),text=bytes.toString('utf8');
const pinned=JSON.parse(readFileSync(manifest,'utf8')).cases[which];
const sha=s=>createHash('sha256').update(s).digest('hex');
if(sha(bytes)!==pinned.original_sha256)throw Error('different original source');
function numbers(name){const regexp=new RegExp('private def '+name+' : List Nat := (\\[[^\\n]+\\])');const m=regexp.exec(text);if(!m)throw Error(name);return JSON.parse(m[1]);}
const points=[0,...numbers('tail')];
const spec=generateCaseWitness({gap,points,d:pinned.diameter,omitted:numbers('omitted')});
if(spec.points!==pinned.points||spec.rows!==pinned.prime_rows||spec.checks!==pinned.row_point_checks)throw Error('decoded statistics');
mkdirSync(output,{recursive:true});
for(const [name,row]of Object.entries(spec.modules)){
 if(sha(row.source)!==pinned.modules[name].sha256||JSON.stringify(row.reports)!==JSON.stringify(pinned.modules[name].reports))throw Error('source mismatch '+name);
 writeFileSync(join(output,name+'.lean'),row.source);
}
console.log(JSON.stringify({gap,points:spec.points,rows:spec.rows,checks:spec.checks,modules:Object.keys(spec.modules).length}));
