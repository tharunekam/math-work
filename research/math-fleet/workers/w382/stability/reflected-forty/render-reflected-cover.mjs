import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';

const [certificates,output]=process.argv.slice(2);
if(!certificates||!output)throw Error('Usage: node render-reflected-cover.mjs certificates output');
mkdirSync(output,{recursive:true});
const cores=JSON.parse(readFileSync(new URL('./reflection-463.json',import.meta.url),'utf8'));
const masks=cores.map(C=>C.reduce((m,i)=>m|(1n<<BigInt(i-1)),0n));
const put=(name,content)=>writeFileSync(join(output,name+'.lean'),content);
const pad=i=>String(i).padStart(3,'0');
const ns='Erdos142Interval90.ReflectedCover';
const options='set_option maxHeartbeats 0\nset_option maxRecDepth 200000\n';
const commands=[];
put('ReflectedMasks',`import ReflectedCover\nnamespace ${ns}\ndef masks : Array Nat := #[${masks.join(', ')}]\nend ${ns}\n`);
commands.push('ReflectedMasks');
const leaves=[],covers=[];
for(let i=0;i<cores.length;i++){
 const tag=pad(i),p=JSON.parse(readFileSync(join(certificates,'core-'+tag+'.json'),'utf8'));
 if(JSON.stringify(p.sites)!==JSON.stringify(cores[i])||p.last!==p.base.length+p.steps.length-1)throw Error('Invalid ordered certificate '+i);
 const rows=p.base.map(([a,d])=>'('+String(a-1)+', '+d+')').join(', ');
 const links=p.steps.map(([a,b])=>'['+a+', '+b+']').join(', ');
 const name='ReflectedCore'+tag;leaves.push(name);
 put(name,`import ReflectedMasks
namespace ${ns}
${options}
private def packet : Packet := ⟨${masks[i]}, #[${rows}], #[${links}]⟩
private theorem ends : Ends packet := by
  unfold Ends
  decide +kernel
private theorem locations : ∀ j : Fin packet.rows.size, located packet j.val = true := by
  decide +kernel
theorem sound${tag} : Obstructs (masks[${i}]?.getD 0) := by
  change Obstructs packet.mask
  exact obstruction packet ends locations
end ${ns}
`);
}
const comb2=n=>n*(n-1)/2,comb3=n=>n*(n-1)*(n-2)/6;
for(let d=0;d<45;d++){
 const tag=pad(d),name='ReflectedHoles'+tag;covers.push(name);let proof;
 if(d<3){proof=`theorem holes${tag} : CoverageAt masks ${d} := by
  intro a b c ab bc
  have hc := c.isLt
  omega`;}
 else{
  const choices=new Array(comb3(d)).fill(-1);
  for(let c=2;c<d;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){
   const H=[a,b,c,d].reduce((m,i)=>m|(1n<<BigInt(i)),0n),k=masks.findIndex(x=>(x&H)===0n);
   if(k<0)throw Error('Uncovered physical labels');choices[a+comb2(b)+comb3(c)]=k;
  }
  if(choices.includes(-1))throw Error('Missing combinatorial rank');
  proof=`private def choices : Array Nat := #[${choices.join(', ')}]
private def choice (a b c : Nat) : Nat :=
  choices[a+b*(b-1)/2+c*(c-1)*(c-2)/6]?.getD masks.size
private theorem checked : ∀ a b c : Fin ${d}, a.val < b.val → b.val < c.val →
    ValidChoice masks (choice a.val b.val c.val) a.val b.val c.val ${d} = true := by
  decide +kernel
theorem holes${tag} : CoverageAt masks ${d} := by
  intro a b c ab bc
  exact ⟨choice a.val b.val c.val, checked a b c ab bc⟩`;
 }
 put(name,`import ReflectedMasks\nnamespace ${ns}\n${options}\n${proof}\nend ${ns}\n`);
}
commands.push(...covers,...leaves);
const top='ReflectedFourHoleTheorem';
let assembly=leaves.concat(covers).map(x=>'import '+x).join('\n')+'\nnamespace '+ns+'\n'+options;
for(const [prefix,prop,count,rule] of [['soundThrough','(fun k => Obstructs (masks[k]?.getD 0))',cores.length,'sound'],['holesThrough','(CoverageAt masks)',45,'holes']]){
 assembly+='private theorem '+prefix+'000 : Before '+prop+' 0 := before_zero _\n';
 for(let i=0;i<count;i++)assembly+='private theorem '+prefix+pad(i+1)+' : Before '+prop+' '+(i+1)+' := before_succ '+prefix+pad(i)+' '+rule+pad(i)+'\n';
}
assembly+=`/-- If only four reflected pairs are allowed to be empty, a four-term progression is present. -/
theorem progression_of_all_but_four_pairs {a b c d : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d) (room : d < 45) (s : Selection)
    (occupied : ∀ i, i < 45 → i ≠ a → i ≠ b → i ≠ c → i ≠ d →
      s i = true ∨ s (89-i) = true) : HasAP s :=
  physical_four (masks := masks) soundThrough463 holesThrough045 ab bc cd room s occupied
#print axioms progression_of_all_but_four_pairs
end ${ns}
`;
put(top,assembly);commands.push(top);writeFileSync(join(output,'modules.txt'),commands.join('\n')+'\n');
