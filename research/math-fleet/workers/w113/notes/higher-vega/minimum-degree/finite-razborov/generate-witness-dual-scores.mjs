import {readFileSync} from 'node:fs';
const tree=JSON.parse(readFileSync(new URL('./neighbor-branch-trees.json',import.meta.url),'utf8'));
function generate(trees) {
 const S=[385,770,548,104,208],B=Array.from({length:11},(_,i)=>'b'+i),leafs=[],masks=new Set();
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const [k,c]of trees.cases.entries()){const T=c.directions.map(i=>S[i]);T.forEach(m=>masks.add(m));
 function visit(t,ex,yes,path){if('i'in t){const{i,a}=t;masks.add(a);visit(t.no,ex.map((z,j)=>i===j?[...z,a]:z),yes,path+'0');visit(t.yes,ex,[...yes,[i,a]],path+'1');return;}
   const v=t.coefficients,K=2*v.reduce((x,y)=>x+y,0),M=K*t.cap[0]/t.cap[1]; if(!Number.isSafeInteger(M))throw Error('bound');
   const cond=T.map((m,i)=>['(avoid'+m+' p)',...ex[i].map(a=>'!(exact'+a+' p)')].join(' && '));
   const terms=B.map(b=>'p.'+b).concat(cond.map(s=>'('+s+')'),yes.map(([i,a])=>'('+cond[i]+' || avoid'+a+' p)'));
   leafs.push({name:'c'+k+'p'+path,terms:terms.map((s,i)=>v[i]?`${(i<11+T.length?2:1)*v[i]} * count ${s}`:null).filter(Boolean),M,K,U:c.max});
 }visit(c.tree,T.map(()=>[]),[],'');}
 let src=`prelude
import FiveHardGuard

/-! The incidence scores of every terminal in the four physical witness-neighbor
trees. Each field of Input is adjacency to one of the eleven marked vertices. -/
namespace W113.WitnessDualScores
open W113.FiveHardGuard
set_option maxHeartbeats 0
set_option maxRecDepth 30000

structure Input where
${B.map(b=>'  '+b+' : Bool').join('\n')}

def permitted (p : Input) : Bool :=
  legal ${B.map(b=>'p.'+b).join(' ')}

`;
 for(const m of [...masks].sort((a,b)=>a-b)){
 src+=`def avoid${m} (p : Input) : Bool := ${B.filter((b,i)=>m>>i&1).map(b=>'!p.'+b).join(' && ')}\n`;
 src+=`def exact${m} (p : Input) : Bool := ${B.map((b,i)=>(m>>i&1?'':'!')+'p.'+b).join(' && ')}\n`;}
 src+=`\ninductive Leaf where\n`+leafs.map(l=>'  | '+l.name).join('\n')+'\n';
 src+=`\ndef score (leaf : Leaf) (p : Input) : Nat :=\n  match leaf with\n`+leafs.map(l=>'  | .'+l.name+' => '+l.terms.join(' + ')).join('\n')+'\n';
 for(const [field,out]of [['M','ceiling'],['K','degreeMultiplier']])src+=`\ndef ${out} : Leaf → Nat\n`+leafs.map(l=>'  | .'+l.name+' => '+l[field]).join('\n')+'\n';
 src+=`\ndef valid (leaf : Leaf) (p : Input) : Bool := decide (score leaf p ≤ ceiling leaf)\n`;
 src+=`\ndef checkRow (p : Input) : Bool :=\n  given (permitted p)\n    (`+leafs.map(l=>'both (valid .'+l.name+' p) (').join('')+'true'+')'.repeat(leafs.length)+')\n';
 const args=B.join(' '),args2='⟨'+B.join(', ')+'⟩';
 src+=`\ndef sweep (b0 b1 b2 : Bool) : Bool :=\n  `+B.slice(3).map(b=>'all fun '+b+' => ').join('')+`checkRow ${args2}\n`;
 for(let k=0;k<8;k++)src+=`theorem sweep${k} : sweep ${[0,1,2].map(i=>(k>>i)&1?'true':'false').join(' ')} = true := rfl\n`;
 src+=`\ntheorem sweep_all (b0 b1 b2 : Bool) : sweep b0 b1 b2 = true := by\n  cases b0 <;> cases b1 <;> cases b2\n`+[0,4,2,6,1,5,3,7].map(k=>'  · exact sweep'+k).join('\n')+'\n';
 src+=`\ntheorem profile_row (${args} : Bool) : checkRow ${args2} = true := by\n`;
 for(let i=3;i<11;i++)src+='  have h'+i+' := pick (fun '+B[i]+' => '+B.slice(i+1).map(b=>'all fun '+b+' => ').join('')+'checkRow '+args2+') '+(i===3?'(sweep_all b0 b1 b2)':'h'+(i-1))+' '+B[i]+'\n';src+='  exact h10\n';
 src+=`\ntheorem leaf_bound (p : Input) (hp : permitted p = true) (leaf : Leaf) : score leaf p ≤ ceiling leaf := by\n  cases p with\n  | mk ${args} =>\n    have ok0 := strip _ _ (profile_row ${args}) hp\n`;
 for(let j=1;j<leafs.length;j++)src+=`    have ok${j} := right _ _ ok${j-1}\n`;
 src+=`    cases leaf with\n`+leafs.map((l,i)=>'    | '+l.name+' => exact of_decide_eq_true (left _ _ ok'+i+')').join('\n')+'\n';
 src+=`\ndef thresholdNum : Leaf → Nat\n`+leafs.map(l=>'  | .'+l.name+' => '+l.U[0]).join('\n')+'\n';
 src+=`\ndef thresholdDen : Leaf → Nat\n`+leafs.map(l=>'  | .'+l.name+' => '+l.U[1]).join('\n')+'\n';
 src+=`\ntheorem ratios (l : Leaf) : ceiling l * thresholdDen l ≤ degreeMultiplier l * thresholdNum l := by\n  cases l <;> decide\n\n#print axioms W113.WitnessDualScores.leaf_bound\n#print axioms W113.WitnessDualScores.ratios\nend W113.WitnessDualScores\n`;
 return src;
}
process.stdout.write(generate(tree));
