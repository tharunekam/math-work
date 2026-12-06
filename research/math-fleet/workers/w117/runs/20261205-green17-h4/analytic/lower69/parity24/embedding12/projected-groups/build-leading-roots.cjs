'use strict';
const fs=require('node:fs'),path=require('node:path');
function write(dir,n,s){fs.writeFileSync(path.join(dir,n+'.lean'),s)}
function build(dir){const records=[];
 for(const [a,b] of [[16,33],[15,32]]){const pair='Leading'+a+'X'+b,children=[];
  for(let j=b+1;j<=b+17;j++){const code='ExternalCase'+a+'X'+b+'X'+j,ns='Green17FirstZero.External.'+code,leaf='Leaf'+code;children.push({j,ns,leaf});
   write(dir,leaf,'import Proof'+code+'\nimport MergeCatalogueRegions\nnamespace '+ns+'\nopen Green17FirstZero.Region\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nprivate theorem admissible : alternatives.all (fun p=>((decide (p.length=12) && decide p.Nodup) && p.all (fun i=>decide (i<139))))=true := by decide +kernel\ntheorem classifies : CoversRegion alternatives known := by\n  intro g loc count endBit pref\n  apply classification known alternatives checked (by decide) _ g loc count endBit pref\n  intro p inside\n  obtain ⟨h,bounds⟩:=Bool.and_eq_true.mp (List.all_eq_true.mp admissible p inside)\n  obtain ⟨len,nd⟩:=Bool.and_eq_true.mp h\n  exact ⟨of_decide_eq_true len,of_decide_eq_true nd,fun i im=>of_decide_eq_true (List.all_eq_true.mp bounds i im)⟩\n#print axioms classifies\nend '+ns+'\n');
  }
  let s=children.map(q=>'import '+q.leaf).join('\n')+'\nnamespace Green17FirstZero.Region.'+pair+'\nopen Green17Embed12.Catalogue\ndef parts : List (List (List Nat)) := ['+children.map(q=>q.ns+'.alternatives').join(',')+']\ndef profiles : List (List Nat) := parts.flatten\n';
  for(let i=0;i<children.length;i++){const q=children[i];s+='private theorem member'+q.j+' : '+q.ns+'.alternatives∈parts := by\n  unfold parts\n';for(let k=0;k<i;k++)s+='  apply List.mem_cons_of_mem\n';s+='  exact List.mem_cons.mpr (Or.inl rfl)\n'}
  s+='theorem classifies : CoversRegion profiles ['+a+','+b+'] := by\n  apply merge_next profiles ['+a+','+b+'] '+b+' (by decide) (by decide) (by intro x h;simp at h;omega)\n  intro j lower upper\n  have casesJ : '+children.map(q=>'j='+q.j).join(' ∨ ')+' := by omega\n  rcases casesJ with '+children.map(()=>'rfl').join('|')+'\n';
  for(const q of children){s+='  · intro g loc count tail prefix\n    obtain ⟨p,inside,h⟩:='+q.ns+'.classifies g loc count tail prefix\n    exact ⟨p,List.mem_flatten.mpr ⟨'+q.ns+'.alternatives,member'+q.j+',inside⟩,h⟩\n'}
  s+='#print axioms classifies\nend Green17FirstZero.Region.'+pair+'\n';write(dir,pair,s);records.push({pair,children})
 }return records}
if(require.main===module)build(process.argv[2]);module.exports={build};
