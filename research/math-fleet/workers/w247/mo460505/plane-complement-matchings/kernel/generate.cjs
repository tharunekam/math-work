#!/usr/bin/env node
'use strict';
const fs = require('node:fs');
const {models} = require('../models-and-word.json');
const out = process.argv[2];
const ids = Array.from({length:13},(_,i)=>i);
const coordinate = p => '['+p.join(',')+']';
const table = rows => {
  const t = ids.map(a=>ids.map(b=>a===b?a:-1));
  for (const r of rows) for(const a of r) for(const b of r)
    if(a!==b)t[a][b]=r.find(x=>x!==a&&x!==b);
  return t;
};
const compose = (p,q)=>q.map(i=>p[i]);
const power = (p,n)=>{let r=ids;while(n-- >0)r=compose(p,r);return r;};
const mix = (w,u,v)=>compose(w,compose(u,compose(w,v)));
const imports = 'set_option Elab.async false\nset_option maxHeartbeats 15000000\nset_option maxRecDepth 30000\nnamespace W247.LineCycle\n';
function emit(name, source){ fs.writeFileSync(out+'/'+name+'.lean',source+'\nend W247.LineCycle\n'); }
const type = `prelude
import Init.Data.List.Lemmas
import Init.Tactics
`+imports+`
def points : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]
def comp (p q : List Nat) := q.map (fun x => p[x]!)
def powP (p : List Nat) : Nat → List Nat
  | 0 => points
  | n+1 => comp p (powP p n)
def mixP (w u v : List Nat) := comp w (comp u (comp w v))
def lineWord (a b c : List Nat) : List Nat :=
  let w₁ := powP (comp a b) 5
  let w₂ := powP (mixP w₁ (comp c a) (comp a c)) 4
  powP (mixP w₂ (comp b a) (comp a b)) 5
def lineCycle (a b c : Nat) : List Nat := points.map (fun x =>
  if x = a then b else if x = b then c else if x = c then a else x)
def goodPair (t : List (List Nat)) (a b : Nat) : Bool :=
  let c := (t[a]!)[b]!
  decide (lineWord (t[a]!) (t[b]!) (t[c]!) = lineCycle a b c)
def goodRow (t : List (List Nat)) (a : Nat) : Bool :=
  (points.filter (fun b => b != a)).all (goodPair t a)
`+models.map((rows,k)=>'def m'+k+' : List (List Nat) := ['+table(rows).map(coordinate).join(',')+']\n').join('\n');
emit('LineCycleData',type);
const jobs=['LineCycleData'], chunks=[];
for (let k=0;k<models.length;k++){
  const t=table(models[k]);
  for(let a=0;a<13;a++){
    const name='LineCycleM'+k+'A'+String(a).padStart(2,'0'), prev=[];
    let s='prelude\nimport LineCycleData\n'+imports;
    for(let b=0;b<13;b++)if(a!==b){
      const c=t[a][b], A=coordinate(t[a]),B=coordinate(t[b]),C=coordinate(t[c]);
      const w1=power(compose(t[a],t[b]),5), W=coordinate(w1);
      const w2=power(mix(w1,compose(t[c],t[a]),compose(t[a],t[c])),4), Q=coordinate(w2);
      const th='pair_'+k+'_'+a+'_'+b;
      s+='\ntheorem '+th+' : goodPair m'+k+' '+a+' '+b+' = true := by\n';
      s+='  change decide (lineWord '+A+' '+B+' '+C+' = lineCycle '+a+' '+b+' '+c+') = true\n';
      s+='  apply decide_eq_true\n';
      s+='  have h₁ : powP (comp '+A+' '+B+') 5 = '+W+' := by decide +kernel\n';
      s+='  have h₂ : powP (mixP '+W+' (comp '+C+' '+A+') (comp '+A+' '+C+')) 4 = '+Q+' := by decide +kernel\n';
      s+='  have h₃ : powP (mixP '+Q+' (comp '+B+' '+A+') (comp '+A+' '+B+')) 5 = lineCycle '+a+' '+b+' '+c+' := by decide +kernel\n';
      s+='  simp only [lineWord, h₁, h₂, h₃]\n';prev.push(th);
    }
    s+='\ntheorem row_'+k+'_'+a+' : goodRow m'+k+' '+a+' = true := by\n';
    s+='  change '+coordinate(ids.filter(b=>b!==a))+'.all (goodPair m'+k+' '+a+') = true\n';
    s+='  simp ['+prev.join(', ')+']\n';
    emit(name,s);jobs.push(name);chunks.push(name);
  }
}
let s='prelude\n'+chunks.map(c=>'import '+c).join('\n')+'\n'+imports;
for(let k=0;k<models.length;k++){
  const th='allOrderedLinesModel'+k;
  s+='theorem '+th+' : points.all (goodRow m'+k+') = true := by\n';
  s+='  simp [points, '+ids.map(a=>'row_'+k+'_'+a).join(', ')+']\n';
  s+='#print axioms '+th+'\n';
}
emit('LineCycleAll',s);
jobs.push('LineCycleAll');
fs.writeFileSync(out+'/modules.txt',jobs.join('\n')+'\n');
