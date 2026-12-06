#!/usr/bin/env node
'use strict';
const fs = require('node:fs');
const input = fs.readFileSync(process.argv[2], 'utf8');
const output = process.argv[3];
const namespace = 'W247.FourSevenOrbits';
const table = input.match(/def planes : List \(List Nat\) := (\[[\s\S]*?\n\])/);
if (!table) throw Error('plane data not found');
const planes = JSON.parse(table[1]);
if (planes.length!==56 || planes.some(r=>r.length!==13)) throw Error('plane count');
const names = planes.map((r,i)=>'planeRow'+String(i).padStart(2,'0'));
const definitions = names.map((n,i)=>'def '+n+' : List Nat := '+JSON.stringify(planes[i])+'\n').join('');
const planeList = 'def planes : List (List Nat) := ['+names.join(', ')+']\n\n';
const from = name => { const i=input.indexOf(name); if(i<0)throw Error(name); return i; };
const data = input.slice(0,from('theorem idempotent')) + definitions + '\n' + planeList +
  input.slice(from('def isClosedThirteen'),from('theorem certifiedPlanes')) +
  input.slice(from('def enlarge'),from('theorem allMarkedTriples')) + '\nend '+namespace+'\n';
const modules = [];
function write(name,content) {
  fs.writeFileSync(output+'/'+name+'.lean',content);
  modules.push(name);
}
function wrap(imports,body) {
  return imports.map(n=>'import '+n).join('\n')+'\n\nnamespace '+namespace+
    '\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\n'+body+'\nend '+namespace+'\n';
}
write('FourSevenData',data);
const rows=[];
for(let i=0;i<133;i++) {
  const m='FourSevenRow'+String(i).padStart(3,'0');
  const p='(⟨'+i+', by decide⟩ : Point)';
  write(m,wrap(['FourSevenData'],
    'theorem commRow'+i+' : ∀ b : Point, op '+p+' b = op b '+p+' := by decide +kernel\n'+
    'theorem steinerRow'+i+' : ∀ b : Point, op '+p+' (op '+p+' b) = b := by decide +kernel\n'));
  rows.push(m);
}
const checks=[];
for(let i=0;i<56;i++){
  const m='FourSevenPlane'+String(i).padStart(2,'0');
  write(m,wrap(['FourSevenData'],'theorem planeClosed'+i+' : isClosedThirteen '+names[i]+' = true := by decide +kernel\n'));
  checks.push(m);
}
const axes=[0,14,15,16];
for(const a of axes) {
  const m='FourSevenAxis'+a;
  write(m,wrap(['FourSevenData'],'theorem goodAxis'+a+' : certifiesAxis '+a+' = true := by decide +kernel\n'));
  checks.push(m);
}
function cases(name, statement, row) {
  let body='theorem '+name+' : '+statement+' := by\n  intro a b\n  match a with\n';
  for(let i=0;i<133;i++) body+='  | ⟨'+i+', _⟩ => exact '+row+i+' b\n';
  return body+'  | ⟨n + 133, h⟩ => omega\n\n';
}
const named = ['idempotent','commutative','steiner','certifiedPlanes','allMarkedTriples'];
let master='theorem idempotent : ∀ a : Point, op a a = a := by decide +kernel\n\n';
master+=cases('commutative','∀ a b : Point, op a b = op b a','commRow');
master+=cases('steiner','∀ a b : Point, op a (op a b) = b','steinerRow');
master+='theorem certifiedPlanes : planes.length = 56 ∧ planes.Nodup ∧ planes.all isClosedThirteen = true := by\n';
master+='  refine ⟨by decide +kernel, by decide +kernel, ?_⟩\n';
master+='  simp [planes, '+names.map((_,i)=>'planeClosed'+i).join(', ')+']\n\n';
master+='theorem allMarkedTriples : [0,14,15,16].all certifiesAxis = true := by\n  simp ['+axes.map(a=>'goodAxis'+a).join(', ')+']\n';
for(const n of named) master+='#print axioms '+n+'\n';
write('FourSevenOrbits',wrap(rows.concat(checks),master));
fs.writeFileSync(output+'/modules.txt',modules.join('\n')+'\n');
