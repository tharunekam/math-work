import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const here=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const json=name=>JSON.parse(here(name));
const records=here('../../verification/pair-sums-65-256/rows.ndjson').trim().split('\n').map(s=>JSON.parse(s));
const forms=json('forms.json'), direct=json('local-classes.json'), fixed=json('fixed-rhs-report.json');
const rows=new Map(), key=(j,i)=>j+'/'+i;
for(const r of records){
 assert(Number.isInteger(r.j)&&65<=Math.abs(r.j)&&Math.abs(r.j)<=256&&!rows.has(r.j));
 const a=r.component; assert.equal(a[1],8782); assert.equal(a[2],r.j);
 rows.set(r.j,a[0]==='local'?'original local':a[0]==='component'&&a.at(-1)===0?'empty component group':null);
}
assert.equal(rows.size,384);
const undecided=[...rows.keys()].filter(j=>!rows.get(j)).sort((a,b)=>a-b);
assert.equal(undecided.length,55);
assert.deepEqual([...new Set(forms.map(r=>r.j))].sort((a,b)=>a-b),undecided);
const blocked=new Set(direct.checks.map(r=>key(r.j,r.id)));
const fixedBlocked=new Set(fixed.filter(r=>r.retained.length===0).map(r=>key(r.j,r.id)));
for(const j of undecided){
 const ids=forms.filter(r=>r.j===j).map(r=>key(r.j,r.id));
 if(ids.every(k=>blocked.has(k)))rows.set(j,'all 2-cover congruences');
 else if(ids.every(k=>blocked.has(k)||fixedBlocked.has(k)))rows.set(j,'fixed RHS exhausted');
}
const good232=JSON.parse(here('../../verification/signed-pairs-65-256/selmer-and-good/good/8782_232.log'));
assert.equal(good232[0],'good-exclusion');assert.equal(good232[1],232);
const good72=json('../fixed-sum-descent/good72/integer-replay.json');
assert.equal(good72.j,72);assert.equal(good72.pointOrder,3);
const good67=json('good67.json');
assert.equal(good67.j,67);assert.equal(good67.affineDoubleAbscissae.join(','),'0');
for(const [j,method] of [[232,'good reduction at 17'],[72,'rank-one good reduction'],[67,'second descent at 13']]){
 assert.equal(rows.get(j),null);rows.set(j,method);
}
const remaining=[...rows.keys()].filter(j=>!rows.get(j)).sort((a,b)=>a-b);
const expected=[-251,-211,-206,-194,-171,-134,-129,-89,131,152,202,206,227,251];
assert.deepEqual(remaining,expected);
const counts={};for(const v of rows.values())counts[v??'unresolved']=(counts[v??'unresolved']??0)+1;
const total=129+384-remaining.length;
const limits=[];
for(const a of [89n,131n]){
 const H=128000000000n,N=210768n,margin=t=>6n*a*((H-a)**2n-(t+a)**2n)-(t**3n-t+N);
 let lo=0n,hi=H;
 while(lo<hi){const m=(lo+hi+1n)/2n;if(margin(m)>=0n)lo=m;else hi=m-1n;}
 const odd=lo%2n?lo:lo-1n;
 limits.push({minimumSemisum:String(a),height:String(H),lastOdd:String(odd),margin:String(margin(odd)),nextMargin:String(margin(odd+2n))});
}
console.log(JSON.stringify({outer:counts,lows:129,closedThrough256:total,remaining,limits},null,2));
