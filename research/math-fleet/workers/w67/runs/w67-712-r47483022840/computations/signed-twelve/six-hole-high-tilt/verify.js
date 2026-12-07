
const fs=require('node:fs'),assert=require('node:assert/strict');
const json=n=>JSON.parse(fs.readFileSync(__dirname+'/'+n,'utf8'));
const {seedsFour,tiltedLayer}=require('./prelude.js'),{twoLifts}=require('./lifts.js'),{independentFirst}=require('./dual-first.js'),{independentLast}=require('./dual-last.js');
let a=seedsFour(),trace=[[4,a.length]];for(const [n,T]of [[5,6],[6,12],[7,20],[8,32],[9,47],[10,66]]){
 const z=tiltedLayer(a,T,n===10?2:null);a=z.roster;trace.push([n,z.stats]);
}assert.deepEqual(trace,json('prelude-counts.json'));assert.deepEqual(a,json('E70-H2.json'));
const shape=rows=>rows.map(x=>JSON.stringify(x)).sort();
for(const h of [2,3]){
 const p=twoLifts(10,a,h,1),alt=independentFirst(a,h),first=json('first-'+h+'.json');
 assert.deepEqual(p,first);assert.deepEqual(shape(alt.roster),shape(p.roster));
 for(let i=0;i<a.length;i++){assert.equal(alt.recs[i].legal,p.per[i].legal);assert.equal(alt.recs[i].matching,p.per[i].matching);}
 const t=twoLifts(11,p.roster,h,2);assert.deepEqual(t,json('terminal-'+h+'.json'));assert.equal(t.roster.length,0);
 if(h===2){const raw=json('dual-terminal.json');for(const [i,parent]of p.roster.entries()){const q=independentLast(parent,2);assert.deepEqual(q.stats,raw[i]);assert.equal(q.stats.k4Free,0);assert.equal(q.stats.eligible,t.per[i].matching);}}
}console.log('All 2,865 E70/H2 parents and their marked two-step restorations verified.');
