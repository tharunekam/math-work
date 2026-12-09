'use strict';
const fs=require('node:fs');
const path=require('node:path');
const {eightRegularHost}=require('./verify_eight_regular_hosts.js');
const {sevenSmallHosts,sevenRegularBank}=require('./verify_seven_angular_charts.js');
const {jointSeven}=require('./verify_seven_joint_coordinates.js');
const charts=require('./seven-angular-charts.json').charts;
const regularEight=[[14,113,4],[15,31,9],[16,97,70],[17,103,9],[18,37,4]].map(([n,p,g])=>({n,...eightRegularHost(n,p,g,0,2000,8,true)}));
const primes=[...Array.from({length:120},(_,i)=>i+3),191,229,419,457];
const regularSeven=[];
for(const {N,pins} of sevenSmallHosts(charts)){
 const r=sevenRegularBank(N,pins,primes,8);
 if(!r.eligible)continue;
 if(!r.closed)throw Error('an ungraded finite host '+N);
 regularSeven.push({N,pins,max:Math.max(...r.last.verified.map(t=>t.maximum)),p:r.last.p});
}
const movingSeven=[0,38].map(i=>jointSeven(charts.continuous[i],{orderCap:15,minPinnedLabels:7}));
const result={regularEight,regularSeven,movingSeven};
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'sixteen-seven-circle-receipt.json'),'utf8'));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error('census mismatch');
console.log('PASS',regularSeven.length,'seven-mark high-chord hosts,',regularEight.reduce((a,r)=>a+r.examined,0),'eight-mark high-chord orbits, moving maxima',movingSeven.map(r=>r.maximum).join(','));
