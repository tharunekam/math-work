'use strict';
const {minimal,conflicts,minimize}=require('./unit20_site_transversal.cjs');
function face(raw,n,k){const e=minimal(raw),seen=new Set(),wins=new Set();let visits=0;
 function go(active,spent,left){if(seen.has(spent))return;seen.add(spent);visits++;
 if(!active.length){if(left)throw Error('nonminimal threshold');wins.add(spent);return}if(!left)return;
 let used=0,d=0;for(const h of active)if(!(used&h)){used|=h;if(++d>left)return}
 for(let b=active[0];b;b&=b-1){let v=b&-b;go(active.filter(h=>!(h&v)),spent|v,left-1)}}
 go(e,0,k);if(!wins.size)throw Error('no minimizer');let forced=(1<<n)-1,possible=0;for(const h of wins){forced&=h;possible|=h}return {count:wins.size,forced,possible,visits}}
function report(data){const raw=conflicts(data.row,data.cap),n=data.row.length,perSite=[],forcedFrequency=Array(n).fill(0),possibleFrequency=Array(n).fill(0),protectedZeroHistogram=[];let totalMinimumRepairs=0,uniquelyRepairable=0,visitedDeletionSets=0,forcedZero=0;
 for(let x=0;x<=data.cap;x++){if(data.scores[x]===null){perSite.push(null);continue}const r=face(raw[x],n,data.scores[x]);let k=data.scores[x];
 if(r.forced&1){forcedZero++;let edges=new Set([...raw[x]].map(e=>e&~1));if(edges.has(0))throw Error('impossible anchored two elements');k=minimize(edges,n).k}
 protectedZeroHistogram[k]=(protectedZeroHistogram[k]||0)+1;totalMinimumRepairs+=r.count;uniquelyRepairable+=Number(r.count===1);visitedDeletionSets+=r.visits;
 for(let i=0;i<n;i++){if(r.forced&1<<i)forcedFrequency[i]++;if(r.possible&1<<i)possibleFrequency[i]++}perSite.push([r.count,r.forced,r.possible,k])}
 return {row:data.row,cap:data.cap,totalMinimumRepairs,uniquelyRepairable,visitedDeletionSets,forcedZero,protectedZeroHistogram,forcedFrequency,possibleFrequency,perSite};}
if(typeof module!=='undefined'&&require.main===module){const d=JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8'));console.log(JSON.stringify(report(d)))}
if(typeof module!=='undefined')module.exports={face,report};