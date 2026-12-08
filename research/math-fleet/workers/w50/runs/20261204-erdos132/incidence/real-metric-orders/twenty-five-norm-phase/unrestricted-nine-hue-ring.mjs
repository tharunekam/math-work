import {readFileSync} from "node:fs";
import {build,search} from "./seventeen-digit-lifts.mjs";
import {forcePalette,canonRing,linearChart,metricChart} from "./ring-rhombus-palette.mjs";
const data=JSON.parse(readFileSync(new URL("eighteen-digit-nine-lifts.json",import.meta.url),"utf8"));
const palettes=data.lifts.find(x=>x.mode==="ring").feasible.map(x=>x.palette);
const T=build('ring');function findAll(n){
 const seen=new Set,full=new Map,amb=new Map,stats={nodes:0};
 for(const p of palettes)search(T,'ring',p,'any',stats,n,null,null,P=>{const id=[...P].sort((a,b)=>a-b).join();if(seen.has(id))return;seen.add(id);
 const by=Array.from({length:5},()=>new Set);for(let i=0;i<n;i++)for(let j=0;j<i;j++){const h=T[P[i]][P[j]];by[h%5].add(h);}
 if([2,3,4].some(h=>by[h].size!==2)||by[1].size<2)throw Error('unexpected underfilled bank');
 (by[1].size===3?full:amb).set(canonRing(P),P);});
 const report={n,nodes:stats.nodes,cliques:seen.size,full:full.size,ambiguous:amb.size,inconsistent:0,fullPalettes:{},ambiguousRejected:0,ambiguousPalettes:{}};
 for(const P of full.values()){const r=forcePalette(P,T);if(r.rank===9||r.ratio?.some(x=>x<=0)){report.inconsistent++;continue;}if(r.rank!==8||!r.ratio)throw Error('undetermined palette');const k=r.ratio.sort((a,b)=>a-b).join();report.fullPalettes[k]=(report.fullPalettes[k]||0)+1;}
 for(const P of amb.values()){const h=new Set();for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=T[P[i]][P[j]];if(a%5===1)h.add(a);}for(const x of h){const l=linearChart(P,T,x);if(l.rank!==n-3)throw Error('underdetermined points');const r=metricChart(P,T,x,l,false);if(!r){report.ambiguousRejected++;continue;}const k=r.palette.join();report.ambiguousPalettes[k]=(report.ambiguousPalettes[k]||0)+1;}}return report;}
const reports=[18,19,20,21,22].map(findAll);
if(reports.some((r,i)=>r.cliques!==[53392,8122,778,36,0][i]))throw Error('chart coverage');
console.log(JSON.stringify(reports,null,2));
