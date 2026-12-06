const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),direct=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
const n=input.n,L=input.L;assert(n===direct.N&&L===direct.L);
if(direct.local==="all"||direct.joined){console.log(JSON.stringify({n,L,covered:"scalar",exceptionalCount:0}));return;}
const bad=direct.cells.filter(v=>!v[4]);assert(bad.length>0);
const cap=Math.max(...bad.map(v=>v[1]));
let residual={...input,failures:input.failures.filter(v=>v.rawMinimum<=cap)};
const row=require("./inputs-58-60.json").records.find(v=>v.order===n),h=require("./lattice-small-high").lowerPanel(n,...input.spec,row,{onlyIngredients:true});
const f=residual.failures.map(v=>[v.rawMinimum,v.gainMinimum+1]);
const g=f.filter((v,i)=>!f.some((a,j)=>j!==i&&a[0]<=v[0]&&a[1]>=v[1]&&(a[0]<v[0]||a[1]>v[1]||j<i)));
const z=require("./exact-energy-exceptions").listCandidates(n,L,(i,j)=>[h.w2[i]*BigInt((j-i)**2),-2n*h.f[i]*BigInt(j-i)],g,+(process.argv[4]||12000));
console.log(JSON.stringify({n,L,upperRaw:cap,unresolvedLocalBins:residual.failures.length,needed:g,stats:z.stats,nodes:z.nodes,leaves:z.leaves,limited:z.limited,rows:z.rows}));
