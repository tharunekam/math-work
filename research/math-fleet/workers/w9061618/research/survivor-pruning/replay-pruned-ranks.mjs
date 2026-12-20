import { readFileSync, mkdirSync, writeFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { originalCensus } from "./original-census.mjs";
import { sweep, adaptiveSweep, allOldColors, availableFuture, coverAtMostTwo, tailKeys } from "./completion-palette.mjs";

if(process.argv.length!==5)throw Error("usage: node replay-pruned-ranks.mjs W632.mjs RANK6.json.gz RESULTS_DIR");
const results=process.argv[4];
mkdirSync(results,{recursive:true});
const {canonical,extensions}=originalCensus(process.argv[2]);
let models=JSON.parse(gunzipSync(readFileSync(process.argv[3])).toString("utf8")).models;
const report=[];
let previousEdges=0;
function nextLayer(old, tape) {
  const next=new Map();let edges=0;
  old.forEach((p,index)=>{
    if(tape[index])return;
    for(const child of extensions(p)){
      const [key,model]=canonical(child);next.set(key,model);edges++;
    }
  });
  return {models:[...next.values()],edges};
}
for(let rank=6;rank<=9;rank++){
  const fixed=sweep(models),adaptive=adaptiveSweep(models,fixed.tape,false);
  const hard=models.filter(p=>p.reduce((x,y)=>x|y,0)===4095&&!allOldColors(p,()=>true));
  const row={rank,models:models.length,previousEdges,fullSupportHard:hard.length,
             singleColoringProof:fixed.stats,adaptiveProof:adaptive.stats};
  report.push(row);
  if(rank<9){
    const output=nextLayer(models,fixed.tape);
    models=output.models;previousEdges=output.edges;
    continue;
  }
  const closed=fixed.tape.map(Boolean);
  for(const [i] of adaptive.positive)closed[i]=true;
  const target=adaptiveSweep(models,closed,true);
  row.additionalFullSupportProof=target.stats;
  for(const [i] of target.positive)closed[i]=true;
  const rootStats={parents:0,raw1:0,raw2:0,norm1:0,norm2:0,parentsWithChildren:0};
  const ten=new Map(),eleven=new Map();
  for(let i=0;i<models.length;i++) {
    if(closed[i])continue;
    rootStats.parents++;
    const p=models[i],spec=availableFuture(p);
    if(!spec.limit||!spec.candidates.length)continue;
    const {uncovered}=coverAtMostTwo(p,spec,true);
    const r=tailKeys(p,uncovered,spec.candidates);
    rootStats.raw1+=r.raw1;rootStats.raw2+=r.raw2;
    rootStats.norm1+=r.single.length;rootStats.norm2+=r.double.length;
    if(r.raw1||r.raw2)rootStats.parentsWithChildren++;
    for(const x of r.single){const [key,model]=canonical([...p,x]);ten.set(key,model);}
    for(const [x,y] of r.double){const [key,model]=canonical([...p,x,y]);eleven.set(key,model);}
  }
  row.hardPhysicalCompletions=rootStats;
  row.rankTenHard=ten.size;row.rankElevenHard=eleven.size;
  for(const [rank,table] of [[10,ten],[11,eleven]]) {
    const serialized=[...table.values()].map(rs=>rs.join(" ")).sort().join("\n")+"\n";
    writeFileSync(results+"/rank-"+rank+"-models.txt",serialized);
  }
}
console.log(JSON.stringify(report,null,2));
