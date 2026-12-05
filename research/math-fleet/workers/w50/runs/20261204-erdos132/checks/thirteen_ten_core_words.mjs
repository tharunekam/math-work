import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
import {makeCandidates} from "./independent_field_candidates.mjs";

function enumerateCore(pattern, solution) {
  const {candidates:cand, anchors, old, d2, embeddings:d, baseEdges} =
    makeCandidates(pattern, solution, 10, false);
  const edges=cand.map((x,i)=>cand.slice(0,i).map(y=>d2(x.p,y.p)));
  const profiles={};let spectra={}; const words=[];
  for(let i=0;i<cand.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    const present=new Set([...old,...cand[i].more,...cand[j].more,...cand[k].more,edges[i][j],edges[i][k],edges[j][k]]);
    if(present.size>7)continue;
    const hist=new Map();
    for(const e of [...baseEdges,...cand[i].row,...cand[j].row,...cand[k].row,edges[i][j],edges[i][k],edges[j][k]])hist.set(e,1+(hist.get(e)||0));
    const vals=[...baseEdges,...cand[i].row,...cand[j].row,...cand[k].row,edges[i][j],edges[i][k],edges[j][k]];
    const ep=[];for(let p=0;p<10;p++)for(let q=p+1;q<10;q++)ep.push([p,q]);
    for(let q=10;q<13;q++)for(let p=0;p<10;p++)ep.push([p,q]);
    ep.push([10,11],[10,12],[11,12]);
    const ordered=ep.map(([p,q],v)=>[p,q,vals[v]]).sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
    const pal=new Map();
    const ds=ordered.map(([p,q,t])=>{if(!pal.has(t))pal.set(t,pal.size);return pal.get(t)});
    words.push([[i,j,k],ds.reduceRight((a,d)=>8n*a+BigInt(d),0n).toString(),pal.size]);
    const counts=[...hist.values()].sort((u,v)=>u-v),name=counts.join(",");
    if(counts.reduce((u,v)=>u+v,0)!==78)throw Error("edge budget");
    const agg=profiles[name]||(profiles[name]={n:0,example:[k,j,i]});agg.n++;
    const col=counts.length;spectra[col]=(spectra[col]||0)+1;
  }
  return {embeddings:d,candidates:cand.length,anchors:anchors.length,profiles,spectra,words};
}


const [root,priorPath,dest]=process.argv.slice(2);
const read=p=>JSON.parse(readFileSync(p,"utf8"));
const patterns=read(join(root,"data/L10.json")).patterns;
const solutions=read(join(root,"data/solutions.json"));
const prior=read(priorPath), rows=[], counts={};
for(const q of prior.ten){
  const result=enumerateCore(patterns[q.pattern],solutions[q.pattern][q.orbit]);
  const sizes=[0,0];
  for(const [inds,w,colours] of result.words){
    sizes[colours-6]++;
    const freq=Array(colours).fill(0);let n=BigInt(w);
    for(let i=0;i<78;i++){const c=Number(n%8n);if(c>=colours)throw Error("label out of range");freq[c]++;n/=8n;}
    if(n || freq.some(v=>v===0) || freq.filter(v=>v<=13).length<3)throw Error("frequency bound");
    const key=freq.sort((a,b)=>a-b).join(",");counts[key]=(counts[key]||0)+1;
    rows.push([q.pattern,q.orbit,inds,w,colours]);
  }
  if(sizes[0]!==q.six||sizes[1]!==q.seven)throw Error("orbit count mismatch");
}
if(rows.length!==10099 || new Set(rows.map(r=>r[3])).size!==10099 || Object.keys(counts).length!==252 || Object.entries(counts).some(([k,v])=>v!==prior.histograms[k]))throw Error("independent histogram audit");
mkdirSync(dest,{recursive:true});
for(let lo=0;lo<rows.length;lo+=2500){
  const header=["pattern","orbit","new_indices","word_base8_le","colours"].join("\t");
  const chunk=rows.slice(lo,lo+2500).map(([p,o,ids,w,c])=>[p,o,ids.join(","),w,c].join("\t"));
  writeFileSync(join(dest,"ten-core-"+Math.floor(lo/2500)+".tsv"),[header,...chunk].join("\n")+"\n");
}
console.log(JSON.stringify({words:rows.length,histograms:Object.keys(counts).length}));
