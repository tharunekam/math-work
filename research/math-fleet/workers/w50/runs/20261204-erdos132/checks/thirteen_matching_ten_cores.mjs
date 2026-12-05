import {readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {makeCandidates} from "./independent_field_candidates.mjs";

function criticalNine(pattern, solution) {
  const {candidates:cand, anchors, old, d2, embeddings:d, baseEdges} =
    makeCandidates(pattern, solution, 9, true);
  const targets=new Map();
  cand.forEach((z,i)=>{
    for(const label of z.more){
      if(z.row.filter(x=>x===label).length!==1)continue;
      if(!targets.has(label))targets.set(label,[]);
      targets.get(label).push(i);
    }
  });
  let tried=0,legal=0,maximum=0; const hits=[]; const histograms={}; const records=[];
  for(const [missing,group] of targets){
    maximum=Math.max(maximum,group.length);
    for(let a=0;a<group.length;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let e=0;e<c;e++){
      const ids=[group[e],group[c],group[b],group[a]],rows=ids.map(i=>cand[i]);
      tried++;
      if(new Set(rows.map(z=>z.row.indexOf(missing))).size!==4)continue;
      const complete=[...baseEdges,...rows.flatMap(z=>z.row)];
      for(let i=0;i<4;i++)for(let j=0;j<i;j++)complete.push(d2(rows[i].p,rows[j].p));
      if(complete.length!==78)throw Error("thirteen-site edge total");
      const hist=new Map();for(const value of complete)hist.set(value,1+(hist.get(value)||0));
      if(hist.size!==7||hist.get(missing)!==4)continue;
      legal++;
      const coords=[];
      for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)coords.push([i,j]);
      for(let i=9;i<13;i++)for(let j=0;j<9;j++)coords.push([j,i]);
      for(let i=0;i<4;i++)for(let j=0;j<i;j++)coords.push([j+9,i+9]);
      const ls=coords.map(([i,j],k)=>[i,j,complete[k]]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
      const digits=new Map(); const word=ls.map(([i,j,col])=>{if(!digits.has(col))digits.set(col,digits.size);return digits.get(col)});
      let maskWitness=0,coreCount=0;
      for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++){
        const mask=(1<<i)|(1<<j)|(1<<k);let palette=0;
        ls.forEach(([x,y,c],n)=>{if(!((1<<x|1<<y)&mask))palette|=1<<word[n]});
        if(palette!==127){coreCount++;if(!maskWitness)maskWitness=mask;}
      }
      const packed=word.reduceRight((a,k)=>8n*a+BigInt(k),0n);
      records.push([ids,packed.toString(),digits.get(missing),maskWitness,coreCount]);
      const profile=[...hist.values()].sort((x,y)=>x-y).join(",");
      histograms[profile]=(histograms[profile]||0)+1;
      if([...hist.values()].sort((x,y)=>x-y).join(",")==="4,4,14,14,14,14,14")
        hits.push({ids,histogram:[...hist.values()]});
    }
  }
  return {embeddings:d,candidates:cand.length,anchors:anchors.length,targetCount:targets.size,maximum,tried,legal,hits,histograms,records};
}



const [root,priorFile,dest]=process.argv.slice(2);
const read=(p)=>JSON.parse(readFileSync(p,"utf8"));
const data=read(join(root,"certificates/L9.json"));
const sols=read(join(root,"fifteen/solutions9.json"));
const prior=read(priorFile);
const results=["pattern\torbit\tnew_indices\tword_base8_le\tomitted_matching_colour\tdeleted_vertex_mask\tten_cores\tmissing_core_colour"];
for(const q of prior.nine){
  const r=criticalNine(data.patterns[q.pattern],sols.by_pattern[q.pattern].solutions[q.orbit]);
  if(r.legal!==q.legal || r.tried!==q.tried || r.hits.length!==q.hits)throw Error("disagreement at "+q.pattern);
  for(const [ids,word,col,mask,count] of r.records){
    if(mask===0)throw Error("no ten-core");
    let n=BigInt(word),palette=0;
    for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){
      const digit=Number(n%8n);n/=8n;
      if(!((1<<i|1<<j)&mask))palette|=1<<digit;
    }
    const absent=[0,1,2,3,4,5,6].find(c=>(palette&(1<<c))===0);
    if(absent===undefined || n!==0n)throw Error("invalid packed certificate");
    results.push([q.pattern,q.orbit,ids.join(","),word,col,mask,count,absent].join("\t"));
  }
}
writeFileSync(dest,results.join("\n")+"\n");
console.log("verified labelled extensions",results.length-1);
