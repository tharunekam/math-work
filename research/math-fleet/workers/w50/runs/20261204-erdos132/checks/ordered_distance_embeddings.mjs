import {readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";

function orderedEmbeddings(nine,ten,nineWords,tenWords,frames,frameSigns){
  const abs=v=>v<0n?-v:v;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r}return a}
  function rational(a,b=1n){if(!b)throw Error("zero denominator");if(b<0n){b=-b;a=-a}const g=gcd(a,b);return [a/g,b/g]}
  function parse(s){const [a,b="1"]=String(s).split("/");return rational(BigInt(a),BigInt(b))}
  const add=([a,b],[c,d])=>rational(a*d+b*c,b*d);
  const subtract=([a,b],[c,d])=>rational(a*d-b*c,b*d);
  const textq=([a,b])=>b===1n?String(a):a+"/"+b;
  function trim(p){while(p.length&&p.at(-1)===0n)p.pop();return p}
  function primitive(p){p=trim(p);if(!p.length)return p;const g=p.reduce(gcd,0n);return p.map(v=>v/g)}
  function difference(p,q){let f=Array.from({length:Math.max(p.length,q.length)},(_,i)=>subtract(p[i]||[0n,1n],q[i]||[0n,1n]));let d=f.reduce((m,[,b])=>m/gcd(m,b)*b,1n);return primitive(f.map(([a,b])=>a*(d/b)))}
  function remainder(p,q){let r=p.slice(),lc=q.at(-1),sign=lc>0n?1n:-1n;
    while(r.length>=q.length){const shift=r.length-q.length,last=r.at(-1);r=primitive(r.map((v,i)=>abs(lc)*v-(i<shift?0n:last*sign*q[i-shift])))}
    return r}
  const chainCache=new Map();
  function sturm(p){const key=p.join(",");if(chainCache.has(key))return chainCache.get(key);let c=[p];if(p.length>1){c.push(primitive(p.slice(1).map((a,i)=>a*BigInt(i+1))));while(c.at(-1).length>1){let z=remainder(c.at(-2),c.at(-1)).map(v=>-v);if(!z.length)break;c.push(z)}}chainCache.set(key,c);return c}
  function sign(p,[n,d]){let out=0n,s=1n;for(let i=p.length-1;i>=0;i--){out=out*n+p[i]*s;s*=d}return out>0n?1:out<0n?-1:0}
  function variations(c,q){let count=0,prior=0;for(const e of c){const s=sign(e,q);if(s){if(prior&&s!==prior)count++;prior=s}}return count}
  const zero=[0n,1n],embeddings=[],statistics={},witnesses={};let largestRefinements=0,comparisons=0;
  for (const [sites,pattern,orbit,fi,mult] of frames.orbit_frames){
    const value=sites===9?nine.by_pattern[pattern].solutions[orbit]:ten[pattern][orbit];
    const word=(sites===9?nineWords:tenWords)[pattern],counts=Array(value.lengths.length).fill(0);
    for(const digit of word)counts[digit]++;
    if(counts.some(x=>!x)||word.length!==sites*(sites-1)/2)throw Error("invalid edge word");
    const F=frames.frames[fi].F.map(BigInt),sf=sturm(F);
    const labs=[[zero],...value.lengths.map(v=>(Array.isArray(v)?v:[v]).map(parse))];
    const tests=[];for(let j=0;j<labs.length;j++)for(let k=j+1;k<labs.length;k++){const h=difference(labs[k],labs[j]);if(!h.length)throw Error("identically equal lengths");tests.push({lo:j,hi:k,h,seq:sturm(h)})}
    for(const [rootIndex,interval] of frameSigns.frame_intervals[fi].intervals.entries()){
      if((BigInt(mult)>0n?1:-1)*interval.sign<0)continue;
      let a=parse(interval.low),b=parse(interval.high),times=0;
      const distinct=(t)=>sign(F,t)&&tests.every(r=>sign(r.h,t));
      while(!tests.every(r=>sign(r.h,a)&&sign(r.h,b)&&variations(r.seq,a)===variations(r.seq,b))){
        let mid;for(let j=2n;;j++){const [x,y]=subtract(b,a);mid=add(a,rational(x,y*j));if(distinct(mid))break}
        if(variations(sf,a)-variations(sf,mid)===1)b=mid;else a=mid;
        if(++times>250)throw Error("failed to isolate a length ordering");
      }
      if(variations(sf,a)-variations(sf,b)!==1)throw Error("lost the field root");
      const [u,v]=add(a,b),mid=rational(u,2n*v);const ranks=Array(labs.length).fill(0);
      for(const r of tests){const z=sign(r.h,mid);if(!z)throw Error("label collision");ranks[z>0?r.hi:r.lo]++;comparisons++}
      if(ranks[0]!==0||new Set(ranks).size!==labs.length)throw Error("nonpositive or unordered squared lengths");
      const decreasing=counts.map((_,i)=>i).sort((a,b)=>ranks[b+1]-ranks[a+1]);
      const rareRanks=decreasing.map((idx,j)=>counts[idx]<=sites?j+1:0).filter(x=>x);
      if(rareRanks.length<2||rareRanks[0]!==1)throw Error("unexpected rare diameter or second length absent");
      const key=sites+" sites, "+counts.length+" lengths",hist=statistics[key]??={};
      const two=rareRanks[1];hist[two]=(hist[two]||0)+1;
      const witnessKey=key+"; second rare rank "+two;
      const record={sites,pattern,orbit,root:rootIndex,interval:[textq(a),textq(b)],descending:decreasing,multiplicities:decreasing.map(j=>counts[j]),rare_ranks:rareRanks};
      if(!(witnessKey in witnesses))witnesses[witnessKey]=record;
      largestRefinements=Math.max(largestRefinements,times);embeddings.push(record)
    }
  }
  if(embeddings.length!==800)throw Error("unexpected number of positive frames");
  return {source:"2291ca086a40cbe91af37edcaaa608d5d0b4cab1",positive_embeddings:embeddings.length,comparisons,max_interval_refinements:largestRefinements,second_rare_rank_histograms:statistics,witnesses,embeddings}
}

const [source,certificates,out]=process.argv.slice(2);
const read=name=>JSON.parse(readFileSync(name,"utf8"));
const report=orderedEmbeddings(read(join(source,"fifteen/solutions9.json")),read(join(source,"data/solutions.json")),read(join(source,"certificates/L9.json")).patterns,read(join(source,"data/L10.json")).patterns,read(join(certificates,"gram-frames.json")),read(join(certificates,"frame-signs.json")));
writeFileSync(out,JSON.stringify(report)+"\n");
console.log(JSON.stringify({embeddings:report.positive_embeddings,comparisons:report.comparisons,second_rare_rank_histograms:report.second_rare_rank_histograms}));
