import {readFileSync} from "node:fs";

function matrices(c,ar,br,w){const act=Array.from({length:3},(_,i)=>c>>(3*i)&7),col=Array.from({length:3},(_,j)=>act.reduce((v,r,i)=>v|(((r>>j)&1)<<i),0)),a=Array.from({length:7},(_,i)=>i).filter(k=>!act.includes(k)).filter((_,i)=>(ar>>i)&1),b=Array.from({length:7},(_,i)=>i+1).filter(k=>!col.includes(k)).filter((_,i)=>(br>>i)&1),rows=[...act,...a];for(let i=0;i<3;i++)for(let j=0;j<b.length;j++)rows[i]|=((b[j]>>i)&1)<<(3+j);for(let i=0;i<a.length;i++)rows[3+i]|=((w>>(i*b.length))&((1<<b.length)-1))<<3;return [rows,b.length+3];}
function filterDoubletons(input,expected){
  const stats={29:{before:0,remaining:0},84:{before:0,remaining:0},85:{before:0,remaining:0}},rowsOut=["core\tA_mask\tB_mask\tcross_word\thigh_side"];
  for(const line of input.trim().split("\n").slice(1)){
    const [c,a,b,word,highs]=line.split("\t"),[rows,nb]=matrices(+c,+a,+b,+word);
    const cols=Array.from({length:nb},(_,j)=>rows.reduce((mask,e,i)=>mask|((1-((e>>j)&1))<<i),0));
    const labels=[rows,cols].map(part=>part.map(w=>7-(w&7))),high=highs.split(",").map(Number);stats[c].before++;
    const keep=high.filter(h=>{
      if(![1,2,4].every(s=>labels[h].includes(s)))throw Error("missing high singleton");
      return ![3,5,6].every(s=>labels[h].includes(s));});
    if(keep.length){rowsOut.push([c,a,b,word,keep.join(",")].join("\t"));stats[c].remaining++;}
  }
  if(rowsOut.join("\n")+"\n"!==expected)throw Error("doubleton residual mismatch");
  let comparisons=0;for(let x=0;x<=36;x++)for(let y=0;y<=x;y++)for(let z=0;z<=y;z++){
    const k=x*y;if(4*k>36*36)continue;if(36*(x+y+z)>36*36+2*k)throw Error("pair product sum");comparisons++;
  }
  return{cores:stats,remaining:rowsOut.length-1,integerPairProductTests:comparisons};
}

const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
console.log(JSON.stringify(filterDoubletons(read("six-active-variance-residual.tsv"),read("six-active-doubleton-residual.tsv")),null,2));
