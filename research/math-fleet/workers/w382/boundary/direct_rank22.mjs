/** Search every 45-site half directly, with monotonically increasing rank certificates. */
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {exactCap23} from "./raw_split.mjs";
const read = name => readFileSync(new URL(name, import.meta.url));
function sparseCensusTree(sites,table,capacity) {
  const cut=22,n=45,full=table.length-1;const horizon=2**cut-1,tail=2**(n-cut)-1;
  const earlyMap = new Uint16Array(1<<(1+Math.max(...sites)));
  for(let i=0;i<earlyMap.length;i++)for(let j=0;j<sites.length;j++)earlyMap[i]|=((i>>>sites[j])&1)<<j;
  const lo=(p)=>p<cut?1<<p:0,hi=p=>p>=cut?1<<(p-cut):0;
  const crossing=Array.from({length:n},()=>[]),internal=Array.from({length:n},()=>[]);
  for(let k=0;k<sites.length;k++){
    const first=-1-sites[k];
    for(let d=1;first+3*d<n;d++)if(first+d>=0){
      let i=first+d,j=i+d;crossing[j+d].push([lo(i)|lo(j),hi(i)|hi(j),1<<k]);
    }
  }
  for(let j=0;j<n;j++)for(let d=1;j-2*d>=0&&j+d<n;d++){
    const a=j-2*d,b=j-d;
    internal[j].push([lo(a)|lo(b),hi(a)|hi(b),lo(j+d),hi(j+d)]);
  }
  let nodes=0,rankLeaves=0,small=0,negative=0,height=0;
  const depth=Array.from({length:46},()=>[0,0,0]);
  function visit(l,h,ol,oh,x,y,ban,last){
    nodes++;
    if(table[full^ban]<table[earlyMap[l&(earlyMap.length-1)]]){rankLeaves++;depth[last][0]++;return;}
    if(x+y>=22){negative++;if(negative<3)throw Error('missing separator: '+(l+h*2**cut));return;}
    const room1=Math.min(capacity[ol],capacity[l|ol]-x);
    const room2=Math.min(capacity[oh],capacity[h|oh]-y);
    if(x+y+room1+room2<22){small++;depth[last][1]++;return;}
    const lb=ol&-ol, hb=lb?0:oh&-oh,point=31-Math.clz32(lb||hb)+(lb?0:cut);
    if(point<last||!((lb|hb)!==0))throw Error('search order');height=Math.max(height,point+1);
    let a=ol^lb,b=oh^hb;
    visit(l,h,a,b,x,y,ban,point+1);
    for(const [p,q,u,v] of internal[point])if((l&p)===p&&(h&q)===q){a&=~u;b&=~v;}
    for(const [p,q,add] of crossing[point])if((l&p)===p&&(h&q)===q)ban|=add;
    depth[last][2]++;
    visit(l|lb,h|hb,a,b,x+Number(Boolean(lb)),y+Number(Boolean(hb)),ban,point+1);
  }
  visit(0,0,horizon,tail,0,0,0,0);
  return {nodes,rankLeaves,capacityLeaves:small,unresolved:negative,height,depth};
}
const plan=JSON.parse(read("rank22.json")), table=Buffer.from(read("rank22.hex").toString().trim(),"hex");
const result=sparseCensusTree(plan.sites,table,exactCap23());
assert.deepEqual(result,JSON.parse(read("rank22-search.json")));
console.log(JSON.stringify(result));
