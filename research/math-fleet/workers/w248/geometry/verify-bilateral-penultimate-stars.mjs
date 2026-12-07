function auditMarkedStars(shards,terminal,physical){
 const n=4096,m=2048,key=A=>A.join(","),rd=(x,n)=>(x%n+n)%n,mark=([a,b,c,d])=>[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c],[a+c,b+d,c,d],[a-c,b-d,c,d],[-c,-d,a,b],[c,d,-a,-b]];
 const src=new Map(),ends=new Map(),baseHeights=new Map(),counts={},hist={},byBase={},maxima={},profiles={},fibers=new Map(),popcount=x=>x?1+popcount(x&(x-1)):0,marksByRank={},geodesicsByRank={};
 for(const [i,list] of physical.upper.entries())for(const A of list)baseHeights.set(key(A),physical.first+i);
 let shortestIntegralRepresentatives=0;for(const [lane,sh] of shards.entries()){if(lane!==sh.lane||sh.total!==8)throw Error("lane");for(const row of sh.rows){const A=row.slice(0,4),[h,mask,count]=row.slice(4),p=key(A);if(src.has(p)||!count||!(mask&15)||!(mask&240)||baseHeights.get(key(A.map(x=>x%m)))!==53)throw Error("source identity or mark");src.set(p,h);shortestIntegralRepresentatives+=count;
  const c=counts[h]??={total:0,rightMax:0,leftMax:0,bothMax:0};c.total++;if((mask&15)===15)c.rightMax++;if((mask&240)===240)c.leftMax++;if(mask===255)c.bothMax++;
  const mh=marksByRank[h]??={},g=geodesicsByRank[h]??={minimum:Infinity,maximum:0};g.minimum=Math.min(g.minimum,count);g.maximum=Math.max(g.maximum,count);mh[mask]=(mh[mask]??0)+1;
  for(const [j,a] of mark(A).entries()){const M=a.map(v=>rd(v,n)),k=key(M),height=h+((mask&(1<<j))?-1:1);if(ends.has(k)&&ends.get(k)[4]!==height)throw Error("inconsistent signed neighbor");ends.set(k,[...M,height]);}
 }}
 for(const w of ends.values()){const p=key(w.slice(0,4).map(v=>v%m)),bh=baseHeights.get(p),h=w[4];if(bh!==52&&bh!==54)throw Error("outside original two adjacent ranks");
 hist[h]=(hist[h]??0)+1;const b=(byBase[bh]??={});b[h]=(b[h]??0)+1;const f=(fibers.get(p)??[]);f.push(h);fibers.set(p,f);}
 for(const v of fibers.values())if(v.length!==8)throw Error("incomplete physical fiber");
 for(const a of terminal){for(const v of a.lifts){const p=ends.get(key(v.matrix));if(!p||p[4]!==v.height)throw Error("terminal-144 independent distances mismatch");}}
 for(const [p,v] of fibers){const h=baseHeights.get(p),t=profiles[h]??={},s=v.sort((a,b)=>a-b).join(",");t[s]=(t[s]??0)+1;}
 if(src.size!==1712||ends.size!==6032||fibers.size!==754)throw Error("unexpected full marked population");
 const compare=(a,b)=>{for(let i=0;i<4;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;};
 return {sourcePoints:src.size,shortestIntegralRepresentatives,extremaByLiftedHeight:counts,representativeRangeByHeight:geodesicsByRank,markedMaskByHeight:marksByRank,physicalMarkedNeighbors:ends.size,basePoints:fibers.size,baseRank52Covered:736,baseRank52Population:physical.upper[1].length,rankHistogram:hist,rankHistogramByBase:byBase,profilesByBase:profiles,physicalRows:[...ends.values()].sort(compare)};
}
import {readFileSync} from "node:fs";
const dir=new URL("./borel-census/",import.meta.url),read=name=>JSON.parse(readFileSync(new URL(name,dir),"utf8"));
const shards=Array.from({length:8},(_,i)=>read("4096-bilateral-penultimate/shard-"+i+".json"));
const audit=auditMarkedStars(shards,read("complete-terminal-projection-4096.json"),read("2048-exact-four-coordinate-upper-layers.json"));
if(process.argv.includes("--json"))console.log(JSON.stringify(audit));
else {const {physicalRows,...summary}=audit;console.log(JSON.stringify(summary,null,2));}
