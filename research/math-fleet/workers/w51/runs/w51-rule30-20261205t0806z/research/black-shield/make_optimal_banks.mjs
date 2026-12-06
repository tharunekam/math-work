import {readFile,writeFile,mkdir} from "node:fs/promises";
import {join} from "node:path";

function generateBanks(data,delay,limit){
 const leaves=7,{root,nodes}=data.decision_diagram;
 const low=new Uint8Array(leaves+nodes.length),high=new Uint8Array(leaves+nodes.length);
 for(let i=0;i<leaves;i++)low[i]=high[i]=i;
 for(let i=leaves;i<low.length;i++){const n=nodes[i-leaves];low[i]=Math.min(low[n.lo],low[n.hi]);high[i]=Math.max(high[n.lo],high[n.hi]);}
 function advance(n,k,b){if(n<leaves)return n;const v=nodes[n-leaves];if(v.variable!==k)return n;return b?v.hi:v.lo;}
 function reset(w,d){for(let i=0;i<d;i++)w=(((w<<1)|1)^(w|(w>>>1)))>>>0;return w>>>2;}
 const sources=[],stats=[];
 for(let pattern=0;pattern<128;pattern++){
    const d=delay[pattern];if(d<6)continue;const end=22+d;
    let old=root;for(let i=0;i<7;i++)old=advance(old,i,(pattern>>>i)&1);
    function build(k,p,old,next){
      const node={k,p,old,next,leaves:1};
      if(2*d+high[next]<=17+low[old])return node;
      if(k===end)throw Error("unsound terminal");
      function side(bit){const grown=p+bit*2**k,at=k-d-2;
        return build(k+1,grown,advance(old,k,bit),at<0?next:advance(next,at,(reset(grown,d)>>>at)&1));
      }
      const left=side(0),right=side(1);node.leaves=left.leaves+right.leaves;
      if(node.leaves>limit)node.children=[left,right];return node;
    }
    const start=build(7,pattern,old,root),name="W51SharpFamily"+String(pattern).padStart(3,"0");
    const lines=["import W51SharpPrefix","","namespace W51.SharpFamilies","open W51.SharpPrefix","","set_option maxRecDepth 100000","set_option maxHeartbeats 0",""];
    let pieces=0,joins=0,maxLeaves=0;
    function emit(v){
      const f=end-v.k,sig="tree "+d+" "+f+" "+v.k+" "+v.p+" "+v.old+" "+v.next+"=true";
      if(!v.children){const id="leaf"+pattern+"_"+pieces++;maxLeaves=Math.max(maxLeaves,v.leaves);
        lines.push("private theorem "+id+" : "+sig+" := by decide +kernel");return id;}
      const l=emit(v.children[0]),r=emit(v.children[1]),id="join"+pattern+"_"+joins++;
      lines.push("private theorem "+id+" : "+sig+" :=",
        "  merge (d := "+d+") (f := "+(f-1)+") (k := "+v.k+") (p := "+v.p+") (old := "+v.old+") (next := "+v.next+") "+l+" "+r);return id;
    }
    const final=emit(start);lines.push("","theorem pattern"+pattern+" : family "+pattern+"=true := "+final,
      "","#print axioms pattern"+pattern,"end W51.SharpFamilies","");
    if(pieces!==joins+1||maxLeaves>limit)throw Error("malformed proof tree");
    stats.push({pattern,delay:d,leaves:start.leaves,pieces,joins,maxLeaves,module:name});
    sources.push({name,source:lines.join("\n")});
 }
 return{sources,stats};
}

const [dataPath,delayPath,output]=process.argv.slice(2);
if(!dataPath||!delayPath||!output)throw Error("Supply optimal-pair-twenty.json, W51BlackPairDelay.lean and an output directory.");
const data=JSON.parse(await readFile(dataPath,"utf8"));
const table=BigInt((await readFile(delayPath,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(table>>BigInt(4*i)&15n));
const result=generateBanks(data.table,delay,1024);
await mkdir(output,{recursive:true});
for(const item of result.sources)await writeFile(join(output,item.name+".lean"),item.source);
console.log(JSON.stringify(result.stats,null,2));
