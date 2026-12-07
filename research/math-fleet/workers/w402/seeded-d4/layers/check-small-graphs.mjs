import {readFileSync} from "node:fs";
function smallGraphAudit() {
  const summary={graphs:0,trials:0,fullMasks:0,genuineRemovals:0,emptyHints:0};
  function words(g,start,depth) {
    let ends=0;
    function visit(v,remaining,used){
      if(!remaining){ends|=1<<v;return;}
      for(let w=0;w<g.length;w++)if((g[v]&(1<<w))&&!(used&(1<<w)))visit(w,remaining-1,used|(1<<w));
    }
    visit(start,depth,1<<start);return ends;
  }
  function phase(g,start,depth,targets,layers){
    let selected=targets&layers[0];const retained=targets&~selected;
    function scan(v,left,used){
      let choices=(g[v]&layers[left-1])&~used;
      if(left===1){selected&=~choices;return;}
      while(choices&&selected){
        const bit=1<<(31-Math.clz32(choices));choices^=bit;
        scan(31-Math.clz32(bit),left-1,used|bit);
      }
    }
    if(selected)scan(start,depth,1<<start);return retained|selected;
  }
  for(const [n,loops] of [[3,true],[4,false]]){
    const edges=[];
    for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(loops||a!==b)edges.push([a,b]);
    const full=(1<<n)-1;
    for(let id=0;id<2**edges.length;id++){
      const g=Array(n).fill(0);for(let e=0;e<edges.length;e++)if(id&(1<<e))g[edges[e][0]]|=1<<edges[e][1];
      summary.graphs++;
      for(let s=0;s<n;s++){
        const actual=words(g,s,3);
        for(let targets=0;targets<=full;targets++){
          const guides=[[0,0,0],[full,full,full],[full^targets,(id+s)&full,(id>>3)&full],[(id>>1)&full,full,(id*3+targets)&full]];
          for(let mode=0;mode<guides.length;mode++){
            const answer=phase(g,s,3,targets,guides[mode]),removed=targets&~answer;
            if((answer&~targets)||(removed&~actual))throw Error("false positive for directed graph "+[n,id,s,targets,mode]);
            if(mode===0){if(answer!==targets)throw Error("empty guide excluded an endpoint");summary.emptyHints++;}
            if(mode===1){if(removed!==(targets&actual))throw Error("complete guide differs");summary.fullMasks++;}
            if(removed)summary.genuineRemovals++;
            summary.trials++;
          }
        }
      }
    }
  }
  const longChecks=[];
  for(const n of [8,16])for(const extra of [0,1,2]){
    const g=Array(n).fill(0),full=(1<<n)-1,depth=n-1;
    for(let u=0;u<n-1;u++){g[u]|=1<<(u+1);g[u+1]|=1<<u;}
    if(extra>=1){g[1]|=1;g[3]|=1<<3;g[n-1]|=1<<1;}
    if(extra===2){g[2]|=1<<5;g[n-2]|=1<<3;g[n-1]|=1;}
    for(const start of [0,1,n-1]){
      const actual=words(g,start,depth),complete=phase(g,start,depth,full,Array(depth).fill(full));
      if((full&~complete)!==actual)throw Error("long path census differs");
      for(let seed=0;seed<32;seed++){
        const hints=Array.from({length:depth},(_,d)=>((Math.imul(seed+3,1103515245)>>>((3*d)%23))|1)&full);
        if(((full&~phase(g,start,depth,full,hints))&~actual)!==0)throw Error("false long path");
      }
      longChecks.push([n,extra,start,actual]);
    }
  }
  return {...summary,longChecks};
}
const result=smallGraphAudit();
const expected=JSON.parse(readFileSync(new URL("./small-directed-graphs.json",import.meta.url),"utf8"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("small directed graph or long path cases differ");
console.log(JSON.stringify({graphs:result.graphs,trials:result.trials,longCases:result.longChecks.length}));
