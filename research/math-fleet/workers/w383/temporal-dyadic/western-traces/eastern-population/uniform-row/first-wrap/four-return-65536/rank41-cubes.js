'use strict';
function analyze(s,rank){
  const mod=2**rank,allowed=new Set(s),direction=(x,y)=>(y-x+mod)%mod,counts={},bySize={},representatives={};
  function visit(base,v,choices,index,dirs){
    counts[dirs.length]=(counts[dirs.length]||0)+1;
    const key=dirs.length+'_'+v.length;bySize[key]=(bySize[key]||0)+1;
    if(!representatives[key])representatives[key]={base,directions:dirs,vertices:v};
    for(let k=index;k<choices.length;k++){
      const h=choices[k],b=v.map(x=>(x+h)%mod);
      if(b.every(x=>allowed.has(x)))visit(base,[...new Set([...v,...b])],choices,k,[...dirs,h]);
    }
  }
  for(const x of s) visit(x,[x],s.filter(y=>y!==x).map(y=>direction(x,y)).sort((a,b)=>a-b),0,[]);
  const levels=[],allGaps=[...new Set(s.flatMap(x=>s.filter(y=>x!==y).map(y=>direction(x,y))))];let current=[s];
  for(let depth=0;depth<=4;depth++){
    levels.push({depth,sets:current.length,max_size:Math.max(0,...current.map(a=>a.length))});
    if(!current.length)break;
    const next=new Map();
    for(const v of current){const t=new Set(v);for(const h of allGaps){const w=v.filter(x=>t.has((x+h)%mod));if(w.length)next.set(w.join(','),w);}}
    current=[...next.values()];
  }
  return{rank,rooted_multisets:counts,vertex_counts:bySize,examples:representatives,intersection_levels:levels};
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),a=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));console.log(JSON.stringify(analyze(a.remaining,41),null,2));
}
