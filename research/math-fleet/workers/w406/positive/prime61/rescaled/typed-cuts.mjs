export function renderCuts(root, count, maxNodes, prefix) {
  const blocks=[];
  const close=s=>{const id=blocks.length;blocks.push(s);return id};
  function split(node){
    if(!node.cert)return {st:node.st,count:1,cuts:[],tree:".base"};
    if(!node.children.length)return {st:node.st,count:1,cuts:[],tree:node.cert};
    let branches=node.children.map(split);
    while(1+branches.reduce((a,t)=>a+t.count,0)>maxNodes){
      const sorted=branches.map((q,i)=>({i,size:q.count})).filter(x=>x.size>0).sort((a,b)=>b.size-a.size);
      if(!sorted.length)throw Error("Split cannot progress");
      const idx=sorted[0].i,branch=branches[idx],num=close(branch);
      branches[idx]={st:branch.st,count:0,cuts:[num],tree:"@"+num+"@"};
    }
    const cuts=[...new Set(branches.flatMap(t=>t.cuts))];
    return {st:node.st,count:1+branches.reduce((a,t)=>a+t.count,0),cuts,tree:node.cert+" ["+branches.map(t=>t.tree).join(",\n  ")+"]"};
  }
  close(split(root));
  if(blocks.reduce((v,x)=>v+x.count,0)!==count||blocks.some(x=>x.count>maxNodes))throw Error("Incomplete partition");
  const blockName=i=>prefix+String(i).padStart(5,"0");
  function render(b,i){
    const st=b.st,name=blockName(i);
    const cert=b.tree.replace(/@(\d+)@/g,(_,n)=>{const j=b.cuts.indexOf(Number(n));if(j<0||Number(n)>=i)throw Error("Invalid new cut");return ".cut "+j});
    return ["namespace "+name,"private def start : State := ("+[st.level,st.b,st.D,"["+st.xs.join(",")+"]"].join(", ")+")","private def cuts : List VerifiedCut := ["+b.cuts.map(j=>blockName(j)+".checked").join(",")+"]","set_option maxRecDepth 131072 in","private def tree : Cert := "+cert,"set_option maxRecDepth 131072 in","set_option maxHeartbeats 120000000 in","private theorem accepts : checkTree (cuts.map VerifiedCut.state) start.1 start.2.1 start.2.2.1 start.2.2.2 tree = true := by","  decide +kernel","def checked : VerifiedCut := verifyCut start cuts tree accepts","end "+name].join("\n");
  }
  return {blocks, blockName, rendered: blocks.map(render).join("\n\n")};
}
