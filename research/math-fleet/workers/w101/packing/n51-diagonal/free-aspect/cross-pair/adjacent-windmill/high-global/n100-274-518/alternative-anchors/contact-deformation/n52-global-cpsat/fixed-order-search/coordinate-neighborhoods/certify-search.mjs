export function verifySplit(labels, side, parent, children, point) {
  if (!children.length) throw Error("An open branch needs at least one child");
  const sides=Array.isArray(side)?side:[side,side];
  side=Math.max(...sides);
  const n=labels.length;
  const binary=state=>state.map(group=>group.map(pair=>pair.map(h=>BigInt("0x"+h))));
  const before=binary(parent), after=children.map(binary), constrained=[];
  const positions=bits=>{const out=[];for(let i=0; i<side; i++)if(bits&(1n<<BigInt(i)))out.push(i);return out;};
  for(const child of after){
    const changed=new Set();
    for(let a=0;a<2;a++)for(let i=0;i<n;i++)for(let r=0;r<2;r++){
      const b=before[a][i][r], c=child[a][i][r];
      if(c & ~b)throw Error("Child introduced an origin");
      if(b!==c)changed.add(i);
    }
    if(changed.size!==1)throw Error("Expected exactly one restricted tile");
    constrained.push([...changed][0]);
  }
  if(new Set(constrained).size===1 && !point){
    const i=constrained[0];
    let poses=0;
    for(let r=0;r<2;r++)for(const x of positions(before[0][i][r]))for(const y of positions(before[1][i][r])){
      const bx=1n<<BigInt(x),by=1n<<BigInt(y);
      if(after.filter(c=>(c[0][i][r]&bx)&&(c[1][i][r]&by)).length!==1)throw Error("Children do not partition tile poses");
      poses++;
    }
    return{kind:"tile",i,poses,children:children.length};
  }
  if(!point||point.length!==2||point.some((t,a)=>!Number.isInteger(t)||t<0||t>=sides[a]))throw Error("Missing in-board covering cell");
  const [cx,cy]=point,needed=new Set(),seen=new Set();
  for(let i=0;i<n;i++)for(let r=0;r<2;r++){
    const xs=positions(before[0][i][r]).filter(x=>x<=cx&&cx<x+labels[i]+r);
    const ys=positions(before[1][i][r]).filter(y=>y<=cy&&cy<y+labels[i]+1-r);
    for(const x of xs)for(const y of ys)needed.add([i,r,x,y].join("/"));
  }
  for(let j=0;j<after.length;j++){
    const i=constrained[j],c=after[j],poses=[];
    for(let r=0;r<2;r++)for(const x of positions(c[0][i][r]))for(const y of positions(c[1][i][r]))poses.push([i,r,x,y].join("/"));
    if(poses.length!==1||!needed.has(poses[0])||seen.has(poses[0]))throw Error("Invalid covering-cell child");
    seen.add(poses[0]);
  }
  if(seen.size!==needed.size)throw Error("Missing covering-cell alternatives");
  return{kind:"cell",point,poses:seen.size,children:children.length};
}

export function certifySearch(components, problem, radius, options={}) {
  const {project,signed,search,chooseCell,verifyTrace,verifySplit,hash}=components;
  const {inventory,labels,side,hints}=problem, pending=options.pending??[{initial:null,depth:0}];
  const visits=[],limit=options.limit??100,keep=options.keep??(()=>{});
  for(let i=0;i<limit&&pending.length;i++){
    const {initial,depth}=pending.pop();let result,point=null;
    const out=search((ks,S,h,r,o)=>{
      result=project(ks,S,h,r,{...o,endpointPaths:true,record:true,signedSupports:signed});
      return result;
    },labels,side,hints,radius,{
      nodes:1,domains:initial,
      chooseBoundaryCell:(...args)=>{const choice=chooseCell(...args);point=choice?.point??null;return choice;}
    });
    const verified=verifyTrace({inventory,labels,hints,side,initialDomains:initial,maxExcludedRadius:radius,certificate:result});
    let coverage=null;
    if(result.status==="open"&&out.frontier.length){
      coverage=verifySplit(labels,side,result.domains,out.frontier.map(f=>f.domains),point);
    }else if(result.status==="open"&&out.status!=="packing"){
      throw Error("Uncertified open terminal node");
    }
    const entry={depth,initialDigest:hash(JSON.stringify(initial)),status:result.status,reason:verified.reason,events:verified.events,removed:verified.removed,coverage,children:out.frontier.map(c=>hash(JSON.stringify(c.domains)))};
    const childStates=out.frontier.map(c=>({initial:c.domains,depth:depth+1}));pending.push(...childStates);
    keep(entry,i,result,initial,pending);
    visits.push(entry);
    if(out.status==="packing")return{status:"packing",visits,pending,tiles:out.tiles};
  }
  return{status:pending.length?"partial":"exhausted",visits,pending};
}

export function checkBranchAdversaries(verifySplit) {
  const encode=rows=>[rows,rows].map(axis=>axis.map(({x})=>[x,"0"]));
  const p=encode([{x:"3"},{x:"3"}]);
  const pin=(d,i,x,y)=>d.map((group,a)=>group.map((v,j)=>j===i?[a===0?x:y,"0"]:v.slice()));
  let passed=0,rejected=0;
  const accept=f=>{f();passed++;};
  const reject=f=>{let caught=false;try{f();}catch{caught=true;}if(!caught)throw Error("Accepted an incomplete partition");rejected++;};
  const choices=[pin(p,0,"1","3"),pin(p,0,"2","3")];
  accept(()=>verifySplit([1,1],3,p,choices,null));
  reject(()=>verifySplit([1,1],3,p,[choices[0]],null));
  reject(()=>verifySplit([1,1],3,p,[choices[0],...choices],null));
  const cover=[pin(p,0,"1","1"),pin(p,1,"1","1")];
  accept(()=>verifySplit([1,1],3,p,cover,[0,0]));
  reject(()=>verifySplit([1,1],3,p,[cover[0],cover[0]],[0,0]));
  reject(()=>verifySplit([1,1],3,p,[cover[0]],[0,0]));
  reject(()=>verifySplit([1,1],3,p,[cover[0],pin(p,1,"2","1")],[0,0]));
  reject(()=>verifySplit([1,1],3,p,[pin(p,1,"4","1"),cover[0]],[0,0]));
  return {passed,rejected};
}
