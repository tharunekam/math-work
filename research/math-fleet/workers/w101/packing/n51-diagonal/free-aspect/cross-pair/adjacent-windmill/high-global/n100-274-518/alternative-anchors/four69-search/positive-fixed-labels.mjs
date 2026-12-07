export function checkFixedPositiveLabels(compact, labels, linear, certifyInteger, replay = null, allowUnseparated = false) {
  const n=compact.variable.length, m=compact.variables, side=compact.side;
  const edges=[];
  const weak = (a,b) => edges.push({a,b,weight:0,slot:-1,coefficient:0});
  for(const [a,b] of compact.covers) weak(a,b);
  for(const [a,b] of compact.strictEdges) edges.push({a,b,weight:1,slot:-1,coefficient:0});
  for(let node=0;node<n;node++){weak(compact.zero,node);weak(node,compact.top);}
  edges.push({a:compact.zero,b:compact.top,weight:side,slot:-1,coefficient:0},
    {a:compact.top,b:compact.zero,weight:-side,slot:-1,coefficient:0});
  for(const [slot,box] of compact.rectangles.entries()){
    for(const [a,b] of [[box[0],box[1]],[box[2],box[3]]]){
      edges.push({a,b,weight:labels[slot],slot,coefficient:1},
        {a:b,b:a,weight:-labels[slot]-1,slot,coefficient:-1});
    }
  }
  const longest=Array(n).fill(0),previous=Array(n).fill(-1);
  let last=-1;
  for(let round=0;round<n;round++){
    last=-1;
    for(let i=0;i<edges.length;i++){
      const {a,b,weight}=edges[i];
      if(longest[b]<longest[a]+weight){longest[b]=longest[a]+weight;previous[b]=i;last=b;}
    }
    if(last<0)break;
  }
  if(last>=0){
    let node=last;for(let i=0;i<n;i++)node=edges[previous[node]].a;
    const end=node,cycle=[],coefficients=Array(labels.length).fill(0);
    let constant=0,excess=0;
    do{
      const idx=previous[node],edge=edges[idx];cycle.push(idx);excess+=edge.weight;
      if(edge.slot<0)constant+=edge.weight;
      else{coefficients[edge.slot]+=edge.coefficient;constant+=edge.weight-edge.coefficient*labels[edge.slot];}
      node=edge.a;
    }while(node!==end);
    if(excess<=0||constant+coefficients.reduce((s,a,i)=>s+a*labels[i],0)!==excess)throw new Error("bad cycle");
    return {status:"difference_cycle",cut:{constant,coefficients},cycle,excess};
  }
  const rows=[],bounds=[],terms=[],upperRows=[];
  const add=(row,bound,slot=-1,slope=0)=>{rows.push(row);bounds.push(bound);terms.push([slot,slope]);};
  for(let col=0;col<m;col++){
    const row=Array(m).fill(0);row[col]=1;upperRows.push(rows.length);add(row,side);
  }
  function addGroups(groups,bound,slot=-1,slope=0){
    const row=Array(m).fill(0);
    for(const [group,factor] of groups){
      if(group===compact.top)bound-=factor*side;
      else if(group!==compact.zero)row[compact.variable[group]]+=factor;
    }
    add(row,bound,slot,slope);
  }
  for(const [a,b] of compact.covers){
    if(a!==compact.zero&&b!==compact.top)addGroups([[a,1],[b,-1]],0);
  }
  for(const [a,b] of compact.strictEdges)addGroups([[a,1],[b,-1]],-1);
  for(const [slot,[x,r,y,t]] of compact.rectangles.entries()){
    const k=labels[slot];
    addGroups([[x,1],[r,-1]],-k,slot,-1);
    addGroups([[y,1],[t,-1]],-k,slot,-1);
    addGroups([[r,1],[x,-1],[t,1],[y,-1]],2*k+1,slot,2);
    addGroups([[r,-1],[x,1],[t,-1],[y,1]],-2*k-1,slot,-2);
  }
  const result=linear.feasible(rows,bounds,m,20000);
  if(result.status!=="feasible"){
    const certificate=result.status==="infeasible"&&result.dual?certifyInteger(rows,bounds,result.dual,upperRows):null;
    if(!certificate)return{status:"linear_"+result.status,pivots:result.pivots};
    const coefficients=Array(labels.length).fill(0);
    for(let i=0;i<terms.length;i++)if(terms[i][0]>=0)coefficients[terms[i][0]]-=certificate.weights[i]*terms[i][1];
    let constant=-certificate.bound;
    for(let i=0;i<labels.length;i++)constant-=coefficients[i]*labels[i];
    function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const next=a%b;a=b;b=next;}return a;}
    let divisor=Math.abs(constant);for(const a of coefficients)divisor=gcd(divisor,a);
    if(!divisor)throw new Error("empty rejecting cut");
    return{status:"farkas",pivots:result.pivots,certificate,replay:replay?replay(rows,bounds,certificate):null,
      cut:{constant:constant/divisor,coefficients:coefficients.map(a=>a/divisor)}};
  }
  const value=group=>group===compact.zero?0:group===compact.top?side:Math.floor(result.point[compact.variable[group]]+1e-6);
  const tiles=compact.rectangles.map((box,i)=>{
    const [x,r,y,t]=box.map(value);return[labels[i],x,y,r-x,t-y];
  });
  const full=tiles.every(([k,x,y,w,h],i)=>x>=0&&y>=0&&x+w<=side&&y+h<=side&&
    Math.min(w,h)===k&&Math.max(w,h)===k+1&&tiles.slice(0,i).every(([,u,v,a,b])=>
      x+w<=u||u+a<=x||y+h<=v||v+b<=y));
  if (!full && allowUnseparated) {
    const real = group => group===compact.zero ? 0 : group===compact.top ? side : result.point[compact.variable[group]];
    return {status:"free_relaxation",pivots:result.pivots,boxes:compact.rectangles.map(box=>box.map(real))};
  }
  return{status:full?"packing":"integer_recovery_diagnostic",pivots:result.pivots,tiles};
}

export function enumerateNearAssignments(original, check, options = {}) {
  const cuts=[],proofs=[];
  const counters={assignments:0,reused:0,difference:0,farkas:0,diagnostics:0};
  let witness=null;
  function test(labels) {
    counters.assignments++;
    for(const c of cuts){
      if(c.constant+c.terms.reduce((sum,[slot,a])=>sum+a*labels[slot],0)>0){
        counters.reused++;return false;
      }
    }
    const result=check(labels);
    if(result.status==="packing"){witness={labels:labels.slice(),tiles:result.tiles};return true;}
    if(!result.cut){counters.diagnostics++;return false;}
    const cut={constant:result.cut.constant,terms:result.cut.coefficients.flatMap((a,i)=>a?[[i,a]]:[])};
    if(cut.constant+cut.terms.reduce((s,[i,a])=>s+a*labels[i],0)<=0)throw new Error("bad learned inequality");
    cuts.push(cut);
    proofs.push({labels:labels.slice(),result});
    if(result.status==="farkas")counters.farkas++;
    else counters.difference++;
    return false;
  }
  const labels=original.slice(),n=labels.length;
  if(test(labels))return{status:"packing",witness,counters,cuts,proofs};
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
    [labels[a],labels[b]]=[labels[b],labels[a]];
    const ok=test(labels);
    [labels[a],labels[b]]=[labels[b],labels[a]];
    if(ok)return{status:"packing",witness,counters,cuts,proofs};
  }
  if(options.threeCycles!==false){
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
      [labels[a],labels[b],labels[c]]=[labels[b],labels[c],labels[a]];
      if(test(labels))return{status:"packing",witness,counters,cuts,proofs};
      [labels[a],labels[b],labels[c]]=[labels[b],labels[c],labels[a]];
      if(test(labels))return{status:"packing",witness,counters,cuts,proofs};
      [labels[a],labels[b],labels[c]]=[labels[b],labels[c],labels[a]];
    }
  }
  return{status:counters.diagnostics?"unresolved_numerical_cases":"all_checked_assignments_excluded",
    counters,cuts,proofs,witness};
}
