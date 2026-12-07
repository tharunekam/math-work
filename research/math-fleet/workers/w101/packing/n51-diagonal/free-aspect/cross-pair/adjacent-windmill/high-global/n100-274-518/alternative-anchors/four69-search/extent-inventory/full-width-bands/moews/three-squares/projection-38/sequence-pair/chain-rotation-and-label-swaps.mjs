export function rotationProblem(tiles,dag) {
  const n=tiles.length, paths=[];
  for(let d=0;d<2;d++){
    const out=Array.from({length:n},()=>[]), indeg=new Uint16Array(n);
    const g=dag.ds[d], order=dag.order[d];
    for(let j=0;j<n;j++)for(let z=g.starts[j];z<g.starts[j+1];z++){
      const i=g.p[z],v=order[j];out[i].push(v);indeg[v]++;
    }
    function walk(i, prefix){
      prefix.push(i);
      if(!out[i].length){paths.push({axis:d,vertices:prefix.slice()});if(paths.length>400000)throw Error("path limit");}
      else for(const j of out[i])walk(j,prefix);
      prefix.pop();
    }
    for(let i=0;i<n;i++)if(!indeg[i])walk(i,[]);
  }
  const incidence=Array.from({length:n},()=>[]);
  for(let i=0;i<paths.length;i++)for(const j of paths[i].vertices)incidence[j].push(i);
  function solve(labels,bounds,maxNodes=100000,initial=tiles.map(t=>t[3]-t[0])){
    const clauses=[];
    for(const {axis,vertices}of paths){
      let budget=bounds[axis];for(const i of vertices)budget-=labels[i];
      if(budget<0)return {status:"infeasible",nodes:0};
      if(budget<vertices.length)clauses.push({v:vertices,axis,budget});
    }
    const values=new Int8Array(n).fill(-1),changes=[];let nodes=0;
    function assign(i,k){if(values[i]===-1){values[i]=k;changes.push(i);return true;}return values[i]===k;}
    function undo(base){while(changes.length>base)values[changes.pop()]=-1;}
    function dfs(){
      if(++nodes>maxNodes)return "unknown";
      let split=-1, tight=Infinity, localChanges;
      do {
        localChanges=changes.length;split=-1;tight=Infinity;
        for(const g of clauses){
          let slack=g.budget,free=0,first=-1;
          for(const i of g.v){if(values[i]<0){free++;first=i;}else slack-=values[i]^g.axis;}
          if(slack<0)return "infeasible";
          if(!free||slack>=free)continue;
          if(slack===0){for(const i of g.v)if(values[i]<0&&!assign(i,g.axis))return "infeasible";}
          else if(slack/free<tight){split=first;tight=slack/free;}
        }
      }while(localChanges!==changes.length);
      if(split<0)return "feasible";
      const base=changes.length;
      let unknown=false;
      for(const bit of [initial[split],1-initial[split]]){
        assign(split,bit);const result=dfs();
        if(result==="feasible")return result;
        if(result==="unknown")unknown=true;
        undo(base);
        if(nodes>maxNodes)break;
      }
      return unknown?"unknown":"infeasible";
    }
    const status=dfs(),rotation=Array.from(values,(v,i)=>v<0?initial[i]:v);
    if(status!=="feasible")return {status,nodes};
    const coords=[new Uint16Array(n),new Uint16Array(n)], ext=[0,0];
    for(let d=0;d<2;d++){
      const g=dag.ds[d],order=dag.order[d];
      for(let j=0;j<n;j++){
        const i=order[j];let orig=0;
        for(let z=g.starts[j];z<g.starts[j+1];z++){const v=g.p[z];orig=Math.max(orig,coords[d][v]+labels[v]+(rotation[v]^d));}
        coords[d][i]=orig;ext[d]=Math.max(ext[d],orig+labels[i]+(rotation[i]^d));
      }
    }
    if(ext.some((t,i)=>t>bounds[i]))throw Error("rotation reconstruction violates a target");
    return {status,nodes,extents:ext,rotation,board:labels.map((k,i)=>[k,coords[0][i],coords[1][i],k+rotation[i],k+1-rotation[i]])};
  }
  return {paths,incidence,solve};
}

export function repairBySwaps(tiles, graph, bounds, options={}) {
  const model=rotationProblem(tiles, graph), n=tiles.length, keys=tiles.map(t=>t[0]);
  const used=new Uint8Array(n), slack=Int16Array.from(model.paths,
    row=>bounds[row.axis]-row.vertices.reduce((a,i)=>a+keys[i],0));
  const radius=options.radius??7, limit=options.maxNodes??10000, original=keys.slice();
  let nodes=0,rotations=0,solution=null,unknown=false;
  const seen=new Set(), trace=[];
  function swap(i,j){
    const delta=keys[j]-keys[i];
    for(const h of model.incidence[i])slack[h]-=delta;
    for(const h of model.incidence[j])slack[h]+=delta;
    [keys[i],keys[j]]=[keys[j],keys[i]];
  }
  function search(left){
    if(++nodes>limit){unknown=true;return;}
    let bad=-1,worst=0;
    for(let h=0;h<slack.length;h++)if(slack[h]<worst){worst=slack[h];bad=h;}
    if(bad<0){
      const result=model.solve(keys,bounds,options.rotationNodes??2500);
      rotations+=result.nodes;
      if(result.status==="feasible"){solution={...result,swaps:trace.slice()};return;}
      if(result.status==="unknown")unknown=true;
    }
    if(!left)return;
    const key=keys.join(",");
    if(seen.has(key))return;seen.add(key);
    const support=bad<0?null:new Set(model.paths[bad].vertices), candidates=[];
    for(let i=0;i<n;i++)if(!used[i]&&(!support||support.has(i))){
      for(let j=0;j<n;j++)if(!used[j]&&i!==j){
        if(support?(support.has(j)||keys[j]>=keys[i]):j<=i)continue;
        const delta=Math.abs(keys[i]-keys[j]);
        if(delta>radius)continue;
        // At least one exchange across an overlong path must shorten it.
        // A single remaining exchange has to recover its entire deficit.
        if(support&&left===1&&delta< -worst)continue;
        swap(i,j);let debt=0;
        for(const v of slack)if(v<0)debt+=v*v;
        candidates.push([debt,delta,i,j]);swap(i,j);
      }
    }
    candidates.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    for(const [,,i,j] of candidates){
      swap(i,j);used[i]=used[j]=1;trace.push([i,j,original[i],original[j]]);
      search(left-1);
      trace.pop();used[i]=used[j]=0;swap(i,j);
      if(solution||nodes>=limit){if(!solution)unknown=true;return;}
    }
  }
  search(options.swaps??2);
  return {solution,nodes,rotationNodes:rotations,paths:model.paths.length,status:solution?"feasible":unknown?"unknown":"infeasible"};
}
