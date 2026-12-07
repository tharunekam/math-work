export function releasedOrderSearch(side, labels, initialOrientations, separators, linear, certify, verifyDual, options = {}, previous = null) {
  const n=labels.length, free=n-1, bits=labels.map((_,i)=>1n<<BigInt(i));
  if(labels.some(k=>!Number.isInteger(k)||k<=0)||new Set(labels).size!==n||
      labels.reduce((s,k)=>s+k*(k+1),0)>side*side)throw new Error("bad complete inventory");
  const released=options.releasePairs??[];
  const pairKey=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
  const releaseKeys=new Set(released.map(([a,b])=>pairKey(a,b)));
  if(releaseKeys.size!==released.length||released.some(([a,b])=>a===b||a<0||b<0||a>=free||b>=free))throw new Error("invalid released original pair");
  const pairs=[...Array.from({length:free},(_,i)=>[i,free]),...released];
  const initial=[[],[]];
  for(const {before,after,axis} of separators) {
    if(!releaseKeys.has(pairKey(before,after)))initial[axis].push([before,after]);
  }
  const pending=previous?previous.pending.slice():[[]],records=previous?previous.records.slice():[];
  const started=Date.now(),baseline=records.length;
  function graph(axis,decisions){
    const edges=Array.from({length:n},()=>[]),pred=Array.from({length:n},()=>[]),indegree=Array(n).fill(0);
    for(const [a,b] of initial[axis]){edges[a].push(b);pred[b].push(a);indegree[b]++;}
    for(const [tile,face] of decisions){
      if((face>>1)!==axis)continue;
      const [first,second]=pairs[tile];
      const a=face%2?first:second,b=face%2?second:first;
      edges[a].push(b);pred[b].push(a);indegree[b]++;
    }
    const order=[];for(let i=0;i<n;i++)if(!indegree[i])order.push(i);
    for(let h=0;h<order.length;h++)for(const v of edges[order[h]])if(--indegree[v]===0)order.push(v);
    if(order.length<n)return{status:"directed_cycle",axis};
    const front=Array(n).fill(0),back=Array(n).fill(0),reach=bits.slice(),parent=Array(n).fill(-1),child=Array(n).fill(-1);
    for(const a of order)for(const b of edges[a])if(front[b]<front[a]+labels[a]){
      front[b]=front[a]+labels[a];parent[b]=a;
    }
    for(let j=n-1;j>=0;j--){const a=order[j];for(const b of edges[a]){
      reach[a]|=reach[b];if(back[a]<back[b]+labels[b]){back[a]=back[b]+labels[b];child[a]=b;}
    }}
    const last=order.reduce((a,b)=>front[a]+labels[a]>front[b]+labels[b]?a:b);
    if(front[last]+labels[last]>side){
      const path=[];for(let a=last;a!==-1;a=parent[a])path.push(a);path.reverse();
      return{status:"minimum_path",axis,path,length:front[last]+labels[last]};
    }
    return {status:"dag",edges,pred,order,front,back,reach,parent,child};
  }
  function addition(graphs,tile,face){
    const g=graphs[face>>1],[first,second]=pairs[tile],a=face%2?first:second,b=face%2?second:first;
    if(g.reach[b]&bits[a])return false;
    return g.front[a]+labels[a]+labels[b]+g.back[b]<=side;
  }
  function longest(g,weights){
    const origins=Array(n).fill(0),pred=Array(n).fill(-1);
    for(const a of g.order)for(const b of g.edges[a])if(origins[b]<origins[a]+weights[a]){
      origins[b]=origins[a]+weights[a];pred[b]=a;
    }
    const last=g.order.reduce((a,b)=>origins[a]+weights[a]>origins[b]+weights[b]?a:b);
    const path=[];for(let a=last;a!==-1;a=pred[a])path.push(a);
    return{origins,extent:origins[last]+weights[last],path:path.reverse()};
  }
  function positions(graphs){
    const A=[],b=[],cuts=[],seen=new Set();
    for(let i=0;i<n;i++){const row=Array(n).fill(0);row[i]=1;A.push(row);b.push(1);}
    let t=initialOrientations.slice(),pivots=0;
    for(let round=0;round<160;round++){
      const w=labels.map((k,i)=>k+t[i]),h=labels.map((k,i)=>k+1-t[i]);
      const axis=[longest(graphs[0],w),longest(graphs[1],h)];
      if(axis.every(row=>row.extent<=side+1e-7)){
        return{status:"positions",boxes:labels.map((_,i)=>[axis[0].origins[i],axis[0].origins[i]+w[i],
          axis[1].origins[i],axis[1].origins[i]+h[i]]),t,cuts,pivots};
      }
      let fresh=0;
      for(let d=0;d<2;d++)if(axis[d].extent>side+1e-7){
        const path=axis[d].path,key=d+"|"+path.slice().sort((a,b)=>a-b).join(",");
        if(seen.has(key))continue;seen.add(key);
        const coeff=Array(n).fill(0);
        for(const i of path)coeff[i]=d?-1:1;
        A.push(coeff);b.push(side-path.reduce((s,i)=>s+labels[i]+d,0));
        cuts.push({axis:d,path});fresh++;
      }
      if(!fresh)return{status:"numerical_duplicate",cuts,pivots};
      const ans=linear.feasible(A,b,n,10000);pivots+=ans.pivots;
      if(ans.status!=="feasible"){
        const cert=ans.status==="infeasible"&&ans.dual?certify(A,b,ans.dual,labels.map((_,i)=>i)):null;
        return{status:cert?"orientation_farkas":"numerical_"+ans.status,cuts,pivots,
          certificate:cert,replay:cert?verifyDual(A,b,cert):null};
      }
      t=ans.point;
    }
    return{status:"orientation_round_limit",cuts,pivots};
  }
  function physical(boxes){
    const result=boxes.map(([x,r,y,t],i)=>[labels[i],Math.floor(x+1e-6),Math.floor(y+1e-6),
      Math.floor(r+1e-6)-Math.floor(x+1e-6),Math.floor(t+1e-6)-Math.floor(y+1e-6)]);
    const ok=result.every(([k,x,y,w,h],i)=>x>=0&&y>=0&&x+w<=side&&y+h<=side&&
      Math.min(w,h)===k&&Math.max(w,h)===k+1&&result.slice(0,i).every(([,u,v,a,b])=>
        x+w<=u||u+a<=x||y+h<=v||v+b<=y));
    return ok?result:null;
  }
  while(pending.length&&records.length-baseline<(options.nodes??10000)&&Date.now()-started<(options.milliseconds??20000)){
    const trail=pending.pop(),decisions=trail.slice(),forced=[];
    let graphs,choices,gate;
    while(true){
      graphs=[graph(0,decisions),graph(1,decisions)];
      const failed=graphs.find(g=>g.status!=="dag");
      if(failed){gate=failed;break;}
      const assigned=new Set(decisions.map(([tile])=>tile));
      choices=new Map();const unique=[];
      for(let tile=0;tile<pairs.length;tile++){
        if(assigned.has(tile))continue;
        const [first, second] = pairs[tile];
        if (graphs.some(g => (g.reach[first] & bits[second]) || (g.reach[second] & bits[first]))) continue;
        const allowed=[0,1,2,3].filter(face=>addition(graphs,tile,face));
        if(!allowed.length){gate={status:"no_missing_order",tile};break;}
        choices.set(tile,allowed);
        if(allowed.length===1)unique.push([tile,allowed[0]]);
      }
      if(gate||!unique.length)break;
      decisions.push(...unique);forced.push(...unique);
    }
    if(gate){records.push({trail,forced,...gate});continue;}
    const pos=positions(graphs);
    if(pos.status!=="positions"){records.push({trail,forced,...pos});continue;}
    const tiles=physical(pos.boxes);
    if(tiles){records.push({trail,forced,status:"packing",tiles});return{status:"packing",tiles,pending,records};}
    let selected=null;
    for(const [tile,allowed] of choices){
      const [first,second]=pairs[tile],original=pos.boxes[second],other=pos.boxes[first];
      const w=Math.min(original[1],other[1])-Math.max(original[0],other[0]);
      const h=Math.min(original[3],other[3])-Math.max(original[2],other[2]);
      if(w<=1e-6||h<=1e-6)continue;
      const priority=w*h/(allowed.length**2);
      if(!selected||priority>selected.priority)selected={tile,allowed,priority,overlap:w*h,
        violations:[original[1]-other[0],other[1]-original[0],original[3]-other[2],other[3]-original[2]]};
    }
    if(!selected){
      const orders=graphs.map(g=>({order:g.order,input:g.pred,output:g.edges}));
      if(choices.size===0){
        const integer=fitPartialOrders(side,labels,orders,initialOrientations,{nodes:10000});
        if(integer.tiles){records.push({trail,forced,status:"packing",tiles:integer.tiles});return{status:"packing",tiles:integer.tiles,pending,records};}
        records.push({trail,forced,status:integer.status==="cap"?"orientation_round_limit":"integer_orientation_excluded",nodes:integer.nodes});continue;
      }
      const [tile,allowed]=choices.entries().next().value;
      selected={tile,allowed,overlap:0,violations:[0,0,0,0]};
    }
    const {tile,allowed,violations}=selected;
    records.push({trail,forced,status:"split_missing_order",tile,allowed,overlap:selected.overlap});
    for(const face of allowed.slice().sort((a,b)=>violations[b]-violations[a]))pending.push([...decisions,[tile,face]]);
  }
  const unresolved=records.some(row=>row.status.includes("numerical")||row.status.includes("diagnostic")||row.status.includes("round_limit"));
  return {status:pending.length?"search_limit":unresolved?"unresolved_numerical":"certified_exhausted",
    pending,records,elapsedMs:(previous?.elapsedMs||0)+Date.now()-started};
}
