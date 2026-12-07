export function inventorySlack(keys,lower,upper,side,holeArea) {
 const n=keys.length,top=(1n<<BigInt(side+1))-1n;let deficits=[];
 for(let d=0;d<2;d++){
  let deficit=0,breaks=new Set([0,side]);for(let i=0;i<n;i++)for(let v of[lower[d][i],upper[d][i],lower[d][i]+keys[i],upper[d][i]+keys[i],upper[d][i]+keys[i]+1])if(v>0&&v<side)breaks.add(v);
  const lines=[...breaks].sort((a,b)=>a-b);
  for(let j=1;j<lines.length;j++){let l=lines[j-1],dp=1n;
   for(let i=0;i<n;i++){let k=keys[i];if(l<lower[d][i]||l>=upper[d][i]+k+1)continue;
    const required=upper[d][i]<=l&&l<lower[d][i]+k,shortPossible=l<upper[d][i]+k;
    let next=(dp<<BigInt(k))&top;if(shortPossible)next|=(dp<<BigInt(k+1))&top;
    if(!required)next|=dp;dp=next;if(!dp)return null;
   }
   const max=dp.toString(2).length-1;deficit+=(side-max)*(lines[j]-l);if(deficit>holeArea)return null;
  }deficits.push(deficit);
 }
 return deficits;
}

export function orientationAtOrders(board,side,radius,orders,preferred,limit=10000,hints=board) {
 const n=board.length,keys=board.map(t=>t[0]),B=keys.map((_,i)=>1n<<BigInt(i)),L=[1,2].map(d=>board.map(t=>Math.max(0,t[d]-radius))),U=[1,2].map(d=>board.map(t=>Math.min(side,t[d]+radius)));
 let graph=[],clauses=[],count=0,impossible=false,tooLarge=false;
 for(let d=0;d<2;d++){
  const out=keys.map(()=>[]),entries=keys.map(()=>[]),degree=new Uint16Array(n);
  for(let [i,j,e] of orders)if(e===d){out[i].push(j);entries[j].push(i);degree[j]++;}
  let p=keys.map((_,i)=>i).filter(i=>!degree[i]);for(let a=0;a<p.length;a++)for(let j of out[p[a]])if(!--degree[j])p.push(j);
  if(p.length!==n)return{status:"infeasible",nodes:0};
  const rank=new Int16Array(n);p.forEach((v,i)=>rank[v]=i);const all=keys.map(()=>0n),forward=keys.map(()=>[]),pred=keys.map(()=>[]);
  for(let i of p){let cover=0n;for(let j of entries[i].sort((a,b)=>rank[b]-rank[a])){if(cover&B[j])continue;cover|=B[j]|all[j];forward[j].push(i);pred[i].push(j);}all[i]=cover;}
  graph.push({p,pred,forward});const known=new Map();
  function add(path,mask,amount){if(amount<0){impossible=true;return;}if(amount>=path.length)return;const old=known.get(mask);if(!old||old.budget>amount)known.set(mask,{d,items:path.slice(),budget:amount});}
  for(let start of p){
    function walk(i,path,mask,total){
      if(impossible||tooLarge)return;if(++count>250000){tooLarge=true;return;}
      add(path,mask,U[d][i]-L[d][start]-total);path.push(i);mask|=B[i];total+=keys[i];add(path,mask,side-L[d][start]-total);
      for(let j of forward[i])walk(j,path,mask,total);path.pop();
    }
    walk(start,[],0n,0);
  }
  if(impossible)return{status:"infeasible",nodes:0};if(tooLarge)return{status:"unknown",nodes:0};
  clauses.push(...known.values());
 }
 let nodes=0,capped=false,winner=null;
 function choose(bits){
  if(++nodes>limit){capped=true;return false;}let changed=true,branch=-1;
  while(changed){changed=false;let priority=Infinity;branch=-1;
   for(const c of clauses){
    let budget=c.budget,free=0,last=-1;for(let i of c.items){if(bits[i]<0){free++;last=i;}else budget-=bits[i]^c.d;}
    if(budget<0)return false;if(!free||budget>=free)continue;
    if(!budget){for(let i of c.items)if(bits[i]<0){bits[i]=c.d;changed=true;}}else if(budget/free<priority){priority=budget/free;branch=last;}
   }
  }
  if(branch<0){winner=Array.from(bits,(v,i)=>v<0?preferred[i]:v);return true;}
  for(const v of [preferred[branch],1-preferred[branch]]){const b=bits.slice();b[branch]=v;if(choose(b))return true;if(capped)return false;}return false;
 }
 choose(new Int8Array(n).fill(-1));if(!winner)return{status:capped?"unknown":"infeasible",nodes};
 const xy=[];for(let d=0;d<2;d++){const {p,pred,forward}=graph[d],size=keys.map((k,i)=>k+(winner[i]^d)),lo=L[d].slice(),hi=U[d].map((u,i)=>Math.min(u,side-size[i]));
  for(let i of p)for(let j of pred[i])lo[i]=Math.max(lo[i],lo[j]+size[j]);
  for(let z=n-1;z>=0;z--){let i=p[z];for(let j of forward[i])hi[i]=Math.min(hi[i],hi[j]-size[i]);if(lo[i]>hi[i])throw Error("orientation bounds mismatch");}
  let v=lo.map((a,i)=>Math.max(a,Math.min(hi[i],hints[i][1+d])));for(let i of p)for(let j of pred[i])v[i]=Math.max(v[i],v[j]+size[j]);xy.push(v);
 }
 return{status:"feasible",nodes,board:keys.map((k,i)=>[k,xy[0][i],xy[1][i],k+winner[i],k+1-winner[i]])};
}

export function boundedRotationOrders(board,side,options={}) {
 const byLabel=new Map((options.hint??[]).map(t=>[t[0],t])),hints=board.map(t=>byLabel.get(t[0])??t);
 const n=board.length,radius=options.radius??3,nodeLimit=options.nodes??100000,turn=options.turn??hints.map(t=>t[3]-t[0]);
 const size=[board.map(t=>t[0]),board.map(t=>t[0])];
 const source=[board.map(t=>t[1]),board.map(t=>t[2])],L=source.map(v=>v.map(x=>Math.max(0,x-radius))),U=source.map((v,d)=>v.map((x,i)=>Math.min(side-size[d][i],x+radius)));
 let visited=0,capped=false,answer=null,rotationNodes=0;
 function search(lo,hi,orders) {
  if(visited>=nodeLimit){capped=true;return false;}visited++;
  let changed=true;const stamped=new Map(orders.map(([i,j,d])=>[Math.min(i,j)*n+Math.max(i,j),d]));
  while(changed){
   changed=false;
   for(const [i,j,d] of orders){
    const l=lo[d][i]+size[d][i],u=hi[d][j]-size[d][i];
    if(l>hi[d][j]||u<lo[d][i])return false;
    if(l>lo[d][j]){lo[d][j]=l;changed=true;}if(u<hi[d][i]){hi[d][i]=u;changed=true;}
   }
   for(let i=0;i<n;i++){if(lo[0][i]>hi[0][i]||lo[1][i]>hi[1][i])return false;
    for(let j=0;j<i;j++){let key=j*n+i;if(stamped.has(key))continue;
     const a=[];let universal=false;
     for(let d=0;d<2;d++){if(hi[d][j]+size[d][j]<=lo[d][i]||hi[d][i]+size[d][i]<=lo[d][j])universal=true;
      if(lo[d][j]+size[d][j]<=hi[d][i])a.push([j,i,d]);if(lo[d][i]+size[d][i]<=hi[d][j])a.push([i,j,d]);}
     if(!a.length)return false;if(!universal&&a.length===1){orders.push(a[0]);stamped.set(key,a[0][2]);changed=true;}
    }
   }
  }
  if(options.lineGate && !inventorySlack(board.map(v=>v[0]),lo,hi,side,side*side-board.reduce((a,t)=>a+t[0]*(t[0]+1),0)))return false;
  const solution=orientationAtOrders(board,side,radius,orders,turn,options.rotationNodes??20000,hints);
  rotationNodes+=solution.nodes;if(solution.status==="unknown"){capped=true;return false;}if(solution.status==="infeasible")return false;
  const candidate=[solution.board.map(t=>t[1]),solution.board.map(t=>t[2])],actual=[solution.board.map(t=>t[3]),solution.board.map(t=>t[4])];
  let pick=null,rank=Infinity;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
   let a=[],inter=[];for(let d=0;d<2;d++){inter[d]=Math.min(candidate[d][i]+actual[d][i],candidate[d][j]+actual[d][j])-Math.max(candidate[d][i],candidate[d][j]);
    if(lo[d][i]+size[d][i]<=hi[d][j])a.push([i,j,d]);if(lo[d][j]+size[d][j]<=hi[d][i])a.push([j,i,d]);}
   if(inter[0]<=0||inter[1]<=0)continue;
   const score=a.length-.00001*inter[0]*inter[1];if(score<rank){pick=a;rank=score;}
  }
  if(!pick){answer=solution.board;return true;}
  pick.sort((a,b)=>cost(a)-cost(b));function cost([i,j,d]){return hints[i][1+d]+size[d][i]-hints[j][1+d];}
  for(const e of pick){if(search(lo.map(v=>v.slice()),hi.map(v=>v.slice()),orders.concat([e])))return true;if(capped)return false;}
  return false;
 }
 search(L,U,(options.initialOrders??[]).map(e=>e.slice()));return{visited,capped,answer,rotationNodes};
}
