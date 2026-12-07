export function rankFrames(side,labels,roots,graph,census,geometries,opt={}) {
 const count=opt.oppositeCount??120,take=opt.take??400;
 const all=new Map();for(const board of geometries){const W=Math.max(...board.map(q=>q[1]+q[3])),H=Math.max(...board.map(q=>q[2]+q[4])),pos=new Map(board.map(t=>[t[0],t]));
 for(let sym=0;sym<8;sym++){const metric=Array.from({length:4},()=>new Float64Array(roots.length));
  for(let j=0;j<roots.length;j++)for(const c of roots[j]){const k=labels[c>>1],t=pos.get(k),turn=sym&1,flipX=sym&2,flipY=sym&4,sw=turn?t[4]:t[3],sh=turn?t[3]:t[4],Sx=turn?H:W,Sy=turn?W:H;
   let x=turn?t[2]:t[1],y=turn?t[1]:t[2];if(flipX)x=Sx-x-sw;if(flipY)y=Sy-y-sh;
   const norms=[x,Sx-x-sw,y,Sy-y-sh],normal=k+c%2,tangent=2*k+1-normal;
   for(let w=0;w<4;w++)metric[w][j]+=tangent*(norms[w]+((w<2?sw:sh)===normal?0:7))/side;}
  for(const axis of [0,1]){const l=axis?2:0,r=l+1,u=axis?0:2,v=u+1,rank=census.pairs.map(([a,b])=>{const ab=metric[l][a]+metric[r][b],ba=metric[l][b]+metric[r][a];return ab<=ba?[ab,a,b]:[ba,b,a];}).sort((a,b)=>a[0]-b[0]).slice(0,count);
   const candidates=[];for(const [cost,a,b]of rank){const tr=graph.partners(a,b);for(let i=0;i<tr.length;i++)for(let j=0;j<i;j++){const x=tr[i],y=tr[j];if(!graph.oppositePair(x,y))continue;const f=metric[u][x]+metric[v][y],g=metric[u][y]+metric[v][x],p=f<=g?x:y,q=f<=g?y:x;
   candidates.push([cost+Math.min(f,g),...(axis?[p,q,a,b]:[a,b,p,q])]);}}
   candidates.sort((a,b)=>a[0]-b[0]);for(const [cost,...quad]of candidates.slice(0,take)){const key=quad.join('/');if(!all.has(key)||all.get(key).cost>cost)all.set(key,{cost,quad,sym,donor:geometries.indexOf(board)});}
  }}
 }return [...all.values()].sort((a,b)=>a.cost-b.cost);
}

export function screenFrame(S,L,bank,quad,limits,tools) {
 const used=new Set(quad.flatMap(i=>bank[i].map(c=>c>>1))),rest=L.filter((_,i)=>!used.has(i)),results=[],out={quad,rest,examined:[],profiles:0,profileRejections:0,geometryChecks:0,geometryNodes:0,geometryExhausted:0,geometryLimited:0,solutions:[],hardest:null};
 for(let axis=0;axis<2;axis++){const a=tools.axes(S,L,bank,quad,axis,limits.order,limits.retain),accepted=[],tested=new Map();
  for(const row of a.kept){let key=JSON.stringify(row[2]),v=tested.get(key);if(!v){v=tools.profile(S,rest,row[2],limits.profile);tested.set(key,v);out.profiles++;if(v.status==='exhausted')out.profileRejections++;}
   if(v.status!=='exhausted')accepted.push(row);}out.examined.push({axis,total:a.total,tested:a.tested,matched:a.matched,stored:a.kept.length,surviving:accepted.length});results.push(accepted);if(!accepted.length)return out;}
 for(const v of results[0])for(const h of results[1]){const geo=tools.expand(S,L,[v[0],v[1],h[0],h[1]]);if(!geo)continue;out.geometryChecks++;const a=tools.solve(S,geo.p,geo.r,limits.geometry);out.geometryNodes+=a.nodes;out.geometryLimited+=Number(a.limit);out.geometryExhausted+=Number(!a.limit&&!a.answer);
  if(!out.hardest||a.nodes>out.hardest.nodes)out.hardest={nodes:a.nodes,lft:v.slice(0,2),bot:h.slice(0,2),initial:geo.p,free:geo.r};if(a.answer){out.solutions.push(a.answer);return out;}}
 return out;
}
