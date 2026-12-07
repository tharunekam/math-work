export function arrangeOblongs(input,options={}) {
 const side=options.side??470,n=input.length,D=options.denominator??1,E=options.numerator??D;
 const scale=options.axisPrices??[1,1];let randomState=options.seed??1927;
 function random(){randomState=(Math.imul(randomState,1664525)+1013904223)>>>0;return randomState/4294967296;}
 const order=[0,1].map(d=>Array.from({length:n},(_,i)=>i).sort((i,j)=>
   2*input[i][1+d]+input[i][3+d]-2*input[j][1+d]-input[j][3+d]||i-j));
 const rank=order.map(a=>{const r=new Uint16Array(n);a.forEach((v,i)=>r[v]=i);return r;});
 const pair=Array.from({length:n},()=>new Uint16Array(n));
 const initial=[],labels=Int16Array.from(input,t=>t[0]),orientation=Int8Array.from(input,t=>Number(t[3]>t[4]));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const a=input[i],b=input[j];
  const h=Math.min(a[1]+a[3]-b[1],b[1]+b[3]-a[1]),v=Math.min(a[2]+a[4]-b[2],b[2]+b[4]-a[2]);
  pair[i][j]=pair[j][i]=initial.length;initial.push(h<=v?0:1);
 }
 let state=Uint8Array.from(initial);
 function flatten(pred,codes){
  const begin=new Uint16Array(n+1),v=[],edge=[];
  for(let i=0;i<n;i++){begin[i]=v.length;v.push(...pred[i]);if(codes)edge.push(...codes[i]);}
  begin[n]=v.length;return{begin,vertices:Uint16Array.from(v),edges:codes?Uint16Array.from(edge):null};
 }
 const full=order.map(o=>{const p=[],e=[];for(let i=0;i<n;i++){p.push(o.slice(0,i));e.push(p[i].map(v=>pair[v][o[i]]));}return flatten(p,e);});
 function reduced(){
  const words=(n+31)>>5;
  return order.map((o,d)=>{
   const reach=new Uint32Array(n*words),pred=Array.from({length:n},()=>[]);
   for(let i=n-1;i>=0;i--){
    const u=o[i],start=u*words;
    for(let j=i+1;j<n;j++){const v=o[j];if(state[pair[u][v]]!==d)continue;
     const at=start+(v>>5),bit=1<<(v&31);if(reach[at]&bit)continue;
     pred[j].push(u);reach[at]|=bit;for(let k=0;k<words;k++)reach[start+k]|=reach[v*words+k];
    }
   }
   return flatten(pred,null);
  });
 }
 const end=[new Int32Array(n),new Int32Array(n)],origin=[new Int32Array(n),new Int32Array(n)],parent=[new Int16Array(n),new Int16Array(n)];
 const tails=[new Int32Array(n),new Int32Array(n)],child=[new Int16Array(n),new Int16Array(n)];
 let checks=0,shapeSteps=0;
 function measure(graph,withPaths=false){
  let score=0,max=0;const extents=[0,0],last=[0,0];
  for(let d=0;d<2;d++){
   const g=graph[d],o=order[d],v=end[d],par=parent[d],org=origin[d];
   for(let h=0;h<n;h++){const u=o[h];let low=0,arg=-1;
    for(let z=g.begin[h];z<g.begin[h+1];z++){if(g.edges&&state[g.edges[z]]!==d)continue;
     const j=g.vertices[z];if(v[j]>low){low=v[j];arg=j;}
    }
    org[u]=low;par[u]=arg;v[u]=low+D*labels[u]+E*(d?1-orientation[u]:orientation[u]);
    if(v[u]>extents[d]){extents[d]=v[u];last[d]=u;}
    const excess=Math.max(0,v[u]/D-side);score+=scale[d]*excess*excess;
   }
   extents[d]/=D;const excess=Math.max(0,extents[d]-side);score+=50*scale[d]*excess*excess;max=Math.max(max,scale[d]*excess);
  }
  checks++;score+=300*max;
  const shared=[];
  if(extents[0]<=side&&extents[1]<=side){
    for(let d=0;d<2;d++){
      const v=tails[d],next=child[d],g=graph[d],o=order[d];v.fill(0);next.fill(-1);
      for(let h=n-1;h>=0;h--){const u=o[h],relative=v[u]+D*labels[u]+E*(d?1-orientation[u]:orientation[u]);
       for(let z=g.begin[h];z<g.begin[h+1];z++){if(g.edges&&state[g.edges[z]]!==d)continue;
        const j=g.vertices[z];if(relative>v[j]){v[j]=relative;next[j]=u;}
       }}
    }
    for(let i=0;i<n;i++)if(end[0][i]+tails[0][i]===side*D&&end[1][i]+tails[1][i]===side*D)shared.push(i);
    score+=(options.coupling??12)*shared.length;
  }
  if(!withPaths)return score;
  const crossing=shared.length?shared[(random()*shared.length)|0]:-1;
  const paths=last.map((u,d)=>{const p=[];if(crossing>=0){
    for(let j=child[d][crossing];j>=0;j=child[d][j])p.push(j);p.reverse();
    for(let j=crossing;j>=0;j=parent[d][j])p.push(j);
   }else{for(let j=u;j>=0;j=parent[d][j])p.push(j);}return p;});
  return{score,extents,paths,shared:shared.map(i=>labels[i]),board:input.map((_,i)=>[labels[i],origin[0][i]/D,origin[1][i]/D,labels[i]+E*orientation[i]/D,labels[i]+E*(1-orientation[i])/D])};
 }
 let g=reduced(),now=measure(g,true),best=now,bestState=state.slice(),bestLabels=labels.slice(),bestOri=orientation.slice();
 const marks=[],iterations=options.iterations??2500,noise=options.noise??70;
 function apply(move){const [kind,i,j]=move;if(kind===0)state[i]^=1;else if(kind===1)orientation[i]^=1;else [labels[i],labels[j]]=[labels[j],labels[i]];}
 for(let step=0;step<iterations&&best.score>0;step++){
  const excess=now.extents.map((x,d)=>Math.max(0,x-side)*scale[d]),d=excess[0]+excess[1]===0?(random()<.5?0:1):random()*(excess[0]+excess[1])<excess[0]?0:1,path=now.paths[d],moves=[];
  for(let j=1;j<path.length;j++)moves.push([0,pair[path[j-1]][path[j]]]);
  if(E)for(const u of path)if(orientation[u]!==d)moves.push([1,u]);
  const others=Array.from({length:n},(_,i)=>i).filter(i=>!path.includes(i));
  for(let j=0;j<24;j++){const u=path[(random()*path.length)|0],gap=j%5===0?45:14;
   const candidates=others.filter(v=>labels[v]<labels[u]&&labels[v]>=labels[u]-gap);
   if(candidates.length)moves.push([2,u,candidates[(random()*candidates.length)|0]]);
  }
  if(!moves.length)break;
  for(let i=moves.length-1;i;i--){const j=(random()*(i+1))|0;[moves[i],moves[j]]=[moves[j],moves[i]];}
  let choice=null,trial=Infinity,ranked=Infinity;
  for(let i=0;i<Math.min(moves.length,options.candidates??15);i++){
   const m=moves[i];apply(m);const value=measure(m[0]===0?full:g),score=value+noise*random();apply(m);
   if(score<ranked){ranked=score;choice=m;trial=value;}
  }
  const temp=step%250<25?500:90;
  if(trial<=now.score||random()<Math.exp((now.score-trial)/temp)){
   apply(choice);if(choice[0]===0){g=reduced();shapeSteps++;}
   now=measure(g,true);if(now.score!==trial)throw Error("transitive reduction changed weighted extent");
   if(now.score<best.score){best=now;bestState=state.slice();bestLabels=labels.slice();bestOri=orientation.slice();marks.push([step,...best.extents,best.score]);}
  }
  if(step%350===349){
   state=bestState.slice();labels.set(bestLabels);orientation.set(bestOri);
   for(let k=0;k<5;k++){const p=best.paths[(random()*2)|0];if(p.length>1){const j=(random()*(p.length-1))|0;state[pair[p[j]][p[j+1]]]^=1;}}
   g=reduced();now=measure(g,true);
  }
 }
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const a=best.board[i],b=best.board[j];if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4])throw Error("physical overlap in returned layout");
 }
 return{extents:best.extents,board:best.board,score:best.score,shared:best.shared,checks,shapeSteps,marks,denominator:D,numerator:E};
}