export function axisMinimumCut(side,tiles,axis,options={}) {
 const weights=options.weights??null;
 const n=tiles.length,pos=tiles.map(t=>t[1+axis]),len=tiles.map(t=>t[3+axis]),other=1-axis;
 const radius=options.radius??side,lo=pos.map(v=>Math.max(0,v-radius)),hi=pos.map((v,i)=>Math.min(side-len[i],v+radius));
 const offset=[],fixed=2;let count=fixed;
 for(let i=0;i<n;i++){offset.push(count);count+=hi[i]-lo[i];}
 const threshold=(i,t)=>t<=lo[i]?0:t>hi[i]?1:offset[i]+t-lo[i]-1;
 const terms=[];let constCost=0,actualStart=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
   const a=tiles[i],b=tiles[j],height=Math.min(a[1+other]+a[3+other],b[1+other]+b[3+other])-Math.max(a[1+other],b[1+other]);
   if(height<=0)continue;
   const price=weights?weights[i][j]:1, unit=height*price;
   const forward=Math.max(0,pos[i]+len[i]-pos[j]),reverse=Math.max(0,pos[j]+len[j]-pos[i]),cap=Math.min(len[i],len[j]),value=Math.min(forward,reverse,cap);
   actualStart+=unit*value;
   if(cap<forward&&cap<reverse){constCost+=unit*cap;continue;}
   const left=forward<=reverse?i:j,right=left===i?j:i;terms.push([left,right,unit]);
 }
 const maxEdges=2*(count+terms.reduce((sum,[i,j])=>sum+hi[i]-lo[i]+hi[j]-lo[j]+2,0)+1),head=new Int32Array(count).fill(-1),to=new Int32Array(maxEdges),next=new Int32Array(maxEdges),cap=new Int32Array(maxEdges);
 let used=0,inf=2000000000;
 function edge(a,b,w){if(a===1||b===0||a===b)return;if(a===0&&b===1){constCost+=w;return;}to[used]=b;cap[used]=w;next[used]=head[a];head[a]=used++;to[used]=a;cap[used]=0;next[used]=head[b];head[b]=used++;}
 for(let i=0;i<n;i++)for(let t=lo[i]+2;t<=hi[i];t++)edge(threshold(i,t),threshold(i,t-1),inf);
 for(const [i,j,w]of terms)for(let t=lo[j]+1;t<=Math.min(side,hi[i]+len[i]);t++)edge(threshold(i,t-len[i]),threshold(j,t),w);
 const level=new Int32Array(count),ptr=new Int32Array(count),queue=new Int32Array(count);let bfs=0,flow=0;
 function layer(){level.fill(-1);level[0]=0;queue[0]=0;let h=0,tail=1;while(h<tail){const u=queue[h++];for(let e=head[u];e!==-1;e=next[e])if(cap[e]>0&&level[to[e]]<0){const v=to[e];level[v]=level[u]+1;queue[tail++]=v;}}return level[1]>=0;}
 function push(u,water){if(u===1)return water;while(ptr[u]!==-1){const e=ptr[u],v=to[e];if(cap[e]>0&&level[v]===level[u]+1){const sent=push(v,Math.min(water,cap[e]));if(sent){cap[e]-=sent;cap[e^1]+=sent;return sent;}}ptr[u]=next[e];}return 0;}
 while(layer()){bfs++;ptr.set(head);for(let sent;(sent=push(0,inf))>0;)flow+=sent;}
 const x=lo.slice();for(let i=0;i<n;i++)for(let t=lo[i]+1;t<=hi[i];t++)if(level[threshold(i,t)]>=0)x[i]=t;
 const result=tiles.map((r,i)=>{const t=r.slice();t[1+axis]=x[i];return t;});
 let actual=0,unweighted=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=result[i],b=result[j];const gap=Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));unweighted+=gap;actual+=gap*(weights?weights[i][j]:1);}
 if(actual>constCost+flow||constCost+flow>actualStart)throw Error("flow objective inconsistency");
 return{tiles:result,actualStart,actual,unweighted,upper:constCost+flow,bfs,edges:used/2,vertices:count};
}