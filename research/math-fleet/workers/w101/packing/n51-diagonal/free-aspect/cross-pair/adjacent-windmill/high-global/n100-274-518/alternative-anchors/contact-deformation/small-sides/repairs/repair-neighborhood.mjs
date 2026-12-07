import fs from 'node:fs';
const signatures=(seed)=>{
 const [S,fixed,miss]=[seed.second.side,seed.second.tiles,seed.missing];const index=new Map(fixed.map((r,i)=>[r[0],i]));
 function signatures(k){
  const result=new Map();let points=0,boxes=0;
  for(const [w,h] of [[k,k+1],[k+1,k]]){
   function intervals(axis,size){const end=S-size+1;const cuts=new Set([0,end]);for(const r of fixed){const a=r[axis],b=a+r[axis+2];for(const t of [a-size+1,b])if(t>0&&t<end)cuts.add(t);}
    const c=[...cuts].sort((a,b)=>a-b);return c.slice(0,-1).map((lo,i)=>[lo,c[i+1]-1,fixed.reduce((s,r,j)=>lo<r[axis]+r[axis+2]&&lo+size>r[axis]?s|1n<<BigInt(j):s,0n)]);}
   const xx=intervals(1,w),yy=intervals(2,h);
   for(const [x,X,xm] of xx)for(const[y,Y,ym]of yy){const mask=xm&ym;points+=(X-x+1)*(Y-y+1);boxes++;let a=result.get(mask);
     const poses=[[k,x,y,w,h],[k,X,y,w,h],[k,x,y,w,h],[k,x,Y,w,h]];
     const values=[x+w,X,y+h,Y];
     if(!a){a={mask,poses,values,points:0};result.set(mask,a);}else for(let j=0;j<4;j++){if((j%2?values[j]>a.values[j]:values[j]<a.values[j])){a.poses[j]=poses[j];a.values[j]=values[j];}}
     a.points+=(X-x+1)*(Y-y+1);
   }
  }return {result:[...result.values()],points,boxes};
 }
 const count=m=>{let n=0;for(;m;m&=m-1n)n++;return n};
 let allCovers=new Set();let groups=miss.map(signatures),min=Infinity,pairs=0,disjoint=0,wait=new Map();const hist={};
 for(const a of groups[0].result)for(const b of groups[1].result){pairs++;
  let dir=a.values[0]<=b.values[1]?[0,1]:b.values[0]<=a.values[1]?[1,0]:a.values[2]<=b.values[3]?[2,3]:b.values[2]<=a.values[3]?[3,2]:null;
  if(!dir)continue;disjoint++;let union=a.mask|b.mask,c=count(union);hist[c]=(hist[c]||0)+1;if(c<=14)allCovers.add(union.toString(16));if(c<min){min=c;wait.clear();}if(c===min&&!wait.has(union)){const labels=fixed.flatMap((r,j)=>(union>>BigInt(j))&1n?[r[0]]:[]);wait.set(union,{labels,missingPoses:[a.poses[dir[0]],b.poses[dir[1]]]});}}
 return {allCovers:[...allCovers],missing:miss,side:S,groups:groups.map(g=>({signatures:g.result.length,points:g.points,contactCells:g.boxes,minimumMovedForOne:Math.min(...g.result.map(a=>count(a.mask)))})),totalSignaturePairs:pairs,disjointSignaturePairs:disjoint,histogram:hist,minAdditionalMoved:min,minimumCovers:[...wait.values()]};
};
const components=(S,rows,universe)=>{
 const grid=new Int16Array(S*S);for(let z=0;z<rows.length;z++){const[k,x,y,w,h]=rows[z];if(x<0||y<0||x+w>S||y+h>S||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error('tile bounds');for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++){const c=j*S+i;if(grid[c])throw Error('overlap');grid[c]=z+1;}}
 const queue=new Int32Array(S*S),components=[];
 for(let c=0;c<S*S;c++)if(!grid[c]){
  let head=0,tail=1,x0=S,y0=S,x1=-1,y1=-1;queue[0]=c;grid[c]=-1;const neighbors=new Set();
  while(head<tail){const k=queue[head++],x=k%S,y=Math.floor(k/S);x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);
   for(const l of [x?k-1:-1,x+1<S?k+1:-1,y?k-S:-1,y+1<S?k+S:-1]){if(l<0)continue;
    if(grid[l]>0)neighbors.add(rows[grid[l]-1][0]);else if(!grid[l]){grid[l]=-1;queue[tail++]=l;}}}
  const W=x1-x0+1,H=y1-y0+1;
  const fit=universe.filter(k=>((k<=W&&k+1<=H)||(k+1<=W&&k<=H))&&k*(k+1)<=tail);
  const areaCap=(1n<<BigInt(tail+1))-1n;let dp=1n;for(const k of fit)dp|=(dp<<BigInt(k*(k+1)))&areaCap;
  components.push({area:tail,bbox:[x0,y0,W,H],neighbors:[...neighbors].sort((a,b)=>a-b),eligibleLabels:fit,possibleArea:!!(dp>>BigInt(tail)&1n)});
 }return components;
};
const graph=(seed)=>{
 const S=seed.second.side,tiles=seed.second.tiles,n=tiles.length,board=new Int16Array(S*S).fill(-1),parts=[];
 for(let i=0;i<n;i++){const [k,x,y,w,h]=tiles[i];parts.push({tag:i,label:k,area:w*h,minX:x,minY:y,maxX:x+w,maxY:y+h});
 for(let j=y;j<y+h;j++)for(let t=x;t<x+w;t++){const u=j*S+t;if(board[u]!==-1)throw Error('invalid');board[u]=i;}}
 const q=new Int32Array(S*S);
 for(let u=0;u<board.length;u++)if(board[u]===-1){let id=parts.length,tail=1,head=0,minX=S,minY=S,maxX=0,maxY=0;
 q[0]=u;board[u]=id;while(head<tail){const j=q[head++],x=j%S,y=Math.floor(j/S);minX=Math.min(minX,x);minY=Math.min(minY,y);maxX=Math.max(maxX,x+1);maxY=Math.max(maxY,y+1);
 for(const t of [x?j-1:-1,x+1<S?j+1:-1,y?j-S:-1,y+1<S?j+S:-1])if(t>=0&&board[t]===-1){board[t]=id;q[tail++]=t;}}
 parts.push({tag:id,label:0,area:tail,minX,minY,maxX,maxY});}
 const conn=Array.from({length:parts.length},()=>new Set());for(let i=0;i<S*S;i++){const a=board[i];
 for(const j of [i%S?i-1:-1,i>=S?i-S:-1])if(j>=0&&a!==board[j]){const b=board[j];conn[a].add(b);conn[b].add(a);}}
 return {S,tiles,parts,edges:conn.map(a=>[...a])};
};
const necessary=(board,seed,rawCovers,limit,budget=900000)=>{
 const n=board.tiles.length,all=(1n<<BigInt(n))-1n,getbit=i=>1n<<BigInt(i),bit=Array.from({length:n},(_,i)=>getbit(i));
 const pop=w=>{let z=0;while(w){w&=w-1n;z++;}return z};
 let covers=rawCovers.map(v=>BigInt('0x'+v)).map(v=>[v,pop(v)]).filter(a=>a[1]<=limit).sort((a,b)=>a[1]-b[1]);const minimal=[];
 for(const [mask] of covers)if(!minimal.some(t=>(t&mask)===t))minimal.push(mask);
 const forbiddenCache=new Map(),visited=new Set(),survivors=[],stats={branches:0,odd:0,shape:0,fixed:0,atLimit:0};
 const allLabels=seed.second.tiles.map(r=>r[0]).concat(seed.missing),area=k=>k*(k+1),areaYes=(len,labels)=>{if(!len)return true;const cap=(1n<<BigInt(len+1))-1n,goal=1n<<BigInt(len);let z=1n;for(const k of labels){z|=(z<<BigInt(area(k)))&cap;if(z&goal)return true;}return false;};
 const pool=board.parts.length,mark=new Uint8Array(pool),stack=new Int16Array(pool);
 function topology(m,depth){mark.fill(0);const movable=seed.missing.slice();for(let i=0;i<n;i++){if(m&bit[i])movable.push(board.tiles[i][0]);else mark[i]=1;}
  let branch=null,explain='';function choose(q,why){if(branch===null||pop(q)<pop(branch)){branch=q;explain=why;}}
  for(let i=0;i<pool;i++)if(!mark[i]){let tail=1,head=0,size=0,minX=board.S,minY=board.S,maxX=0,maxY=0,edge=0n;stack[0]=i;mark[i]=2;
   while(head<tail){const k=stack[head++],z=board.parts[k];size+=z.area;minX=Math.min(minX,z.minX);minY=Math.min(minY,z.minY);maxX=Math.max(maxX,z.maxX);maxY=Math.max(maxY,z.maxY);
    for(const t of board.edges[k])if(!mark[t]){mark[t]=2;stack[tail++]=t;}else if(mark[t]===1)edge|=bit[t];}
   if(size%2){choose(edge,'odd');continue;}
   const W=maxX-minX,H=maxY-minY,ok=k=>area(k)<=size&&((k<=W&&k+1<=H)||(k+1<=W&&k<=H));
   const current=movable.filter(ok);
   if(areaYes(size,current))continue;
   if(depth===limit){choose(0n,'atLimit');return [0n,'atLimit'];}
   const key=[size,Math.min(W,H),Math.max(W,H)].join('/');let possible=forbiddenCache.get(key);if(possible===undefined){possible=areaYes(size,allLabels.filter(ok));forbiddenCache.set(key,possible);}
   if(!possible){choose(edge,'shape');continue;}
   let additions=0n;for(let z=0;z<n;z++)if(!(m&bit[z])&&ok(board.tiles[z][0]))additions|=bit[z];choose(edge|additions,'fixed');
  }return [branch,explain];
 }
 let capped=false;
 function visit(m,depth){if(visited.has(m))return;visited.add(m);if(visited.size>budget){capped=true;return;}
  const [branch,why]=topology(m,depth);
  if(branch===null){survivors.push(m.toString(16));return;}
  stats[why]++;if(depth===limit)return;
  for(let q=branch;q&&!capped;q&=q-1n){stats.branches++;visit(m|(q&-q),depth+1);}
 }
 for(const m of minimal){visit(m,pop(m));if(capped)break;}
 return {limit,budget,initial:rawCovers.length,minimal:minimal.length,states:visited.size,stats,possibleRemovedSets:survivors,capped};
};
const exact=(S,original,moved,missing,limit=1000000)=>{
 const flex=original.filter((_,i)=>(moved>>BigInt(i))&1n).map(t=>t[0]).concat(missing),keep=original.filter((_,i)=>!((moved>>BigInt(i))&1n));
 const full=(1n<<BigInt(S))-1n,rows=Array(S).fill(0n),sizes=Array.from({length:S+1},(_,j)=>(1n<<BigInt(j))-1n);
 for(const[k,x,y,w,h]of keep){const mask=sizes[w]<<BigInt(x);for(let j=y;j<y+h;j++){if(rows[j]&mask)throw Error('overlap');rows[j]|=mask;}}
 flex.sort((a,b)=>b-a);
 const trail=[];let nodes=0,capped=false,answer=null,deepest=0;
 function dfs(start,available){nodes++;if(nodes>limit){capped=true;return false;}let y=start;while(y<S&&rows[y]===full)y++;
  deepest=Math.max(deepest,trail.length);if(y===S){if(available!==0n)throw Error('did not use all labels');answer=trail.map(r=>r.slice());return true;}
  if(!available)return false;
  const free=full^rows[y],x=(free&-free).toString(2).length-1;
  for(let i=0;i<flex.length;i++)if(available>>BigInt(i)&1n){
   const k=flex[i];for(const [w,h]of[[k,k+1],[k+1,k]]){if(x+w>S||y+h>S)continue;const m=sizes[w]<<BigInt(x);let j=y;while(j<y+h&&!(rows[j]&m))j++;if(j!==y+h)continue;
    for(j=y;j<y+h;j++)rows[j]|=m;trail.push([k,x,y,w,h]);if(dfs(y,available^(1n<<BigInt(i))))return true;trail.pop();for(j=y;j<y+h;j++)rows[j]^=m;if(capped)return false;}}
  return false;
 }
 dfs(0,(1n<<BigInt(flex.length))-1n);
 return {moved:moved.toString(16),flexibleLabels:flex,nodes,deepest,capped,answer};
};
const seed=JSON.parse(fs.readFileSync(process.argv[2]||'seed98.json','utf8'));
const cls=signatures(seed),bits=w=>BigInt('0x'+w).toString(2).split('1').length-1;
const input=graph(seed),limits=[10,11];
for(const limit of limits){
 const result=necessary(input,seed,cls.allCovers,limit,2050000);
 if(result.capped)throw Error('incomplete components');
 if(result.possibleRemovedSets.some(h=>bits(h)!==limit))throw Error('smaller survivors need all supersets');
 const terminals=result.possibleRemovedSets.map(h=>exact(seed.second.side,seed.second.tiles,BigInt('0x'+h),seed.missing));
 if(terminals.some(t=>t.capped||t.answer))throw Error('terminal search not a proof of exclusion');
 console.log(JSON.stringify({limit,states:result.states,survivors:terminals.length,exactNodes:terminals.reduce((s,t)=>s+t.nodes,0)}));}
