// Equalities for the two sides of every input oblong are evaluated exactly.
// Nodes are maximal contiguous horizontal boundary segments of the input tiling.
export function horizontalSegments(poses,side) {
  const at=new Map();
  for(let i=0;i<poses.length;i++){
    const [x,y,w,h]=poses[i];
    for(const [height,top] of [[y,0],[y+h,1]]){
      if(!at.has(height))at.set(height,[]);
      at.get(height).push([x,x+w,i,top]);
    }
  }
  const ends=poses.map(()=>[null,null]),nodes=[];
  for(const [y,intervals] of [...at].sort((a,b)=>a[0]-b[0])){
    intervals.sort((a,b)=>a[0]-b[0]||b[1]-a[1]);
    let hi=-1,id=-1;
    for(const [x,r,i,top] of intervals){
      if(x>hi){id=nodes.length;nodes.push([y,x,r]);hi=r;}
      else{hi=Math.max(hi,r);nodes[id][2]=hi;}
      ends[i][top]=id;
    }
  }
  const width=Math.max(...poses.map(([x,,w])=>x+w)),height=Math.max(...poses.map(([,y,,h])=>y+h));
  const bottom=nodes.findIndex(v=>v[0]===0&&v[1]===0&&v[2]===width);
  const top=nodes.findIndex(v=>v[0]===height&&v[1]===0&&v[2]===width);
  if(bottom<0||top<0||ends.some(([b,t])=>b===null||t===null||b===t))throw Error('invalid complete boundary');
  return {ends,nodes,bottom,top};
}

function adjugate(matrix) {
  const m=matrix.length;
  if(!m)return {matrix:[],det:1n};
  const a=matrix.map((row,i)=>[...row.map(BigInt),...Array.from({length:m},(_,j)=>BigInt(i===j))]);
  let prev=1n;
  for(let p=0;p<m;p++){
    const pivot=a[p][p];if(pivot<=0n)throw Error('grounded Laplacian is not positive definite');
    for(let i=0;i<m;i++)if(i!==p){
      const t=a[i][p];
      for(let j=0;j<2*m;j++)if(j!==p){
        const u=pivot*a[i][j]-t*a[p][j];if(u%prev)throw Error('inexact fraction-free division');
        a[i][j]=u/prev;
      }
      a[i][p]=0n;
    }
    prev=pivot;
  }
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(a[i][j]!==BigInt(i===j)*prev)throw Error('adjugate identity');
  return {matrix:a.map(row=>row.slice(m)),det:prev};
}

export function contactEquations(poses,side) {
  const {nodes,ends,bottom,top}=horizontalSegments(poses,side);
  const inner=nodes.map((_,i)=>i).filter(i=>i!==bottom&&i!==top),pos=new Map(inner.map((v,i)=>[v,i]));
  const n=poses.length,m=inner.length;
  const lap=Array.from({length:m},()=>new Int32Array(m));
  const rhs=Array.from({length:m},()=>new Int32Array(n+1));
  for(let j=0;j<n;j++){
    const [lo,hi]=ends[j];
    for(const [u,v,sign] of [[lo,hi,1],[hi,lo,-1]]){
      if(!pos.has(u))continue;
      const i=pos.get(u);lap[i][i]++;if(pos.has(v))lap[i][pos.get(v)]--;
      if(v===top)rhs[i][n]++;
      rhs[i][j]+=sign;
    }
  }
  const {matrix,det}=adjugate(lap.map(row=>Array.from(row)));
  const potential=nodes.map((u,g)=>Array.from({length:n+1},(_,c)=>{
    if(g===bottom)return 0n;if(g===top)return c===n?det:0n;
    const i=pos.get(g);let z=0n;
    for(let j=0;j<m;j++)if(rhs[j][c])z+=matrix[i][j]*BigInt(rhs[j][c]);
    return z;
  }));
  const short=[],boundary=Array(n+1).fill(0n);
  for(let i=0;i<n;i++){
    const [lo,hi]=ends[i],d=potential[hi].map((v,j)=>v-potential[lo][j]);
    // 2*short = 2*height + (width-height) - 1.
    const row=d.map(x=>2n*x);row[i]+=det;
    short.push(row);
    if(lo===bottom){d[i]+=det;for(let j=0;j<=n;j++)boundary[j]+=d[j];}
  }
  const signs=poses.map(([x,y,w,h])=>BigInt(w-h));
  const squareSource=signs.every(v=>v===0n);
  if(!squareSource&&signs.some(x=>x!==1n&&x!==-1n))throw Error('mixed source shapes');
  const height=Math.max(...poses.map(p=>p[1]+p[3])),width=Math.max(...poses.map(p=>p[0]+p[2]));
  const check=(r)=>r[n]*BigInt(height)+r.slice(0,n).reduce((v,x,j)=>v+x*signs[j],0n);
  for(let i=0;i<n;i++)if(check(short[i])-(squareSource?0n:det)!==2n*det*BigInt(Math.min(poses[i][2],poses[i][3])))throw Error('original tile not recovered');
  if(check(boundary)!==det*BigInt(width))throw Error('original exterior not recovered');
  return {det,short,boundary,nodes:nodes.length,sourceSide:height,sourceWidth:width};
}


export function scanBand(poses,width,permitted,options={}) {
 const n=poses.length,transposed=poses.map(([x,y,w,h])=>[y,x,h,w]),eq=contactEquations(transposed,0),d=eq.det,mod=2n*d,split=n>>1;
 if(n>42)throw Error("half word limit");
 const wrap=x=>((x%mod)+mod)%mod,limit=options.maxHeight??470;
 const initialOwners=permitted,possible=[];const abs=t=>t<0n?-t:t;
 function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return abs(a);}
 const allOptions=eq.short.map(row=>{let span=0n,coef=0n,base=BigInt(width)*row[n]-d;
  for(let j=0;j<n;j++){span+=abs(row[j]);coef=gcd(coef,2n*row[j]);base-=row[j];}
  const mid=BigInt(width)*row[n]-d,labels=[];
  for(let k=1;k<=100;k++){const cost=2n*d*BigInt(k);if(cost>=mid-span&&cost<=mid+span&&(!coef?cost===base:(cost-base)%coef===0n))labels.push(k);}
  return labels;
 });
 function matchable(mask){const choices=allOptions.map(l=>l.filter(k=>mask&(1n<<BigInt(k-1)))).sort((a,b)=>a.length-b.length);
  if(!choices[0].length)return false;const used=new Int16Array(101).fill(-1);
  function augment(i,seen){for(const k of choices[i])if(!seen[k]){seen[k]=1;if(used[k]<0||augment(used[k],seen)){used[k]=i;return true;}}return false;}
  for(let i=0;i<n;i++)if(!augment(i,new Uint8Array(101)))return false;return true;
 }
 for(let i=0;i<permitted.length;i++)if(matchable(permitted[i]))possible.push(i);
 const center=BigInt(width)*eq.boundary[n],reach=eq.boundary.slice(0,n).reduce((a,b)=>a+abs(b),0n);
 if(!possible.length||center-reach>BigInt(limit)*d||center+reach<d)return {det:d.toString(),stats:{gated:1,matched:0,integer:0,permitted:0,recovered:0},out:[]};
 const a=eq.short,weights=Array.from({length:n},(_,i)=>[BigInt(i+1),BigInt((i*823117+15731)%42457+127),BigInt((i*i*7717+i*73137+30233)%63443+1)]);
 const cols=Array.from({length:n},(_,j)=>[0n,0n,0n]),rhs=[0n,0n,0n];
 for(let i=0;i<n;i++)for(let l=0;l<3;l++){
  const w=weights[i][l],target=d-BigInt(width)*a[i][n];rhs[l]+=w*target;
  for(let j=0;j<n;j++)cols[j][l]+=w*a[i][j];
 }
 for(const c of cols)for(let j=0;j<3;j++){rhs[j]+=c[j];c[j]=wrap(2n*c[j]);}
 const key=(u,v,w)=>(wrap(u)*mod+wrap(v))*mod+wrap(w);
 function walk(start,end,visit){let x=0n,y=0n,z=0n,mask=0;for(let i=0;i<2**(end-start);i++){
   if(i){const bit=i&-i;mask^=bit;const [a,b,c]=cols[start+31-Math.clz32(bit)];if(mask&bit){x+=a;y+=b;z+=c;}else{x-=a;y-=b;z-=c;}}
   visit(mask,x,y,z);
 }}
 const table=new Map();walk(0,split,(m,u,v,w)=>{const k=key(u,v,w);if(!table.has(k))table.set(k,[]);table.get(k).push(m);});
 const spaces=[horizontalSegments(transposed,0),horizontalSegments(poses,0)];
 function axis(graph,lens,side){
  const coord=Array(graph.nodes.length).fill(null);coord[graph.bottom]=0;coord[graph.top]=side;
  for(let t=0;t<coord.length;t++){let changed=false;for(let i=0;i<n;i++){const [u,v]=graph.ends[i],w=lens[i];
   if(coord[u]!==null&&coord[v]!==null){if(coord[v]-coord[u]!==w)return null;}
   else if(coord[u]!==null){coord[v]=coord[u]+w;changed=true;}else if(coord[v]!==null){coord[u]=coord[v]-w;changed=true;}
  }if(!changed)break;}if(coord.some(e=>e===null||e<0||e>side))return null;return graph.ends.map(([u])=>coord[u]);
 }
 const stats={matched:0,integer:0,permitted:0,recovered:0},out=[],unique=new Set();
 walk(split,n,(hi,x,y,z)=>{for(const lo of table.get(key(rhs[0]-x,rhs[1]-y,rhs[2]-z))??[]){stats.matched++;
  const signs=Array.from({length:n},(_,j)=>(j<split?lo>>j&1:hi>>(j-split)&1)?1n:-1n);
  const total=row=>{let v=BigInt(width)*row[n];for(let j=0;j<n;j++)v+=row[j]*signs[j];return v;};
  const ht=total(eq.boundary);if(ht<=0n||ht%d||ht/d>BigInt(limit))continue;const height=Number(ht/d);
  let mask=0n;const labels=[];for(const row of a){const v=total(row)-d;if(v<=0n||v%mod||v/mod>100n)break;
   const k=Number(v/mod),bit=1n<<BigInt(k-1);if(mask&bit)break;mask|=bit;labels.push(k);}
  if(labels.length!==n)continue;stats.integer++;
  const owners=possible.filter(i=>(mask&~initialOwners[i])===0n);if(!owners.length)continue;stats.permitted++;
  const uniqueKey=height+":"+mask.toString(16);if(unique.has(uniqueKey))continue;
  const widths=labels.map((k,i)=>k+Number(signs[i]<0n)),heights=labels.map((k,i)=>k+Number(signs[i]>0n)),X=axis(spaces[0],widths,width),Y=axis(spaces[1],heights,height);if(!X||!Y)continue;
  const board=labels.map((k,i)=>[k,X[i],Y[i],widths[i],heights[i]]);
  if(board.reduce((s,t)=>s+t[3]*t[4],0)!==width*height)continue;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){const a=board[i],b=board[j];if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4])throw Error('topology overlap');}
  unique.add(uniqueKey);stats.recovered++;out.push({width,height,hex:mask.toString(16),owners,tiles:board});
 }});
 return{det:d.toString(),stats,out};
}