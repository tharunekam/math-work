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
  if(signs.some(x=>x!==1n&&x!==-1n))throw Error('each original piece must be an oblong');
  const height=Math.max(...poses.map(p=>p[1]+p[3])),width=Math.max(...poses.map(p=>p[0]+p[2]));
  const check=(r)=>r[n]*BigInt(height)+r.slice(0,n).reduce((v,x,j)=>v+x*signs[j],0n);
  for(let i=0;i<n;i++)if(check(short[i])-det!==2n*det*BigInt(Math.min(poses[i][2],poses[i][3])))throw Error('original tile not recovered');
  if(check(boundary)!==det*BigInt(width))throw Error('original exterior not recovered');
  return {det,short,boundary,nodes:nodes.length,sourceSide:height,sourceWidth:width};
}

const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r;}return a;}
function signSumCriterion(coeffs){
  let radius=0n,base=0n,g=0n;for(const c of coeffs){radius+=abs(c);base-=c;g=gcd(g,2n*c);}
  return target=>abs(target)<=radius&&(g===0n?target===base:(target-base)%g===0n);
}
export function rationalCandidates(eq,side,allowed){
  const d=eq.det,n=eq.short.length,S=BigInt(side);
  const frame=signSumCriterion(eq.boundary.slice(0,n))(S*(d-eq.boundary[n]));
  const labels=eq.short.map(row=>{const feasible=signSumCriterion(row.slice(0,n));return allowed.filter(k=>feasible(d*(2n*BigInt(k)+1n)-S*row[n]));});
  return {frame,labels};
}

export function makePermitted(anchors, rules) {
  const byLabel=Array(258).fill(0n),options=[];
  const types=rules.map(row=>[row[0],BigInt('0x'+row[1])]);
  for(const [owner,first,raw] of anchors) {
    const m=BigInt('0x'+raw),d=new Map();
    function add(k,v){if(!d.has(k))d.set(k,[]);d.get(k).push(v);byLabel[k]|=1n<<BigInt(owner);}
    for(let x=m;x;x&=x-1n){const b=x&-x;add(b.toString(2).length,b);}
    for(const [k,v] of types)if((v&m)===v)add(k,v);
    options[owner]={raw:m,labels:d};
  }
  return {availability:byLabel,owners:options,allOwners:(1n<<BigInt(options.length))-1n};
}
export function testDiagram(poses,sourceSide,targetSide,permitted) {
  const xs=contactEquations(poses,sourceSide),ys=contactEquations(poses.map(([x,y,w,h])=>[y,x,h,w]),sourceSide);
  const ks=permitted.availability.map((v,k)=>v?k:0).filter(Boolean);
  const A=rationalCandidates(xs,targetSide,ks),B=rationalCandidates(ys,targetSide,ks);
  const axis=[xs.det.toString(),ys.det.toString()],nodeCounts=[xs.nodes,ys.nodes];
  if(!A.frame||!B.frame)return {axis,nodeCounts,frame:[A.frame,B.frame],slots:[],allSlots:0,cover:[]};
  const slots=A.labels.map((l,i)=>l.filter(k=>B.labels[i].includes(k)));
  let candidates=permitted.allOwners;
  for(const labels of slots){
    let choices=0n;for(const k of labels)choices|=permitted.availability[k];
    candidates&=choices;
  }
  let allSlots=0;const cover=[],uncovered=[];
  for(let z=candidates;z;z&=z-1n){
    const id=(z&-z).toString(2).length-1,owner=permitted.owners[id];allSlots++;
    let union=0n;
    for(const l of slots)for(const k of l)for(const m of owner.labels.get(k)??[])union|=m;
    if(union===owner.raw)cover.push(id);else uncovered.push([id,(owner.raw^union).toString(16)]);
  }
  return {axis,nodeCounts,frame:[A.frame,B.frame],slots,allSlots,cover,uncovered};
}

export function disjointSlotCovers(raw,bySlot,limit=3000000) {
 const n=bySlot.length,pool=[],seen=new Set();
 for(let i=0;i<n;i++)for(const [k,m]of bySlot[i]){
   const key=i+','+k+','+m;if(seen.has(key))continue;seen.add(key);
   pool.push({slot:i,label:k,leaves:m,mask:m|(1n<<BigInt(100+i))});
 }
 const target=raw|(((1n<<BigInt(n))-1n)<<100n),byBit=new Map();
 for(const row of pool)for(let x=row.mask;x;x&=x-1n){const b=x&-x;if(!byBit.has(b))byBit.set(b,[]);byBit.get(b).push(row);}
 let nodes=0,capped=false,complete=0;
 const cuts=[],first=[];
 function visit(rem){
   if(nodes++>=limit){capped=true;return;}
   if(!rem){complete++;if(first.length<8)first.push(cuts.map(q=>[q.slot,q.label,q.leaves.toString(16)]));return;}
   let best=null;
   for(let x=rem;x;x&=x-1n){
    const bit=x&-x;
    const choices=(byBit.get(bit)??[]).filter(r=>(r.mask&rem)===r.mask);
    if(!choices.length)return;
    if(best===null||choices.length<best.length)best=choices;
   }
   for(const r of best){cuts.push(r);visit(rem^r.mask);cuts.pop();if(capped)return;}
 }
 visit(target);
 return {nodes,capped,complete,first};
}
export function orientationsFromLabels(eq,side,labels){
 const n=eq.short.length,d=eq.det,S=BigInt(side),v=labels.map(k=>2n*BigInt(k)+1n);
 return eq.short.map(row=>row.slice(0,n).reduce((total,a,j)=>total+a*v[j],-row[n]*S));
}

export function recoverContactDiagram(poses,sourceSide,targetSide,assigned,xEq,yEq) {
  const ySigns=orientationsFromLabels(xEq,targetSide,assigned);
  if(ySigns.some(q=>q!==xEq.det&&q!==-xEq.det))return null;
  const xSigns=orientationsFromLabels(yEq,targetSide,assigned);
  if(xSigns.some((q,i)=>q*xEq.det!==-ySigns[i]*yEq.det))return null;
  const h=assigned.map((k,i)=>k+Number(ySigns[i]<0n)),w=assigned.map((k,i)=>k+Number(ySigns[i]>0n));
  function levels(axis,dimensions){
    const g=horizontalSegments(axis,sourceSide),coord=new Array(g.nodes.length).fill(null);coord[g.bottom]=0;coord[g.top]=targetSide;
    for(let pass=0;pass<g.nodes.length;pass++){
      let changed=false;
      for(let i=0;i<axis.length;i++){
        const [a,b]=g.ends[i],v=dimensions[i];
        if(coord[a]!==null&&coord[b]!==null){if(coord[b]-coord[a]!==v)return null;}
        else if(coord[a]!==null){coord[b]=coord[a]+v;changed=true;}
        else if(coord[b]!==null){coord[a]=coord[b]-v;changed=true;}
      }
      if(!changed)break;
    }
    if(coord.some(x=>x===null||x<0||x>targetSide))return null;
    return g.ends.map(([a,b])=>coord[a]);
  }
  const X=levels(poses.map(([x,y,w,h])=>[y,x,h,w]),w),Y=levels(poses,h);
  if(X===null||Y===null)return null;
  const restored=assigned.map((k,i)=>[k,X[i],Y[i],w[i],h[i]]);
  const borders=[...new Set(restored.flatMap(p=>[p[1],p[1]+p[3]]))].sort((a,b)=>a-b);
  if(borders[0]!==0||borders.at(-1)!==targetSide)return null;
  for(const x of borders.slice(0,-1)){
    let y=0;for(const p of restored.filter(p=>p[1]<=x&&x<p[1]+p[3]).sort((a,b)=>a[2]-b[2])){
      if(p[2]!==y)return null;y+=p[4];
    }
    if(y!==targetSide)return null;
  }
  return restored;
}
