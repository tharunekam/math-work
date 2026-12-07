// Generate finite coordinate witnesses from arbitrary integer contact-line lifts.
// Run: node signed_squared_square_lifts.mjs perfect-square-seeds-21-24.jsonl 256
// Rows are [oldSide, [[oldSquareSide,x,y,width,height],...]].  Each
// output is [hex mask, new side, seed index, Gray-code halves, scale, tiles].
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
// A height excess of one generates oblong donors with the same squared-square
// contact system, including odd source sides. In that mode the limit bounds the
// parent label, and every accepted result has area S*(S+1).
export function edgeSystem(side,tiles,joinedCrossings) {
 const edges=[];
 for(const [,x,y,w,h] of tiles)edges.push([0,x,y,y+h],[0,x+w,y,y+h],[1,y,x,x+w],[1,y+h,x,x+w]);
 const par=edges.map((e,i)=>i);
 function root(i){while(i!==par[i]){par[i]=par[par[i]];i=par[i];}return i;}
 for (let i=0;i<edges.length;i++) for (let j=0;j<i;j++){
   const [axis,coordinate,low,high]=edges[i], [otherAxis,otherCoordinate,start,end]=edges[j];
   if(axis!==otherAxis || coordinate!==otherCoordinate)continue;
   const left=Math.max(low,start), right=Math.min(high,end);
   const point=axis===0?coordinate+","+left:left+","+coordinate;
   if(coordinate===0 || coordinate===side || left<right ||
      (left===right && joinedCrossings?.get(point)===axis)){
     par[root(i)]=root(j);
   }
 }
 const roots=[...new Set(edges.map((_,i)=>root(i)))],ids=edges.map((_,i)=>roots.indexOf(root(i))),n=roots.length,eqs=[];
 function eq(items){const row=Array(n).fill(0n);for(const [k,v] of items)row[k]+=BigInt(v);eqs.push(row);}
 function boundary(axis,c){return ids[edges.findIndex(e=>e[0]===axis&&e[1]===c)];}
 return {ids, bound:[boundary(0,0),boundary(1,0),boundary(0,side),boundary(1,side)],coord:roots.map(i=>edges[i][1])};}
export function allLifts(side,tiles,limit=256,frameHeight=0,joinedCrossings,
    outerWidthLimit = frameHeight === 1 ? limit : Infinity){
 if (![0,1,2].includes(frameHeight)) throw Error('frame height must be 0, 1, or 2');
 if (!(outerWidthLimit > 0) || (outerWidthLimit !== Infinity && !Number.isSafeInteger(outerWidthLimit)))
   throw Error('outer width limit must be a positive integer or Infinity');
 const {ids,bound,coord}=edgeSystem(side,tiles,joinedCrossings),N=coord.length,T=tiles.length,m=T+4,A=[];
 function gcd(p,q){p=p<0n?-p:p;q=q<0n?-q:q;while(q){let u=p%q;p=q;q=u;}return p;}
 function egcd(a,b){if(b===0n)return [a,1n,0n];const [g,s,t]=egcd(b,a%b);return [g,t,s-(a/b)*t];}
 const homogeneous=[];
 function addEquation(items){
   const row=Array(N).fill(0n);
   for(const [i,coefficient] of items)row[i]+=BigInt(coefficient);
   homogeneous.push(row);
 }
 addEquation([[bound[0],1]]);
 addEquation([[bound[1],1]]);
 addEquation([[bound[2],1],[bound[3],-1]]);
 for(let i=0;i<T;i++){
   const [l,r,b,t]=ids.slice(4*i,4*i+4);
   addEquation([[r,1],[l,-1],[b,1],[t,-1]]);
 }
 const pivots=[];
 let hRank=0;
 for(let column=0;column<N&&hRank<homogeneous.length;column++){
   let pivot=hRank;
   while(pivot<homogeneous.length&&!homogeneous[pivot][column])pivot++;
   if(pivot===homogeneous.length)continue;
   [homogeneous[hRank],homogeneous[pivot]]=[homogeneous[pivot],homogeneous[hRank]];
   for(let row=0;row<homogeneous.length;row++){
     if(row===hRank||!homogeneous[row][column])continue;
     const a=homogeneous[hRank][column],b=homogeneous[row][column];
     let next=homogeneous[row].map((entry,i)=>a*entry-b*homogeneous[hRank][i]);
     const d=next.reduce(gcd,0n);
     if(d>1n)next=next.map(entry=>entry/d);
     homogeneous[row]=next;
   }
   pivots.push(column);
   hRank++;
 }
 if(hRank!==N-1)return {status:'not one-dimensional',N,rank:hRank};
 const free=Array.from({length:N},(_,i)=>i).find(i=>!pivots.includes(i));
 let denominator=1n;
 for(let j=0;j<hRank;j++){
   const d=homogeneous[j][pivots[j]];
   denominator=denominator/gcd(denominator,d)*(d<0n?-d:d);
 }
 let v=Array(N).fill(0n);
 v[free]=denominator;
 for(let j=0;j<hRank;j++)v[pivots[j]]=-homogeneous[j][free]*denominator/homogeneous[j][pivots[j]];
 const common=v.reduce(gcd,0n);
 v=v.map(x=>x/common);
 if(v[bound[2]]===0n)return {status:'zero-side null direction',N,rank:hRank};
 if(v[bound[2]]<0n)v=v.map(x=>-x);
 const gauge=Array(N).fill(0n);let g=0n;for(let i=0;i<N&&g!==1n;i++)if(v[i]){const [d,u,w]=egcd(g,v[i]);for(let j=0;j<i;j++)gauge[j]*=u;gauge[i]=w;g=d;}
 if(g!==1n)throw Error('nonprimitive');
 function eq(xs,idx){const row=Array(N+T+1).fill(0n);for(const [k,val] of xs)row[k]+=BigInt(val);if(idx!==undefined)row[N+idx]=1n;A.push(row);}
 eq([[bound[0],1]]);eq([[bound[1],1]]);eq([[bound[2],1],[bound[3],-1]],T);A.push([...gauge,...Array(T+1).fill(0n)]);
 for(let j=0;j<T;j++){let [l,r,b,u]=ids.slice(4*j,4*j+4);eq([[r,1],[l,-1],[b,1],[u,-1]],j);}
 let q=0,P=[];for(let j=0;j<N&&q<m;j++){let y=q;while(y<m&&!A[y][j])y++;if(y===m)continue;[A[y],A[q]]=[A[q],A[y]];
 for(let i=0;i<m;i++)if(i!==q&&A[i][j]){const a=A[q][j],b=A[i][j];let row=A[i].map((x,k)=>a*x-b*A[q][k]),d=row.reduce(gcd,0n);if(d>1n)row=row.map(x=>x/d);A[i]=row;}P.push(j);q++;}
 if(q!==N)return {status:'multiple free directions',N,rank:q};
 const den=A.map((r,i)=>i<N?Number(r[i]):0),rhs=A.map(row=>row.slice(N).map(Number)),basis=v.map(Number);
 if(rhs.some(row=>row.reduce((z,c)=>z+Math.abs(c),0)>2**47)||den.some(d=>!Number.isSafeInteger(d)))throw Error('integer precision bound');
 if(basis.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe null direction');
 const maxWidth=Math.min(outerWidthLimit,Math.sqrt(T*limit*(limit+1)));
 const half=Math.floor(T/2), map=new Map, dims=rhs.map((r,i)=>i).filter(i=>Math.abs(den[i])!==1 && rhs[i].some(x=>x));
 const key=(sum,sgn)=>dims.map(i=>{let x=sum[i]*sgn, d=Math.abs(den[i]);return d?((x%d)+d)%d:x;}).join(',');
 function halves(start,count,callback){const b=rhs.map(r=>-r.slice(start,start+count).reduce((z,c)=>z+c,0)),n=2**count;// The outer-frame equation has width minus height equal to -frameHeight.
 // Count that fixed right-hand side once across the two disjoint halves.
 if(start===0){
   for(let i=0;i<m;i++)b[i]-=frameHeight*rhs[i][T];
 }
 for(let j=0;j<n;j++){let gray=j^(j>>1);if(j){let diff=j&-j,axis=31-Math.clz32(diff),sgn=(diff&gray)?2:-2;for(let i=0;i<m;i++)b[i]+=sgn*rhs[i][start+axis];}callback(gray,b);}}
 halves(0,half,(gray,b)=>{let k=key(b,1);if(!map.has(k))map.set(k,[]);map.get(k).push([gray,b.slice(0,N)]);});
 let signed=0,valid=0,replayed=0,checked=0;const out=new Map,bySide=new Map;
 halves(half,T-half,(gray,b)=>{let list=map.get(key(b,-1));if(!list)return;for(let [m0,a] of list){signed++;const z=a.map((x,i)=>(x+b[i])/den[i]);if(z.some(x=>!Number.isInteger(x)))throw Error('residue');const s0=z[bound[2]],sv=basis[bound[2]],low=Math.ceil((1-s0)/sv),high=Math.floor((maxWidth-s0)/sv);
 for(let t=low;t<=high;t++){checked++;const S=s0+t*sv;if(S<=0||(!frameHeight&&S%2))continue;let ds=[],mask=0n,area=0,ok=true;for(let i=0;i<T;i++){let [l,r,bt,u]=ids.slice(4*i,4*i+4),x=z[l]+t*basis[l],y=z[bt]+t*basis[bt],w=z[r]-z[l]+t*(basis[r]-basis[l]),h=z[u]-z[bt]+t*(basis[u]-basis[bt]),k=Math.min(w,h);
 if(k<1||k>limit||Math.abs(w-h)!==1||x<0||y<0||x+w>S||y+h>S+frameHeight||mask&(1n<<BigInt(k-1))||ds.some(([,xx,yy,ww,hh])=>x<xx+ww&&xx<x+w&&y<yy+hh&&yy<y+h)){ok=false;break;}
 mask|=1n<<BigInt(k-1);ds.push([k,x,y,w,h]);area+=w*h;}
 if(ok&&area===S*(S+frameHeight)){valid++;let key=mask.toString(16);if(!out.has(key))out.set(key,[S,ds,[m0,gray,t]]);}
 }}
 });return {status:'rigid modulo scale',N,signed,checked,valid,out,T,integerNullDirection:basis};
}
// Keep the square-catalog CLI usable when this module is imported for donors.
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const cap=Number(process.argv[3]||256),seeds=readFileSync(process.argv[2],"utf8").trim().split(/\r?\n/);
  const seen=new Set();
  for(let i=0;i<seeds.length;i++) {
   const [side,tiles]=JSON.parse(seeds[i]);
   const result=allLifts(side,tiles,cap);
   if(result.status!=="rigid modulo scale"){console.error(i,result.status);continue;}
   for(const [mask,[s,arr,certificate]] of result.out){
    if(seen.has(mask))continue;seen.add(mask);
    console.log(JSON.stringify([mask,s,i,...certificate,arr]));
   }
  }
}
