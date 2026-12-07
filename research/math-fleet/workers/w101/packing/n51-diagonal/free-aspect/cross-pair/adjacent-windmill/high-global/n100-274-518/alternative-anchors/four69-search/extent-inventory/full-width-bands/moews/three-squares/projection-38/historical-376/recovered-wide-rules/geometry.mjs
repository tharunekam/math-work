function edgeSystem(side,tiles,joinedCrossings) {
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
function prepareReplay(side,tiles){const frameHeight=1,outerWidthLimit=353,minimumWidth=1,joinedCrossings=undefined;
 if(!Number.isSafeInteger(minimumWidth)||minimumWidth<1)throw Error("Invalid minimum outer width");
 if (![0,1,2].includes(frameHeight)) throw Error('frame height must be 0, 1, or 2');
 if (!(outerWidthLimit > 0) || (outerWidthLimit !== Infinity && !Number.isSafeInteger(outerWidthLimit)))
   throw Error('outer width limit must be a positive integer or Infinity');
 const {ids,bound,coord}=edgeSystem(side,tiles,joinedCrossings),N=coord.length,T=tiles.length,m=T+4,A=[];
 function gcd(p,q){p=p<0n?-p:p;q=q<0n?-q:q;while(q){let u=p%q;p=q;q=u;}return p;}
 function egcd(a,b){if(b===0n)return [a,1n,0n];const [g,s,t]=egcd(b,a%b);return [g,t,s-(a/b)*t];}
 const cn=coord.map(BigInt),primitive=cn.reduce(gcd,0n),v=cn.map(x=>x/primitive),gauge=Array(N).fill(0n);let g=0n;for(let i=0;i<N&&g!==1n;i++)if(v[i]){const [d,u,w]=egcd(g,v[i]);for(let j=0;j<i;j++)gauge[j]*=u;gauge[i]=w;g=d;}
 if(g!==1n)throw Error('nonprimitive');
 function eq(xs,idx){const row=Array(N+T+1).fill(0n);for(const [k,val] of xs)row[k]+=BigInt(val);if(idx!==undefined)row[N+idx]=1n;A.push(row);}
 eq([[bound[0],1]]);eq([[bound[1],1]]);eq([[bound[2],1],[bound[3],-1]],T);A.push([...gauge,...Array(T+1).fill(0n)]);
 for(let j=0;j<T;j++){let [l,r,b,u]=ids.slice(4*j,4*j+4);eq([[r,1],[l,-1],[b,1],[u,-1]],j);}
 let q=0,P=[];for(let j=0;j<N&&q<m;j++){let y=q;while(y<m&&!A[y][j])y++;if(y===m)continue;[A[y],A[q]]=[A[q],A[y]];
 for(let i=0;i<m;i++)if(i!==q&&A[i][j]){const a=A[q][j],b=A[i][j];let row=A[i].map((x,k)=>a*x-b*A[q][k]),d=row.reduce(gcd,0n);if(d>1n)row=row.map(x=>x/d);A[i]=row;}P.push(j);q++;}
 if(q!==N)return {status:'multiple free directions',N,rank:q};
 const den=A.map((r,i)=>i<N?Number(r[i]):0),rhs=A.map(row=>row.slice(N).map(Number)),basis=v.map(Number);
 if(rhs.some(row=>row.reduce((z,c)=>z+Math.abs(c),0)>2**47)||den.some(d=>!Number.isSafeInteger(d)))throw Error('integer precision bound');

 const half=Math.floor(T/2);
 return function replay(m0,m1,t){
   const signs=tiles.map((_,j)=>j<half?((m0>>j)&1)*2-1:((m1>>(j-half))&1)*2-1);
   const coord=rhs.slice(0,N).map((row,i)=>{
     const v=signs.reduce((z,sgn,j)=>z+sgn*row[j],-row[T]);
     if(v%den[i])throw Error("nonintegral point");
     return v/den[i]+t*basis[i];
   });
   for(const row of rhs.slice(N))if(signs.reduce((z,sgn,j)=>z+sgn*row[j],-row[T])!==0)throw Error("inconsistent exterior");
   const S=coord[bound[2]],H=coord[bound[3]];
   if(coord[bound[0]]!==0||coord[bound[1]]!==0||H!==S+1)throw Error("frame");
   return [S,H,tiles.map((_,i)=>{const [l,r,b,u]=ids.slice(4*i,4*i+4),x=coord[l],y=coord[b],w=coord[r]-x,h=coord[u]-y;return[Math.min(w,h),x,y,w,h];})];
 };
}
function verifySlabs(W,H,tiles,mask){
 let bits=0n;const events=new Set([0,W]);
 for(const [k,x,y,w,h]of tiles){if(!Number.isInteger(x)||!Number.isInteger(y)||!Number.isInteger(w)||!Number.isInteger(h)||k<1||k>126||Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>W||y+h>H)throw Error("dimensions");
  const bit=1n<<BigInt(k-1);if(bits&bit)throw Error("duplicate label");bits|=bit;events.add(x);events.add(x+w);
 }
 if(bits.toString(16)!==mask)throw Error("mask");
 const cuts=[...events].sort((a,b)=>a-b);for(let j=1;j<cuts.length;j++){
  const x=cuts[j-1],rows=tiles.filter(t=>t[1]<=x&&t[1]+t[3]>x).sort((a,b)=>a[2]-b[2]);
  let at=0;for(const t of rows){if(t[2]!==at)throw Error("open or overlapping slab");at+=t[4];}if(at!==H)throw Error("slab height");
 }
 return cuts.length-1;
}
export {prepareReplay,verifySlabs};
