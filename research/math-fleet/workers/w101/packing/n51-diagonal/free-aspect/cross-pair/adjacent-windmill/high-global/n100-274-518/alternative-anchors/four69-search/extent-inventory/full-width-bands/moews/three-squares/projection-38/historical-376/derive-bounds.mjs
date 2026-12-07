function contactAxes(side,tiles){
 const result=[];
 for(const axis of [0,1]){
  const edges=tiles.flatMap(t=>[0,1].map(high=>[t[1+axis]+high*t[3+axis],t[2-axis],t[2-axis]+t[4-axis]]));
  const parent=edges.map((_,i)=>i),root=i=>{while(i!==parent[i]){parent[i]=parent[parent[i]];i=parent[i];}return i;};
  for(let i=0;i<edges.length;i++)for(let j=0;j<i;j++){
   const [p,a,b]=edges[i],[q,c,d]=edges[j];
   if(p===q&&(p===0||p===side||Math.max(a,c)<Math.min(b,d)))parent[root(i)]=root(j);
  }
  const representatives=[...new Set(edges.map((_,i)=>root(i)))],ids=edges.map((_,i)=>representatives.indexOf(root(i)));
  const nodes=representatives.map(i=>edges[i][0]),ends=tiles.map((_,i)=>[ids[2*i],ids[2*i+1]]);
  result.push({nodes,ends,bottom:nodes.indexOf(0),top:nodes.indexOf(side)});
 }
 return result;
}
function fixedExtentBounds(side,tiles,free=new Set()){
 const [X,Y]=contactAxes(side,tiles),nx=X.nodes.length,N=nx+Y.nodes.length,T=tiles.length,matrix=[];
 const empty=()=>Array(N+T+1).fill(0n);
 function pin(node,value){const row=empty();row[node]=1n;row[N+T]=BigInt(value);matrix.push(row);}
 pin(X.bottom,0);pin(X.top,side);pin(Y.bottom+nx,0);pin(Y.top+nx,side);
 for(let i=0;i<T;i++){
  if(free.has(i))continue;
  const[l,r]=X.ends[i],[b,t]=Y.ends[i],row=empty();row[r]++;row[l]--;row[nx+t]--;row[nx+b]++;row[N+i]=1n;matrix.push(row);
 }
 const abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){const z=a%b;a=b;b=z;}return a;};
 const pivot=new Array(N).fill(-1);let rank=0;for(let v=0;v<N;v++){let at=rank;while(at<matrix.length&&!matrix[at][v])at++;if(at===matrix.length)continue;
  [matrix[rank],matrix[at]]=[matrix[at],matrix[rank]];const basis=matrix[rank];if(basis[v]<0n)for(let j=0;j<basis.length;j++)basis[j]=-basis[j];
  for(let r=0;r<matrix.length;r++)if(r!==rank&&matrix[r][v]){const old=matrix[r],d=old[v],scale=basis[v],fresh=old.map((val,j)=>scale*val-d*basis[j]),content=fresh.reduce(gcd,0n);matrix[r]=content>1n?fresh.map(x=>x/content):fresh;}pivot[v]=rank++;}
 function difference(a,b){if(pivot[a]<0||pivot[b]<0)return null;const A=matrix[pivot[a]],B=matrix[pivot[b]],den=A[a]*B[b],row=A.map((v,i)=>A[a]*B[i]-B[b]*v);for(let j=0;j<N;j++)if(j!==a&&j!==b&&row[j])return null;
  const constant=row[N+T],error=row.slice(N,N+T).reduce((s,v)=>s+abs(v),0n);return{low:(constant-error).toString(),high:(constant+error).toString(),denominator:den.toString(),constant:constant.toString(),signCoefficients:row.slice(N,N+T).map(String)};}
 const bounds=tiles.map((t,i)=>[difference(...X.ends[i]),difference(...Y.ends[i].map(j=>nx+j))]);return{rank,variables:N,bounds};}
export {contactAxes,fixedExtentBounds};
