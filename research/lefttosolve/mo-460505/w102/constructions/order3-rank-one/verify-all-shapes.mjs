/* W102 complete (3,2,2) cap exclusion. Fixed-order shape search and direct offset reconstruction. */
function verify(){
 const F=Array.from({length:27},(_,i)=>i), mod=x=>(x%3+3)%3, V=x=>[Math.floor(x/9),Math.floor(x/3)%3,x%3], E=z=>z.reduce((s,x)=>3*s+mod(x),0), A=F.map(x=>F.map(y=>E(V(x).map((v,i)=>v+V(y)[i])))), N=F.map(x=>E(V(x).map(v=>-v))), D=x=>Math.min(x,N[x]), S=(x,y,z)=>A[A[x][y]][z], dot=(x,y)=>mod(V(x).reduce((s,v,i)=>s+v*V(y)[i],0));
 const dirs=[1,3,4,5], P=F.filter(x=>x&&x===D(x));
 const lines=dirs.map((_,d)=>[0,1,2].map(b=>Array.from({length:9},(_,i)=>i).filter(i=>{const x=Math.floor(i/3),y=i%3;return mod([x,y,y-x,y+x][d])===b})));
 const incidence=Array.from({length:9},(_,i)=>lines.flatMap((ls,d)=>ls.filter(l=>l.includes(i)).map(l=>[d,...l.filter(j=>j!==i)])));
 const order=[0,1,2,3,6,4,5,7,8], out=[];
 for(const q of [[1,3,9,13],[1,3,10,12],[1,3,10,14]]){
  // Lexicographic translation classes, independently of the C++ bit-mask ordering.
  const C=new Map();
  for(let i=1;i<27;i++)for(let j=i+1;j<27;j++)for(let k=j+1;k<27;k++){
   const z=[0,i,j,k];let ok=true;
   for(let b=0;b<4;b++)for(let c=b+1;c<4;c++){if([9,...q].includes(D(A[z[b]][N[z[c]]])))ok=false;for(let d=c+1;d<4;d++)if([0,18].includes(S(z[b],z[c],z[d])))ok=false;}
   if(!ok)continue;
   const translations=z.map(x=>z.map(y=>A[y][N[x]]).sort((a,b)=>a-b));
   translations.sort((a,b)=>{for(let i=0;i<4;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});
   C.set(translations[0].join(","),translations[0]);
  }
  const cs=[...C.values()], n=cs.length, pl=cs.map(z=>P.find(f=>z.every(x=>dot(f,x)===0))??-1);
  const gs=dirs.map(()=>Array.from({length:n*n*n},()=>null)), pair=dirs.map(()=>Array.from({length:n*n},()=>false));let groupTriples=0;
  for(let d=0;d<4;d++)for(let a=0;a<n;a++)for(let b=a;b<n;b++)for(let c=b;c<n;c++){
   const h=new Set(cs[a].flatMap(x=>cs[b].flatMap(y=>cs[c].map(z=>S(x,y,z))))), g=F.filter(x=>[0,A[18][dirs[d]],A[18][N[dirs[d]]]].every(t=>!h.has(A[t][N[x]])));
   if(!g.length)continue;
   const fs=new Set([pl[a],pl[b],pl[c]].filter(x=>x>=0));if(fs.size>1)throw Error("two planar classes");
   if(pl[a]>=0&&pl[a]===pl[b]&&pl[a]===pl[c]){groupTriples++;if(g.length!==9||g.some(x=>dot(pl[a],x)!==(dot(pl[a],dirs[d])?mod(-dot(pl[a],9)):dot(pl[a],9))))throw Error("planar formula")}
   for(const [x,y,z] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]){gs[d][(x*n+y)*n+z]=g;pair[d][x*n+y]=true;}
  }
  const state=Array(9).fill(-1);let leaves=0,feasible=0,nodes=0,offsetChecks=0;
  const get=(d,l)=>gs[d][(state[l[0]]*n+state[l[1]])*n+state[l[2]]];
  function offsets(){
   const g=lines.map((ls,d)=>ls.map(l=>get(d,l))), gset=g.map(ls=>ls.map(a=>new Set(a)));
   // Row and column triples with identical total; the main diagonal fixes the remaining cell entry.
   const row=Array.from({length:27},()=>[]), col=Array.from({length:27},()=>[]);
   for(const x of g[0][0])for(const y of g[0][1])for(const z of g[0][2])row[S(x,y,z)].push([x,y,z]);
   for(const x of g[1][0])for(const y of g[1][1])for(const z of g[1][2])col[S(x,y,z)].push([x,y,z]);
   for(const T of F)for(const r of row[T])for(const c of col[T])for(const d of g[2][0]){
    const x=S(r[2],N[A[c[0]][c[1]]],N[d]);
    const f=[0,0,r[0],0,x,A[r[1]][N[x]],c[0],A[c[1]][N[x]],S(r[2],N[A[c[0]][c[1]]],x)];
    offsetChecks++;
    if([2,3].every(k=>lines[k].every((l,b)=>gset[k][b].has(S(f[l[0]],f[l[1]],f[l[2]])))))return true;
   }
   return false;
  }
  function dfs(depth){nodes++;if(depth===9){leaves++;if(offsets())feasible++;return;}
   const p=order[depth];
   for(let i=0;i<n;i++){
    if(depth===0&&pl[i]>=0)continue;
    if(!incidence[p].every(([d,a,b])=>{const x=state[a],y=state[b];if(x>=0&&y>=0)return !!gs[d][(i*n+x)*n+y];if(x>=0)return pair[d][i*n+x];if(y>=0)return pair[d][i*n+y];return true;}))continue;
    state[p]=i;dfs(depth+1);state[p]=-1;
   }
  }
  dfs(0);
  out.push({q,n,planar:pl.filter(x=>x>=0).length,groupTriples,nodes,leaves,offsetChecks,feasible});
 }
 const expected=[[35,18,672,23664],[12,6,224,2],[16,12,448,2786]];
 if(out.some((x,i)=>[x.n,x.planar,x.groupTriples,x.leaves].join()!==expected[i].join()||x.feasible))throw Error(JSON.stringify(out));
 return out;
}
console.log(JSON.stringify(verify()));
