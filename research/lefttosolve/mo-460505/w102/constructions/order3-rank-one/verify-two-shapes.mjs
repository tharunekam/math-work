/* Exact two-shape obstruction, W102 (3,2,2) model. */
function replay() {
 const F=Array.from({length:27},(_,i)=>i), m=x=>(x%3+3)%3;
 const vec=x=>[Math.floor(x/9),Math.floor(x/3)%3,x%3], code=v=>v.reduce((s,x)=>3*s+m(x),0);
 const A=F.map(x=>F.map(y=>code(vec(x).map((v,i)=>v+vec(y)[i])))), N=F.map(x=>code(vec(x).map(v=>-v))), dir=x=>Math.min(x,N[x]);
 const add3=(x,y,z)=>A[A[x][y]][z], points=s=>F.filter(i=>s>>>i&1), mask=xs=>xs.reduce((s,x)=>s|(1<<x),0);
 const lines=Array.from({length:4},(_,d)=>Array.from({length:3},(_,b)=>Array.from({length:9},(_,i)=>i).filter(i=>{const x=Math.floor(i/3),y=i%3;return m([x,y,y-x,y+x][d])===b})));
 const todo=new Set(Array.from({length:510},(_,i)=>i+1)), pats=[];
 while(todo.size){const p=todo.values().next().value;pats.push(p);for(let x=0;x<3;x++)for(let y=0;y<3;y++)for(const s of [1,-1]){let t=0;for(let i=0;i<9;i++)if(p>>i&1)t|=1<<(3*m(s*Math.floor(i/3)+x)+m(s*(i%3)+y));todo.delete(t)}}
 if(pats.length!==46)throw Error("pattern census");
 const counts=pats.map(p=>lines.map(ls=>ls.map(l=>l.reduce((s,i)=>s+(p>>i&1),0))));
 const output=[];
 for(const q of [[1,3,9,13],[1,3,10,12],[1,3,10,14]]){
  const C=new Set();
  for(let i=1;i<27;i++)for(let j=i+1;j<27;j++)for(let k=j+1;k<27;k++){
   const z=[0,i,j,k];let ok=true;
   for(let b=0;b<4;b++)for(let c=b+1;c<4;c++){
    if([9,...q].includes(dir(A[z[b]][N[z[c]]])))ok=false;
    for(let d=c+1;d<4;d++)if([0,18].includes(add3(z[b],z[c],z[d])))ok=false;
   }
   if(ok)C.add(Math.min(...z.map(x=>mask(z.map(y=>A[y][N[x]])))));
  }
  const shapes=[...C].sort((a,b)=>a-b).map(points);let tested=0,local=0,total=0,moment=0,full=0;
  for(let i=0;i<shapes.length;i++)for(let j=i+1;j<shapes.length;j++){
   const G=[1,3,4,5].map(d=>Array.from({length:4},(_,n)=>{
    const [a,b,c]=[0,1,2].map(k=>shapes[k<n?j:i]);
    const sum=new Set(a.flatMap(x=>b.flatMap(y=>c.map(z=>add3(x,y,z)))));
    return F.filter(x=>[0,A[18][d],A[18][N[d]]].every(t=>!sum.has(A[t][N[x]])));
   }));
   const cache=Array.from({length:4},()=>new Map());
   function signatures(d,ns){
    const key=ns.join(",");if(cache[d].has(key))return cache[d].get(key);
    const tab=Array.from({length:27},()=>new Uint32Array(27));
    for(const u of G[d][ns[0]])for(const v of G[d][ns[1]])for(const w of G[d][ns[2]])tab[add3(u,v,w)][A[v][N[w]]]|=1<<A[v][w];
    cache[d].set(key,tab);return tab;
   }
   for(const ns of counts){tested++;if(ns.some((n,d)=>n.some(k=>!G[d][k].length)))continue;local++;
    const t=ns.map((n,d)=>signatures(d,n));let tot=false,mom=false,sol=false;
    for(const T of F){if(t.some(z=>!z[T].some(x=>x)))continue;tot=true;
     for(const r of F)if(t[0][T][r])for(const c of F)if(t[1][T][c]){
      const u=A[c][N[r]],v=A[c][r], dm=t[2][T][u],am=t[3][T][v];if(!dm||!am)continue;mom=true;
      let target=0;for(const x of points(t[0][T][r]))for(const y of points(t[1][T][c]))target|=1<<N[A[x][y]];
      for(const x of points(dm))for(const y of points(am))if(target>>>A[x][y]&1)sol=true;
     }
    }
    total+=+tot;moment+=+mom;full+=+sol;
   }
  }
  output.push({q,classes:shapes.length,patterns:pats.length,tested,local,total,moment,full});
 }
 const expected=[[35,27370,2070],[12,3036,690],[16,5520,1380]];
 if(output.some((x,i)=>[x.classes,x.tested,x.local].join()!=expected[i].join()||x.local!==x.total||x.local!==x.moment||x.full))throw Error(JSON.stringify(output));
 return output;
}
console.log(JSON.stringify(replay()));
