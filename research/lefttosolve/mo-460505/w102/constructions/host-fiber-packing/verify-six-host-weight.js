// Independent physical-point replay for the six-host weighted section obstruction.
function replay(){
 const mod=x=>(x%3+3)%3,assert=(x,m)=>{if(!x)throw Error(m)};
 const code=a=>a.reduce((n,x)=>3*n+x,0), dec=n=>Array.from({length:5},(_,i)=>Math.floor(n/3**(4-i))%3);
 const norm=a=>{const s=a.find(x=>x);assert(s,"zero vector");return code(a.map(x=>mod(x*s)));};
 const P=Array.from({length:242},(_,i)=>i+1).filter(i=>norm(dec(i))===i);
 const D=[[1,0,0],[0,1,0],[0,0,1],[1,1,1]],Q=[[1,0],[0,1],[1,1],[1,2]];
 const E=[[[0,1,0],[0,0,1]],[[1,0,0],[0,0,1]],[[1,0,0],[0,1,0]],[[1,0,0],[0,1,0]]];
 const M=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3));
 const H=D.map(d=>code(d.concat([0,0]))), Hfull=P.filter(p=>p%9===0);
 const pair=Array.from({length:243},()=>[]);
 for(const a of P)for(const b of P)if(a!==b){const x=dec(a),y=dec(b);pair[a][b]=[norm(x.map((z,i)=>mod(z+y[i]))),norm(x.map((z,i)=>mod(z-y[i])))];}
 function host(m,g){const a=[];for(const q of Q)for(let t=0;t<3;t++){let u=mod(m[0]*q[0]+m[1]*q[1]),v=mod(m[2]*q[0]+m[3]*q[1]);a.push(norm(D[g].map((x,i)=>mod(t*x+u*E[g][0][i]+v*E[g][1][i])).concat(q)));}assert(new Set(a).size===12,"host");return a;}
 const L=D.map((_,g)=>M.map(m=>host(m,g)));
 const A0=host([0,0,0,0],0),A1=host([1,0,0,1],0);
 const cross=(a,b)=>a.filter(x=>b.includes(x)), uniq=a=>[...new Set(a)];
 const A2=L[0].filter(a=>!cross(a,A0).length&&!cross(a,A1).length);
 assert(A2.length===27,"third graph count");
 function cap(a){const s=new Set(a);for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)if(pair[a[i]][a[j]].some(x=>s.has(x)))return false;return true;}
 let doubleMax=0,tripleMax=0,doubleBranches=0,tripleBranches=0,shortages=0;
 const histogram={},maxima={},capCounts={};let completed=0,sections=0;
 function extension(hosts,forced){
  const occupied=new Uint8Array(243),used=new Uint8Array(243),forbidden=new Uint8Array(243),marks=new Int32Array(243);
  for(const p of Hfull.concat(hosts.flat()))occupied[p]=1;
  const pts=[];
  function add(p){assert(!used[p]&&!forbidden[p],"add");for(const q of pts)for(const x of pair[p][q])forbidden[x]++;used[p]=1;pts.push(p);}
  function pop(){const p=pts.pop();used[p]=0;for(const q of pts)for(const x of pair[p][q])forbidden[x]--;}
  for(const p of forced)add(p);
  const exterior=P.filter(p=>!occupied[p]),seen=new Set();
  function count(){let n=pts.length,edges=0,vertices=0;sections++;
   for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const [x,y]=pair[pts[i]][pts[j]];
    if(occupied[x]||occupied[y]||used[x]||used[y])continue;
    edges++;if(marks[x]!==sections){marks[x]=sections;vertices++;}if(marks[y]!==sections){marks[y]=sections;vertices++;}
   }
   const m=Math.min(edges,Math.floor(vertices/2));capCounts[n]=(capCounts[n]||0)+1;
   maxima[n]=Math.max(maxima[n]||0,m);const k=n+","+m;histogram[k]=(histogram[k]||0)+1;
  }
  function extra(i){count();if(pts.length===15)return;for(let j=i;j<exterior.length;j++){let p=exterior[j];if(!forbidden[p]){add(p);extra(j+1);pop();}}}
  function fill(){
   const key=pts.slice().sort((a,b)=>a-b).join(",");if(seen.has(key))return;seen.add(key);
   const counts=hosts.map(h=>h.reduce((n,p)=>n+used[p],0));if(counts.some(x=>x>3))return;
   let i=counts.findIndex(x=>x<3);
   if(i<0){completed++;extra(0);return;}
   if(pts.length===15)return;
   for(const p of hosts[i])if(!used[p]&&!forbidden[p]&&hosts.every((h,j)=>counts[j]<3||!h.includes(p))){add(p);fill();pop();}
  }
  fill();
 }
 function scan(A,k){
  const B=[];for(let g=1;g<4;g++)for(const h of L[g]){
   const s=A.map(a=>cross(a,h));if(!s.every(x=>x.length===1))continue;
   const p=s.flat();if(cap(H.concat(p)))B.push({g,h,p});
  }
  function visit(i,sel,pts,counts){
   if(k===2)doubleMax=Math.max(doubleMax,sel.length);else tripleMax=Math.max(tripleMax,sel.length);
   if(sel.length===3&&k===2){assert(counts.every(x=>x===1),"double profile");doubleBranches++;extension(A.concat(sel.map(x=>x.h)),pts);}
   if(sel.length===3&&k===3){
    assert(counts.every(x=>x===1),"triple profile");
    tripleBranches++;const hosts=A.concat(sel.map(x=>x.h)),h=hosts.find(h=>cross(pts,h).length===1);
    assert(hosts.map(h=>cross(pts,h).length).sort().join(",")==="1,3,3,3,3,3","forced profile");
    assert(h.every(p=>pts.includes(p)||!cap(pts.concat(p))||hosts.some(x=>cross(pts.concat(p),x).length>3)),"deficient host");shortages++;
   }
   for(let j=i;j<B.length;j++){
    const x=B[j],g=x.g-1;if(counts[g]>=2)continue;
    const c=sel.map(y=>cross(x.h,y.h));if(!c.every((p,t)=>p.length===(x.g===sel[t].g?0:1)))continue;
    if(k===3&&!c.every((p,t)=>!p.length||(x.p.includes(p[0])&&sel[t].p.includes(p[0]))))continue;
    const next=uniq(pts.concat(x.p,c.flat()));
    if(A.concat(sel.map(y=>y.h),[x.h]).some(h=>cross(next,h).length>3)||!cap(next))continue;
    counts[g]++;visit(j+1,sel.concat(x),next,counts);counts[g]--;
   }
  }
  visit(0,[],H,[0,0,0]);
 }
 scan([A0,A1],2);for(const a of A2)scan([A0,A1,a],3);
 assert(doubleMax===3&&tripleMax===3&&doubleBranches===90&&tripleBranches===108&&shortages===108,"maximal branch census");
 assert(completed===1638&&sections===590238,"completion census");
 assert(JSON.stringify(capCounts)===JSON.stringify({11:18,12:648,13:10692,14:97524,15:481356}),"section counts");
 assert(JSON.stringify(maxima)===JSON.stringify({11:1,12:5,13:11,14:14,15:17}),"secant upper bounds");
 return {doubleMax,tripleMax,doubleBranches,tripleBranches,shortages,completed,sections,capCounts,maxima,histogram};
}
console.log(JSON.stringify(replay(),null,2));
