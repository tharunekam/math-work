// Independent physical-component certificate for all exceptional 17-short sections.
function replay(){
 const mod=x=>(x%3+3)%3,assert=(x,m)=>{if(!x)throw Error(m)}, code=a=>a.reduce((n,x)=>3*n+x,0),dec=n=>Array.from({length:5},(_,i)=>Math.floor(n/3**(4-i))%3);
 const norm=a=>{const s=a.find(x=>x);assert(s,"zero");return code(a.map(x=>mod(s*x)));};
 const P=Array.from({length:242},(_,i)=>i+1).filter(i=>norm(dec(i))===i),D=[[1,0,0],[0,1,0],[0,0,1],[1,1,1]],Q=[[1,0],[0,1],[1,1],[1,2]],E=[[[0,1,0],[0,0,1]],[[1,0,0],[0,0,1]],[[1,0,0],[0,1,0]],[[1,0,0],[0,1,0]]];
 const H=D.map(d=>code(d.concat([0,0]))),Hfull=P.filter(p=>p%9===0),pair=Array.from({length:243},()=>[]);
 for(const a of P)for(const b of P)if(a!==b){const x=dec(a),y=dec(b);pair[a][b]=[norm(x.map((z,i)=>mod(z+y[i]))),norm(x.map((z,i)=>mod(z-y[i])))];}
 function host(m,g){const a=[];for(const q of Q)for(let t=0;t<3;t++){let u=mod(m[0]*q[0]+m[1]*q[1]),v=mod(m[2]*q[0]+m[3]*q[1]);a.push(norm(D[g].map((x,i)=>mod(t*x+u*E[g][0][i]+v*E[g][1][i])).concat(q)));}assert(new Set(a).size===12,"host");return a;}
 const L=D.map((_,g)=>Array.from({length:81},(_,i)=>host(Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3),g)));
 const A=[host([0,0,0,0],0),host([1,0,0,1],0)],cross=(a,b)=>a.filter(x=>b.includes(x)),uniq=a=>[...new Set(a)];
 function cap(a){const s=new Set(a);for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)if(pair[a[i]][a[j]].some(x=>s.has(x)))return false;return true;}
 let branches=0,completed=0,sections=0,exceptions=0;const components={},sizeProfiles={};
 function extension(hosts,forced){
  const occupied=new Uint8Array(243),used=new Uint8Array(243),forbidden=new Uint8Array(243),degree=new Uint8Array(243);
  for(const p of Hfull.concat(hosts.flat()))occupied[p]=1;
  const pts=[];let edges=0,vertices=0;
  function delta(p,q,inc){const [x,y]=pair[p][q];forbidden[x]+=inc;forbidden[y]+=inc;
   if(occupied[x]||occupied[y])return;edges+=inc;
   for(const v of [x,y]){if(inc>0&&degree[v]===0)vertices++;degree[v]+=inc;if(inc<0&&degree[v]===0)vertices--;}
  }
  function add(p){assert(!used[p]&&!forbidden[p],"add");for(const q of pts)delta(p,q,1);used[p]=1;pts.push(p);}
  function pop(){const p=pts.pop();used[p]=0;for(const q of pts)delta(p,q,-1);}
  for(const p of forced)add(p);
  const exterior=P.filter(p=>!occupied[p]),seen=new Set();
  function count(){
   sections++;if(pts.length!==17||Math.min(edges,Math.floor(vertices/2))<22)return;
   exceptions++;
   const adj=Array.from({length:243},()=>[]);let e=0;
   for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){const [x,y]=pair[pts[i]][pts[j]];if(!occupied[x]&&!occupied[y]){adj[x].push(y);adj[y].push(x);e++;}}
   assert(e===edges&&adj.filter(a=>a.length).length===vertices,"independent graph counts");
   const seen=new Uint8Array(243),sizes=[];
   for(const p of P)if(adj[p].length&&!seen[p]){
    let stack=[p],n=0;seen[p]=1;
    while(stack.length){const x=stack.pop();n++;for(const y of adj[x])if(!seen[y]){seen[y]=1;stack.push(y);}}
    sizes.push(n);
   }
   const bound=sizes.reduce((s,n)=>s+Math.floor(n/2),0);
   assert(bound===19,"component bound");components[bound]=(components[bound]||0)+1;
   const key=sizes.sort((a,b)=>a-b).join(",");sizeProfiles[key]=(sizeProfiles[key]||0)+1;
  }
  function extra(i){count();if(pts.length===17)return;for(let j=i;j<exterior.length;j++){let p=exterior[j];if(!forbidden[p]){add(p);extra(j+1);pop();}}}
  function fill(){const key=pts.slice().sort((a,b)=>a-b).join(",");if(seen.has(key))return;seen.add(key);
   const counts=hosts.map(h=>h.reduce((n,p)=>n+used[p],0));if(counts.some(x=>x>3))return;
   let i=counts.findIndex(x=>x<3);if(i<0){completed++;extra(0);return;}if(pts.length===17)return;
   for(const p of hosts[i])if(!used[p]&&!forbidden[p]&&hosts.every((h,j)=>counts[j]<3||!h.includes(p))){add(p);fill();pop();}
  }
  fill();
 }
 const B=L.slice(1).map(ls=>ls.map(h=>({h,s:A.map(a=>cross(a,h))})).filter(x=>x.s.every(y=>y.length===1)&&cap(H.concat(x.s.flat()))));
 for(const x of B[0])for(const y of B[1])for(const z of B[2]){
  const sel=[x,y,z],c=[cross(x.h,y.h),cross(x.h,z.h),cross(y.h,z.h)];if(c.some(p=>p.length!==1))continue;
  const pts=uniq(H.concat(sel.flatMap(x=>x.s.flat()),c.flat())),hosts=A.concat(sel.map(x=>x.h));
  if(!cap(pts)||hosts.some(h=>cross(pts,h).length>3))continue;
  branches++;extension(hosts,pts);
 }
 assert(branches===90&&completed===1638&&sections===3264210&&exceptions===108,"census");
 return {branches,completed,sections,exceptions,components,sizeProfiles};
}
console.log(JSON.stringify(replay(),null,2));
