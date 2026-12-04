function experiment(){
 const assert=(x,m)=>{if(!x)throw Error(m||"assertion")};
 function caseField(p){
  const q=p*p,mod=x=>((x%p)+p)%p;
  let f2;for(let a=0;a<p&&!f2;a++)for(let b=0;b<p&&!f2;b++)if(Array.from({length:p},(_,x)=>mod(x*x+a*x+b)).every(x=>x!==0))f2=[b,a];
  let f3;for(let a=0;a<p&&!f3;a++)for(let b=0;b<p&&!f3;b++)for(let c=0;c<p&&!f3;c++)if(Array.from({length:p},(_,x)=>mod(x*x*x+a*x*x+b*x+c)).every(x=>x!==0))f3=[c,b,a];
  assert(f2&&f3);
  const add=(x,y)=>mod(x%p+y%p)+p*mod(Math.floor(x/p)+Math.floor(y/p));
  const neg=x=>mod(-(x%p))+p*mod(-Math.floor(x/p));
  const mul=(x,y)=>{let a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p),bd=b*d;return mod(a*c-bd*f2[0])+p*mod(a*d+b*c-bd*f2[1])};
  const A=Array.from({length:q},(_,x)=>Array.from({length:q},(_,y)=>add(x,y))),M=Array.from({length:q},(_,x)=>Array.from({length:q},(_,y)=>mul(x,y))),inv=Array.from({length:q},(_,x)=>x?M[x].indexOf(1):0);
  assert(inv.slice(1).every(x=>x>0));
  function prod(x,y){let r=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)r[i+j]=A[r[i+j]][M[x[i]][y[j]]];for(let i=4;i>=3;i--)for(let j=0;j<3;j++)r[i-3+j]=A[r[i-3+j]][M[r[i]][neg(f3[j])]];return r.slice(0,3);}
  const tr=[mod(3),mod(-f3[2]),mod(f3[2]*f3[2]-2*f3[1])];
  const trace=x=>A[A[M[x[0]][tr[0]]][M[x[1]][tr[1]]]][M[x[2]][tr[2]]];
  const basis=[[1,0,0],[0,1,0],[0,0,1]],T=basis.map(x=>basis.map(y=>trace(prod(x,y))));
  const pole=x=>T.map(row=>A[A[M[row[0]][x[0]]][M[row[1]][x[1]]]][M[row[2]][x[2]]]);
  const norm=x=>{let c=x.find(z=>z!==0);assert(c!==undefined);return x.map(z=>M[z][inv[c]]);};
  const code=x=>(x[0]*q+x[1])*q+x[2];
  const points=[];for(let i=0;i<q;i++)for(let j=0;j<q;j++)points.push([1,i,j]);for(let j=0;j<q;j++)points.push([0,1,j]);points.push([0,0,1]);
  const idx=new Map(points.map((x,i)=>[code(x),i])),n=points.length;
  const group=new Int32Array(n).fill(-1),blocks=[],reps=[];
  const sub=[];for(let i=0;i<p;i++)for(let j=0;j<p;j++)sub.push([1,i,j]);for(let j=0;j<p;j++)sub.push([0,1,j]);sub.push([0,0,1]);
  for(let i=0;i<n;i++)if(group[i]<0){let g=blocks.length;let b=sub.map(x=>idx.get(code(norm(prod(points[i],x)))));assert(new Set(b).size===p*p+p+1);for(let j of b){assert(group[j]===-1);group[j]=g;}blocks.push(b);reps.push(i);}
  assert(blocks.length===p*p-p+1);
  const line=points.map(x=>{let z=pole(x),out=[];assert(z.some(x=>x!==0));for(let i=0;i<n;i++){let y=points[i];if(A[A[M[z[0]][y[0]]][M[z[1]][y[1]]]][M[z[2]][y[2]]]===0)out.push(i);}assert(out.length===q+1);return out;});
  const inverse=blocks.map(()=>-1);
  for(let i=0;i<n;i++){let counts=new Int32Array(blocks.length);for(let j of line[i])counts[group[j]]++;let heavy=Array.from(counts).map((x,j)=>x===p+1?j:-1).filter(j=>j>=0);assert(heavy.length===1&&Array.from(counts).every(x=>x===1||x===p+1));let g=group[i];if(inverse[g]===-1)inverse[g]=heavy[0];assert(inverse[g]===heavy[0]);}
  for(let i=0;i<blocks.length;i++){assert(inverse[inverse[i]]===i);assert(group[idx.get(code(norm(prod(points[reps[i]],points[reps[inverse[i]]]))))]===group[0]);}
  // Compute the unique looped common pole of every distinct pair independently by line pairs.
  const common=new Int32Array(n*n).fill(-1);let pairchecks=0;
  for(let z=0;z<n;z++)for(let i=0;i<line[z].length;i++)for(let j=i+1;j<line[z].length;j++){let u=line[z][i],v=line[z][j];assert(common[u*n+v]===-1);common[u*n+v]=common[v*n+u]=z;pairchecks++;}
  assert(pairchecks===n*(n-1)/2);
  const orbits=[];for(let i=0;i<blocks.length;i++)if(i<=inverse[i])orbits.push(i===inverse[i]?[i]:[i,inverse[i]]);
  const results=[];
  const samples=[...orbits.slice(0,3),orbits.slice(0,2).flat(),[0,1]];
  const seen=new Set();
  for(let raw of samples){const dels=[...new Set(raw)].sort((a,b)=>a-b);let key=dels.join(",");if(seen.has(key)||dels.length>=blocks.length)continue;seen.add(key);
   const D=new Set(dels),k=D.size,closed=dels.every(g=>D.has(inverse[g])),old=Array.from({length:n},(_,i)=>i).filter(i=>!D.has(group[i])),removed=Array.from({length:n},(_,i)=>i).filter(i=>D.has(group[i]));
   let min=q+1,max=0;for(let v of old){let lost=line[v].filter(z=>D.has(group[z])).length;assert(lost===k+(D.has(inverse[group[v]])?p:0));let deg=line[v].filter(z=>z!==v&&!D.has(group[z])).length;min=Math.min(min,deg);max=Math.max(max,deg);}
   let record={k,closed,old:old.length,min,max};
   assert(old.length===n-k*(q+p+1));
   if(!closed){assert(min<=q+1-k-p);results.push(record);continue;}
   assert(min>=q-k&&max<=q+1-k);
   const blockSize=q-p-k+1;
   for(let z of removed)assert(line[z].filter(v=>!D.has(group[v])).length===blockSize);
   // Defect edges from actual looped common pole. Enumerate maximum cliques by pivoted Bron–Kerbosch.
   const E=new Map(old.map(v=>[v,new Set()]));
   for(let i=0;i<old.length;i++)for(let j=i+1;j<old.length;j++){let u=old[i],v=old[j],z=common[u*n+v];assert(z>=0);if(z===u||z===v||D.has(group[z])){E.get(u).add(v);E.get(v).add(u);}}
   let best=0,maximal=0;
   function bk(R,P,X){if(!P.size&&!X.size){maximal++;best=Math.max(best,R.length);let full=removed.some(z=>R.every(v=>line[z].includes(v)));assert(full||R.length<=k*k+2);return;}let pivot=-1,score=-1;for(let v of [...P,...X]){let s=0;for(let w of E.get(v))if(P.has(w))s++;if(s>score){score=s;pivot=v;}}let candidates=[...P].filter(v=>pivot<0||!E.get(pivot).has(v));for(let v of candidates){let e=E.get(v);bk([...R,v],new Set([...P].filter(w=>e.has(w))),new Set([...X].filter(w=>e.has(w))));P.delete(v);X.add(v);}}
   bk([],new Set(old),new Set());
   assert(best<=Math.max(blockSize,k*k+2)&&best>=blockSize);
   if(blockSize>k*k+2)assert(best===blockSize);

   // Independently audit the weighted path charging on families of new neighborhoods.
   // They are test neighborhoods, not asserted to give a feasible repaired graph.
   if(k===1&&p>=3){
    const t=p-1, e=Math.ceil(p/2), B=removed.map(z=>line[z].filter(v=>!D.has(group[v])));
    const owner=new Int32Array(n).fill(-1);
    for(let i=0;i<B.length;i++)for(let v of B[i]){assert(owner[v]===-1);owner[v]=i;}
    for(let v of old)assert(owner[v]>=0);
    const spare=old.filter(v=>owner[v]>=t);assert(spare.length>=1+t*(e-1));
    let concentrated=[];
    for(let i=0;i<t;i++)concentrated.push({inside:B[i],outside:[spare[0],...spare.slice(1+i*(e-1),1+(i+1)*(e-1))]});
    const usedPairs=new Set(), oriented=new Map(), undirected=new Map();
    const addCount=(map,key)=>map.set(key,(map.get(key)||0)+1);
    const charge=(u,v,z)=>{let pair=Math.min(u,v)*n+Math.max(u,v);assert(!usedPairs.has(pair));usedPairs.add(pair);for(let x of [u,v]){addCount(oriented,x*n+z);addCount(undirected,Math.min(x,z)*n+Math.max(x,z));}};
    let concentratedPaths=0;
    for(let {inside,outside} of concentrated){for(let u of outside){let misses=0;for(let v of inside){let z=common[u*n+v];assert(z>=0&&!D.has(group[z]));if(z===u||z===v){misses++;continue;}charge(u,v,z);concentratedPaths++;}assert(misses<=1);}}
    const maxOf=map=>Math.max(0,...map.values());
    assert(concentratedPaths>=t*e*(blockSize-1));
    assert(maxOf(oriented)<=e+t&&maxOf(undirected)<=2*(e+t));
    // Use a disjoint sample of spread neighborhoods from a fixed deterministic permutation.
    let perm=old.slice(),seed=1729;for(let i=perm.length-1;i>0;i--){seed=(Math.imul(seed,1664525)+1013904223)>>>0;let j=seed%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}
    const a=q-Math.floor(p/2);assert(perm.length>=t*a);
    usedPairs.clear();oriented.clear();undirected.clear();let spreadPaths=0;
    for(let i=0;i<t;i++){let U=perm.slice(i*a,(i+1)*a),sizes=new Int32Array(B.length);for(let u of U)sizes[owner[u]]++;assert(Math.max(...sizes)<=q/2);let count=0;
     for(let j=0;j<a;j++)for(let l=j+1;l<a;l++){let u=U[j],v=U[l];if(owner[u]===owner[v])continue;let z=common[u*n+v];assert(z>=0&&!D.has(group[z]));if(z===u||z===v)continue;charge(u,v,z);count++;}
     assert(16*count>=q*q);spreadPaths+=count;
    }
    assert(maxOf(undirected)<=2*q);
    record.pathCharging={t,e,concentratedPaths,spreadPaths,spreadMaxUndirectedMultiplicity:maxOf(undirected)};
   }

   results.push({...record,blockSize,maxDefectClique:best,maximalCliques:maximal});
  }
  return {p,q,points:n,subplanes:blocks.length,pairchecks,results};
 }
 return [2,3,5,7].map(caseField);
}
console.log(JSON.stringify(experiment(),null,2));
