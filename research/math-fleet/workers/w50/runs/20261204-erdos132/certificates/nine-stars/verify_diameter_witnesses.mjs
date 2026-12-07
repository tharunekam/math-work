import fs from 'node:fs';

function makeCandidates(pattern, solution, sites, uniqueNew, maxColours = 7) {
  if (pattern.length !== sites*(sites-1)/2) throw Error("incorrect edge-word length");
  // Elements of the number field are interned coefficient vectors divided by a positive integer.
  const gcd = (a,b) => { a=a<0n?-a:a; b=b<0n?-b:b; while(b) [a,b]=[b,a%b]; return a; };
  function fraction(n,d=1n) {
    if(!d) throw Error("zero denominator");
    if(!n) return [0n,1n];
    const g=gcd(n,d)*(d<0n?-1n:1n);
    return [n/g,d/g];
  }
  function read(s){const p=String(s).split("/");return fraction(BigInt(p[0]),BigInt(p[1]||1));}
  const fmul=(x,y)=>fraction(x[0]*y[0],x[1]*y[1]);
  const fsub=(x,y)=>fraction(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
  const fdiv=(x,y)=>fraction(x[0]*y[1],x[1]*y[0]);
  // The irreducible input polynomial is monic and given constant coefficient first.
  const poly=solution.f?solution.f.map(read):[[0n,1n],[1n,1n]],d=poly.length-1;
  const basis=Array(d).fill(0n),values=[],pool=new Map(),sumCache=new Map(),mulCache=new Map(),negCache=new Map(),invCache=new Map();
  function intern(a,b=1n) {
    if(!b) throw Error("division by zero");
    let g=b; for(const v of a) g=gcd(g,v);
    g=b<0n?-g:g;
    const n=a.map(v=>v/g),den=b/g,key=n.join(",")+"/"+den;
    if(pool.has(key))return pool.get(key);
    const id=values.length;pool.set(key,id);values.push([n,den]);return id;
  }
  function from(v) {
    const a=(Array.isArray(v)?v:[v]).map(read);
    let den=1n;
    for(const item of a)den=den/gcd(den,item[1])*item[1];
    const n=[...basis];for(let i=0;i<a.length;i++)n[i]=a[i][0]*(den/a[i][1]);
    return intern(n,den);
  }
  const zero=from("0"),one=from("1"),half=from("1/2"),two=from("2");
  const key=(i,j)=>i<=j?i+","+j:j+","+i;
  function add(i,j) {
    if(i===zero)return j;if(j===zero)return i;const k=key(i,j);
    if(sumCache.has(k))return sumCache.get(k);
    const [a,b]=values[i],[c,e]=values[j];
    const v=intern(a.map((n,t)=>n*e+c[t]*b),b*e);
    sumCache.set(k,v);return v;
  }
  function neg(i) {
    if(!negCache.has(i)){let [a,b]=values[i];const v=intern(a.map(x=>-x),b);negCache.set(i,v);negCache.set(v,i);}
    return negCache.get(i);
  }
  const sub=(i,j)=>add(i,neg(j));
  function mul(i,j) {
    if(i===zero||j===zero)return zero;if(i===one)return j;if(j===one)return i;
    const k=key(i,j);if(mulCache.has(k))return mulCache.get(k);
    const [a,b]=values[i],[c,e]=values[j];let den=b*e;
    const n=Array(2*d-1).fill(0n);
    for(let u=0;u<d;u++)for(let v=0;v<d;v++)n[u+v]+=a[u]*c[v];
    for(let t=n.length-1;t>=d;t--){
      if(!n[t])continue;const top=n[t];
      let l=1n;for(let u=0;u<d;u++)l=l/gcd(l,poly[u][1])*poly[u][1];
      if(l!==1n){for(let u=0;u<t;u++)n[u]*=l;den*=l;}
      for(let u=0;u<d;u++)n[t-d+u]-=top*poly[u][0]*(l/poly[u][1]);
      n[t]=0n;
    }
    const v=intern(n.slice(0,d),den);mulCache.set(k,v);return v;
  }
  // Inversion solves the multiplication matrix over Q, then checks the product in the field.
  function inv(i) {
    if(i===zero) throw Error("singular element");
    if(invCache.has(i))return invCache.get(i);
    const mat=Array.from({length:d},(_,r)=>Array.from({length:d+1},(_,j)=>[r===0&&j===d?1n:0n,1n]));
    for(let c=0;c<d;c++){
      const v=[...basis];v[c]=1n;
      const [num,den]=values[mul(i,intern(v))];
      for(let r=0;r<d;r++)mat[r][c]=fraction(num[r],den);
    }
    for(let c=0;c<d;c++) {
      let r=c;while(r<d&&!mat[r][c][0])r++;
      if(r===d)throw Error("singular polynomial basis");
      [mat[r],mat[c]]=[mat[c],mat[r]];
      const pivot=mat[c][c];for(let t=c;t<=d;t++)mat[c][t]=fdiv(mat[c][t],pivot);
      for(let j=0;j<d;j++)if(j!==c){const scale=mat[j][c];for(let u=c;u<=d;u++)mat[j][u]=fsub(mat[j][u],fmul(scale,mat[c][u]));}
    }
    const v=from(mat.map(row=>row[d].join("/")));
    if(mul(i,v)!==one)throw Error("inverse check");
    invCache.set(i,v);return v;
  }
  const div=(i,j)=>mul(i,inv(j));
  // Reconstruct the full squared-distance matrix, Gram metric and every old point.
  const lengths=solution.lengths.map(from),old=new Set(lengths),budget=maxColours-old.size;
  const D=Array.from({length:sites},()=>Array(sites).fill(zero));
  let cursor=0;
  for(let i=0;i<sites;i++)for(let j=i+1;j<sites;j++)D[i][j]=D[j][i]=lengths[pattern[cursor++]];
  const G=D.map((row,i)=>row.map((v,j)=>mul(half,sub(add(D[0][i],D[0][j]),v))));
  let a,b,A,B,C,H;
  outer:for(a=1;a<sites;a++)for(b=a+1;b<sites;b++){A=G[a][a];B=G[b][b];C=G[a][b];H=sub(mul(A,B),mul(C,C));if(H!==zero)break outer;}
  const pts=Array.from({length:sites},(_,j)=>[div(sub(mul(B,G[a][j]),mul(C,G[b][j])),H),div(sub(mul(A,G[b][j]),mul(C,G[a][j])),H)]);
  const dotRow=(p,q)=>add(mul(p[0],q[0]),mul(p[1],q[1]));
  const metric=p=>[add(mul(A,p[0]),mul(C,p[1])),add(mul(C,p[0]),mul(B,p[1]))];
  const difference=(p,q)=>[sub(p[0],q[0]),sub(p[1],q[1])];
  const d2=(p,q)=>{let u=difference(p,q);return dotRow(metric(u),u);};
  for(let i=0;i<sites;i++)for(let j=0;j<sites;j++)if(d2(pts[i],pts[j])!==D[i][j])throw Error("incorrect base realization");
  // A circumcentre or a location determined by three old lengths exhausts the candidates.
  const triples=[];
  for(let i=0;i<sites;i++)for(let j=i+1;j<sites;j++)for(let k=j+1;k<sites;k++){
    const l=metric(difference(pts[j],pts[i])),r=metric(difference(pts[k],pts[i]));
    const det=sub(mul(l[0],r[1]),mul(l[1],r[0]));if(det===zero)continue;
    triples.push({i,j,k,mask:(1<<i)|(1<<j)|(1<<k),l,r,invDet:inv(det)});
  }
  // A designated new matching colour occurs only once at a candidate, increasing the old-anchor count.
  let todo=[];const pop=v=>v.toString(2).replaceAll("0","").length;
  for(let v=0;v<(1<<sites);v++)if(pop(v)===sites-2*budget+(uniqueNew?1:0))todo.push(v);
  const anchors=[];
  while(todo.length){
    let best=null,score=0;
    for(const tri of triples){const n=todo.filter(m=>(m&tri.mask)===tri.mask).length;if(n>score){best=tri;score=n;}}
    if(!best)throw Error("insufficient noncollinearity");anchors.push(best);
    todo=todo.filter(m=>(m&best.mask)!==best.mask);
  }
  const seen=new Set(pts.map(p=>p.join(","))),cand=[];
  function consider(tr,r,s,t){
    const u=mul(half,sub(add(sub(D[0][tr.j],D[0][tr.i]),r),s)),v=mul(half,sub(add(sub(D[0][tr.k],D[0][tr.i]),r),t));
    const p=[mul(tr.invDet,sub(mul(tr.r[1],u),mul(tr.l[1],v))),mul(tr.invDet,sub(mul(tr.l[0],v),mul(tr.r[0],u)))];
    const id=p.join(",");if(seen.has(id))return;seen.add(id);
    const more=new Set(),row=[];
    for(const x of pts){const e=d2(p,x);row.push(e);if(!old.has(e)){more.add(e);if(more.size>budget)return;}}
    cand.push({p,row,more});
  }
  for(const tr of triples)consider(tr,zero,zero,zero);
  for(const tr of anchors)for(const r of lengths)for(const s of lengths)for(const t of lengths)consider(tr,r,s,t);
  return {values,pts, candidates:cand, anchors, old, d2, embeddings:d,
    baseEdges:pattern.map(colour=>lengths[colour])};
}


function diameterProbe(r,sol,data,feasible){
 const {old,baseEdges,pts,candidates,values,d2}=data;const len=[...old],fu=(sol.f||[]).map(q=>{let [a,b]=q.split("/");return [BigInt(a),BigInt(b||1)]});let d=1n;if(fu.length){d=fu.reduce((s,v)=>s*v[1],1n)}let ff=fu.map(([n,b])=>n*(d/b)),disc=ff.length?ff[1]**2n-4n*ff[0]*ff[2]:0n;let signed=a=>a<0n?-1:a>0n?1:0;
 function cmp(i,j,rt){let[a,b]=values[i],[c,e]=values[j],x=a[0]*e-c[0]*b,y=fu.length?a[1]*e-c[1]*b:0n;if(!y)return signed(x);let k=2n*ff[2]*x-ff[1]*y,k2=y*BigInt(rt),s;if(!k||signed(k)===signed(k2))s=signed(k2);else s=signed(k)*signed(k*k-k2*k2*disc);return s*signed(ff[2]);}
 const out=[];for(let R of feasible.embeddings.filter(e=>e.positive_definite_anchor)){
   let rt=R.root,groups=new Map;
   for(let [idx,z] of candidates.entries())for(let M of z.more){if(len.some(q=>cmp(M,q,rt)<=0)||z.row.some(q=>cmp(q,M,rt)>0)||z.row.filter(q=>q===M).length!==1)continue;let a=groups.get(M)||[];groups.set(M,a);a.push(idx)}
   let total=0,unique=0,internal=0,overlap=0,quad=[],witnesses=[],largeGroups=[]; const dump=i=>[...values[i][0].map(String),String(values[i][1])];
   for(let[M,ids]of groups){if(ids.length<4)continue;largeGroups.push({diameter:dump(M),sites:ids,old_partner:ids.map(i=>candidates[i].row.indexOf(M))});for(let i=0;i<ids.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let l=0;l<k;l++){const J=[ids[l],ids[k],ids[j],ids[i]],O=J.map(i=>candidates[i].row.indexOf(M));total++;if(new Set(O).size!==4)continue;unique++;let bad=null;for(let a=0;a<4;a++)for(let b=0;b<a;b++){let length = d2(candidates[J[a]].p,candidates[J[b]].p), s=cmp(length,M,rt);if(s>=0&&(!bad||s>bad.sign))bad={new_pair:[J[b],J[a]],sign:s,squared_distance:dump(length)};}if(bad){witnesses.push({diameter:dump(M),sites:J,partners:O,...bad});continue;}internal++;let h=[...baseEdges,...J.flatMap(i=>candidates[i].row)];for(let a=0;a<4;a++)for(let b=0;b<a;b++)h.push(d2(candidates[J[a]].p,candidates[J[b]].p));if(new Set(h).size>7)continue;overlap++;quad.push({ids:J,partners:O})
   }}
   out.push({root:rt,groups:groups.size,large:[...groups].filter(([M,ids])=>ids.length>=4).length,total,unique,internal,overlap,quad,largeGroups,witnesses});
 }return {id:r.id,out}
}

const [row,field,feasibility,destination]=process.argv.slice(2);
const rs=JSON.parse(fs.readFileSync(row,'utf8')),sol=JSON.parse(fs.readFileSync(field,'utf8')).by_pattern,F=JSON.parse(fs.readFileSync(feasibility,'utf8')).rows;
const result=rs.map((r,i)=>diameterProbe(r,sol[r.id].solutions[0],makeCandidates([...r.word].map(Number),sol[r.id].solutions[0],9,true),F[i]));
fs.writeFileSync(destination,result.map(x=>JSON.stringify(x)).join('\n')+'\n');
const W=result.flatMap(r=>r.out).flatMap(t=>t.witnesses);if(W.length!==405||W.some(w=>w.sign!==1))throw Error('unexpected surviving diameter');
console.log('405 strict excesses among 405 distinct-partner quartets');
