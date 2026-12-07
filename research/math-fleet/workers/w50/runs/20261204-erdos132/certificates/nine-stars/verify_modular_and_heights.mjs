import fs from 'node:fs';
import path from 'node:path';

function exact(pattern, solution, sites, uniqueNew, maxColours = 7) {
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
  const affineValues=[], centreValues=[];
  for(const tr of triples){
    const u=mul(half,sub(D[0][tr.j],D[0][tr.i])),v=mul(half,sub(D[0][tr.k],D[0][tr.i]));
    const p0=[mul(tr.invDet,sub(mul(tr.r[1],u),mul(tr.l[1],v))),mul(tr.invDet,sub(mul(tr.l[0],v),mul(tr.r[0],u)))];
    centreValues.push(...p0);
    if(anchors.includes(tr)){const coeff=[mul(mul(tr.invDet,half),tr.r[1]),neg(mul(mul(tr.invDet,half),tr.r[0])),neg(mul(mul(tr.invDet,half),tr.l[1])),mul(mul(tr.invDet,half),tr.l[0])];affineValues.push(...coeff);}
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
  return {values,poly,centreValues,affineValues,A,B,C,lengths,pts, candidates:cand, anchors, old, d2, embeddings:d,
    baseEdges:pattern.map(colour=>lengths[colour])};
}


function wide(pattern, solution, sites, uniqueNew, ignoredPrime, maxColours = 7) {
  if (pattern.length !== sites*(sites-1)/2) throw Error("incorrect edge-word length");
  const P=(1n<<127n)-1n, mod=x=>{x%=P;return x<0n?x+P:x};
  function invp(a){let x=a,y=P,u=1n,v=0n;while(y){let q=x/y;[x,y]=[y,x%y];[u,v]=[v,u-q*v]};if(x!==1n)throw Error("nonunit rational denominator");return mod(u)}
  function scalar(s){let [a,b]=String(s).split("/");return mod(BigInt(a)*invp(mod(BigInt(b??1))))}
  const f=solution.f?.map(scalar),d=f?2:1,shapeB=f?mod(-f[1]*invp(f[2])):0n,shapeC=f?mod(-f[0]*invp(f[2])):0n;
  const lookup=new Map,items=[],sumCache=new Map,mulCache=new Map,invCache=new Map,negCache=new Map;
  function E(a,b){a=mod(a);b=mod(b);let m=a+(b<<127n);let id=lookup.get(m);if(id!==undefined)return id;id=items.length;items.push([a,b]);lookup.set(m,id);return id}
  const from=v=> Array.isArray(v)?E(scalar(v[0]),scalar(v[1]??0)):E(scalar(v),0n);
  const zero=from(0),one=from(1),two=from(2),half=from("1/2"),key=(x,y)=>Math.min(x,y)*1000000+Math.max(x,y);
  function add(i,j){if(!i)return j;if(!j)return i;let k=key(i,j);let id=sumCache.get(k);if(id!==undefined)return id;let [x,y]=items[i],[u,v]=items[j];id=E(x+u,y+v);sumCache.set(k,id);return id}
  function neg(i){let z=negCache.get(i);if(z===undefined){let[x,y]=items[i];z=E(-x,-y);negCache.set(i,z);negCache.set(z,i)}return z}
  const sub=(i,j)=>add(i,neg(j));
  function mul(i,j){if(!i||!j)return zero;if(i===one)return j;if(j===one)return i;let k=key(i,j),id=mulCache.get(k);if(id!==undefined)return id;let [x,y]=items[i],[u,v]=items[j],z=mod(y*v);id=E(x*u+z*shapeC,x*v+y*u+z*shapeB);mulCache.set(k,id);return id}
  function inv(i){let z=invCache.get(i);if(z!==undefined)return z;let[x,y]=items[i],conj=mod(x+shapeB*y),den=invp(mod(x*conj-shapeC*mod(y*y)));z=E(conj*den,-y*den);invCache.set(i,z);return z}
  const div=(i,j)=>mul(i,inv(j));
  const asResidue=q=>{const den=invp(scalar(q.at(-1)));return E(scalar(q[0])*den,q.length>2?scalar(q[1])*den:0n)};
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
  if(items.length>=1000000)throw Error('intern range'); return {asResidue,triples,a,b,pts, candidates:cand, anchors, old, d2, embeddings:d,
    baseEdges:pattern.map(colour=>lengths[colour])};
}


function small(pattern, solution, sites, uniqueNew, prime, maxColours = 7) {
  if (pattern.length !== sites*(sites-1)/2) throw Error("incorrect edge-word length");
  const P=prime, mod=x=>(x%P+P)%P;
  function invp(a){if(a===0)throw Error("bad norm");let n=P-2,v=1;while(n){if(n%2)v=v*a%P;a=a*a%P;n=Math.floor(n/2)}return v}
  function scalar(s){let [a,b]=String(s).split("/");return mod(Number(BigInt(a)%BigInt(P))*invp(mod(Number(BigInt(b??1)%BigInt(P)))))}
  const f=solution.f?.map(scalar), d=f?2:1,shapeB=f?mod(-f[1]*invp(f[2])):0,shapeC=f?mod(-f[0]*invp(f[2])):0;
  const encode=(x,y)=>mod(x)+P*mod(y), part=a=>[a%P,Math.floor(a/P)];
  const from=v=> Array.isArray(v)?encode(scalar(v[0]),scalar(v[1]??0)):scalar(v);
  const zero=0,one=1,two=2,half=invp(2);
  function add(i,j){let [x,y]=part(i),[u,v]=part(j);return encode(x+u,y+v)}
  function sub(i,j){let [x,y]=part(i),[u,v]=part(j);return encode(x-u,y-v)}
  function mul(i,j){let [x,y]=part(i),[u,v]=part(j),z=y*v%P;return encode(x*u+z*shapeC,x*v+y*u+z*shapeB)}
  function inv(i){let[x,y]=part(i),s=mod(x+shapeB*y),norm=mod(x*s-shapeC*(y*y%P)),den=invp(norm);return encode(s*den,-y*den)}
  const div=(i,j)=>mul(i,inv(j));
  const asResidue=q=>{const den=invp(scalar(q.at(-1)));return encode(scalar(q[0])*den,q.length>2?scalar(q[1])*den:0)};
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
  return {asResidue,triples,a,b,pts, candidates:cand, anchors, old, d2, embeddings:d,
    baseEdges:pattern.map(colour=>lengths[colour])};
}


function heightData(r,x){
 const abs=x=>x<0n?-x:x,gcd=(x,y)=>y?gcd(y,x%y):abs(x),lcm=(x,y)=>x*y/gcd(x,y),max=(a,b)=>a>b?a:b,ceil=(a,b)=>(abs(a)+b-1n)/b;
 function bound(ids){let D=1n,H=0n;for(let i of ids){let[n,d]=x.values[i];D=lcm(D,d);for(let z of n)H=max(H,ceil(z,d));}return [D,H]}
 const S=x.poly.slice(0,-1).reduce((v,[h,d])=>lcm(v,d),1n),K=2n+x.poly.slice(0,-1).reduce((v,[h,d])=>max(v,ceil(h,d)),0n);
 const [Dl,hl]=bound(x.lengths),[Dt,ht]=bound(x.pts.flat()),[Da,ha]=bound(x.affineValues),[Dc,hc]=bound(x.centreValues),[Dg,hg]=bound([x.A,x.B,x.C]);const Dp=lcm(lcm(Dt,Dc),Da*Dl*S), hp=max(ht,hc+4n*K*ha*hl);
 const Ddist=lcm(Dl,Dg*Dp**2n*S**2n),hDist=max(hl,16n*K**2n*hg*hp**2n),all=max(2n*Dp*hp,2n*Ddist*hDist);
 return {id:r.id,shapeDen:String(S),shapeProductBound:String(K),oldValues:[String(Dl),String(hl)],corePoints:[String(Dt),String(ht)],affineCoefficients:[String(Da),String(ha)],circumcentres:[String(Dc),String(hc)],metric:[String(Dg),String(hg)],rawPoints:[String(Dp),String(hp)],rawLengths:[String(Ddist),String(hDist)],safe_threshold:String(all),bits:all.toString(2).length};
}

function verifyMod(A,P,mk){let out=[],fail=[];for(const r of A){let chose;for(const prime of [65521,65519,65497,65479,65449]){try{let m=mk([...r.word].map(Number),P[r.id].solutions[0],9,true,prime),xs=m.candidates.map(a=>a.p.join(",")).sort(),real=r.candidates.map(a=>a.point.map(m.asResidue).join(",")).sort();if(xs.length!==real.length||xs.some((q,i)=>q!==real[i])||m.anchors.length!==r.selected_triples.length)continue;let exactG=new Map(r.missing_lengths.map(g=>[m.asResidue(g.value),g.candidates.map(i=>r.candidates[i].point.map(m.asResidue).join(",")).sort().join(";")]));let groups=new Map;for(let c of m.candidates){for(let label of c.more){if(c.row.filter(x=>x===label).length!==1)continue;let a=groups.get(label)||[];a.push(c.p.join(","));groups.set(label,a)}}
 if(exactG.size!==groups.size||[...groups].some(([lab,members])=>exactG.get(lab)!==members.sort().join(";")))continue;let countsMap=new Map(r.candidates.map(c=>[c.point.map(m.asResidue).join(","),c.counts.join(",")]));if(m.candidates.some(c=>[...m.old].map(q=>c.row.filter(x=>x===q).length).join(",")!==countsMap.get(c.p.join(","))))continue;
 chose={id:r.id,p:prime,candidates:m.candidates.length,groups:groups.size,anchors:m.anchors.length,noncollinear:m.triples.length};break}catch(e){if(!String(e).includes("bad norm"))throw e}}if(chose)out.push(chose);else fail.push(r.id)}return {out,fail}}

const [rowsFolder,source]=process.argv.slice(2);
const bank=fs.readdirSync(rowsFolder).filter(p=>/^nine-star-locations-.*[.]jsonl$/.test(p)).sort().flatMap(p=>fs.readFileSync(path.join(rowsFolder,p),'utf8').trim().split('\n').map(s=>JSON.parse(s)));
const fields=JSON.parse(fs.readFileSync(source,'utf8')).by_pattern;
const modulus=(1n<<127n)-1n;
function gcd(a,b){return b?gcd(b,a%b):a;}
const heights=bank.map(r=>heightData(r,exact([...r.word].map(Number),fields[r.id].solutions[0],9,true)));
for(const r of heights){if(BigInt(r.safe_threshold)>=modulus)throw Error('height '+r.id);for(const x of [r.shapeDen,...[r.oldValues,r.corePoints,r.affineCoefficients,r.circumcentres,r.metric,r.rawPoints,r.rawLengths].map(r=>r[0])])if(gcd(BigInt(x),modulus)!==1n)throw Error('denominator '+r.id);}
for(const kernel of [small,wide]) {const {out,fail}=verifyMod(bank,fields,kernel);if(fail.length||out.length!==470)throw Error('modular mismatch');}
console.log(JSON.stringify({source_patterns:bank.length,moduli:['65521',String(modulus)],all_coordinates_and_stars_agree:true,maximum_cleared_numerator_diameter:String(heights.reduce((v,r)=>BigInt(r.safe_threshold)>v?BigInt(r.safe_threshold):v,0n))}));
