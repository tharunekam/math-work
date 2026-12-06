// Near-saturated 17-label section classification, unique parent and deletion representatives. Pinned catalogue/centralizer code reused; new exact enumeration below.
// One-saturation symmetry reduction. Catalogue geometry copied from pinned c8070f0ff9d7908496b49bcfe6a006f0c4c64151; transformations and equivalence traversal are new.
// Exact physical-orbit layer census for order-three Jordan type (3,3,1).
// No use of symbolic forbidden-sum formulas.
const F=[0,1,2], Qs=[[1,3,9,13],[1,3,10,14],[1,4,10,13]];
const vec=(n,d)=>Array.from({length:d},(_,i)=>Math.floor(n/3**(d-1-i))%3);
const enc=a=>a.reduce((n,x)=>3*n+(x%3+3)%3,0);
const add=(a,b,d)=>enc(vec(a,d).map((x,i)=>x+vec(b,d)[i]));
const mul=(k,a,d)=>enc(vec(a,d).map(x=>k*x));
const A=Array.from({length:9},(_,i)=>i), Z=Array.from({length:81},(_,i)=>i);
const T=A.filter(x=>x&&x<mul(2,x,2)), B=T.map(t=>{let [x,y]=vec(t,2);return enc([-y,x])});
const a2=A.map(x=>A.map(y=>add(x,y,2))), a4=Z.map(x=>Z.map(y=>add(x,y,4)));
const n2=A.map(x=>mul(2,x,2)), n4=Z.map(x=>mul(2,x,4));
const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
const bits=x=>{let a=[];while(x){let b=x&-x;a.push(31-Math.clz32(b));x^=b}return a};
const ALL=(1<<27)-1;
function assert(x,m){if(!x)throw Error(m)}
function geometry(i){
 let orbits=[], label=Array(81).fill(-1);
 for(let v of F)for(let c of A){let xs=F.map(u=>{
  const j=a2[mul(u,T[i],2)][mul(v,B[i],2)];
  const h=a2[c][a2[u===2?T[i]:0][mul(u*v,B[i],2)]];
  return h*9+j;
 });const k=orbits.length;orbits.push(xs);for(const x of xs){assert(label[x]<0,'duplicate');label[x]=k}}
 assert(label.every(x=>x>=0),'partition');return {orbits,label};
}
const geom=T.map((_,i)=>geometry(i));
function translate(m,s){let z=0;for(let k of bits(m))z|=1<<(9*Math.floor(k/9)+a2[k%9][s]);return z}
function layer(Q,i){
 const {label}=geom[i]; const q=new Set(Q.filter(x=>x%3===0).map(x=>x/3));
 let pair=Array(27).fill(0), triple=Array.from({length:27},()=>Array(27).fill(0));
 function forbid(ids){const a=[...new Set(ids)].sort((x,y)=>x-y);
  assert(a.length>=2,'orbit alone violates cap');
  if(a.length===2){pair[a[0]]|=1<<a[1];pair[a[1]]|=1<<a[0]}
  else for(let x of a)for(let y of a)if(x!==y)triple[x][y]|=1<<a.find(z=>z!==x&&z!==y);
 }
 for(let x of Z)for(let y=x+1;y<81;y++){
  if(x%9===y%9){let h=a2[Math.floor(x/9)][n2[Math.floor(y/9)]];if(q.has(h)||q.has(n2[h]))forbid([label[x],label[y]])}
  const z=n4[a4[x][y]];assert(z!==x&&z!==y,'distinct points');
  forbid([label[x],label[y],label[z]]);
 }
 const full=Array.from({length:8},()=>new Set()), canon=Array.from({length:8},()=>new Set());
 function dfs(m,available,ban,k){
  assert(k<=6,'layer exceeds six');full[k].add(m);
  if(A.every(s=>translate(m,s)>=m))canon[k].add(m);
  while(available){const b=available&-available;available^=b;let x=31-Math.clz32(b),nban=ban|pair[x];for(const y of bits(m))nban|=triple[x][y];dfs(m|b,available&~nban,nban,k+1)}
 }
 dfs(0,ALL,0,0);return {full,canon};
}
function cross(i,j,k){
 const lam=[1,2].flatMap(y=>[1,2].map(z=>[1,y,z])).find(l=>a2[a2[T[i]][mul(l[1],T[j],2)]][mul(l[2],T[k],2)]===0);
 assert(lam,'dependence');const tab=Array.from({length:27},()=>Array(27).fill(0));
 for(let x=0;x<27;x++)for(let y=0;y<27;y++)for(let p of geom[i].orbits[x])for(let q of geom[j].orbits[y]){
  let r=mul((3-lam[2])%3,a4[p][mul(lam[1],q,4)],4);
  // lam[2] is its own inverse in F3; r= -lam[2]*(p+lam[1]*q).
  tab[x][y]|=1<<geom[k].label[r];
 }
 return tab;
}

function banned(tab,a,b){let z=0;for(let x of bits(a))for(let y of bits(b))z|=tab[x][y];return z}
function subchoices(allowed,full,n){if(n===0)return [0];let out=[];for(let s=allowed;s;s=(s-1)&allowed)if(pc(s)===n&&full[n].has(s))out.push(s);return out}

// Two saturated sections: normalize first section to zero height and its
// two six-layers by independent A translations, expand all second sections.
const tabs=new Map();
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++)tabs.set([i,j,k].join(),cross(i,j,k));

function catalog(Q){
 const layers=T.map((_,i)=>layer(Q,i)), cats=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const [k,l]=[0,1,2,3].filter(x=>x!==i&&x!==j);
  const t1=cross(i,j,k),t2=cross(i,j,l),t3=cross(i,k,l),t4=cross(j,k,l);
  for(let a of layers[i].canon[6])for(let b of layers[j].canon[6]){
   const cs=subchoices(ALL^banned(t1,a,b),layers[k].full,3);
   if(!cs.length)continue;
   const ds=subchoices(ALL^banned(t2,a,b),layers[l].full,3);
   for(let c of cs)for(let d of ds)if(!((banned(t3,a,c)|banned(t4,b,c))&d)){
    const m=[];m[i]=a;m[j]=b;m[k]=c;m[l]=d;cats.push(m);
   }
  }
 }
 return cats;
}
const mat=(M,a)=>enc([M[0]*vec(a,2)[0]+M[1]*vec(a,2)[1],M[2]*vec(a,2)[0]+M[3]*vec(a,2)[1]]);
const mats=Array.from({length:81},(_,x)=>vec(x,4)), gl=mats.filter(m=>(m[0]*m[3]-m[1]*m[2])%3!==0);
function canonicalH(a){return Math.min(a,mul(2,a,3));}
function stabilizer(Q){
 const Qset=new Set(Q),out=[];
 for(const M of gl){
  let good=false;
  for(let u of A)for(let s of [1,2]){
   if(Q.every(q=>{const z=q%3,h=Math.floor(q/3);return Qset.has(canonicalH(3*a2[mat(M,h)][mul(z,u,2)]+(s*z)%3));}))good=true;
  }
  if(good)out.push(M);
 }
 return out;
}
function transform(M,P,m){
 const out=[0,0,0,0];
 for(let i=0;i<4;i++){
  const t=mat(M,T[i]),ct=Math.min(t,n2[t]),k=T.indexOf(ct),sgn=t===ct?1:2;
  for(let label of bits(m[i]))for(let p of geom[i].orbits[label]){
   const a=Math.floor(p/9),j=p%9;
   const aa=mul(sgn,a2[mat(M,a)][mat(P,j)],2),jj=mul(sgn,a2[mat(M,j)][mat(P,T[i])],2);
   out[k]|=1<<geom[k].label[9*aa+jj];
  }
 }
 return out;
}
function normalized(m){
 const [i,j]=[0,1,2,3].filter(i=>pc(m[i])===6);assert(i!==undefined&&j!==undefined,'large pair');
 const choices=(a)=>{const v=A.map(s=>translate(a,s)),lo=Math.min(...v);return A.filter(s=>v[s]===lo);};
 const coeff=T.map(t=>F.flatMap(a=>F.map(b=>[a,b])).find(([a,b])=>a2[mul(a,T[i],2)][mul(b,T[j],2)]===t));
 let out=[];
 for(let s of choices(m[i]))for(let t of choices(m[j]))out.push(m.map((v,h)=>translate(v,a2[mul(coeff[h][0],s,2)][mul(coeff[h][1],t,2)])));
 return out;
}

function assignments(profile){
 const out=new Map();
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(j!==i)for(let k=0;k<4;k++)if(k!==i&&k!==j){
  let l=6-i-j-k,m=[];m[i]=profile[0];m[j]=profile[1];m[k]=profile[2];m[l]=profile[3];
  if(!out.has(m.join()))out.set(m.join(),{sizes:m,i,j,k,l});
 }
 return [...out.values()];
}
const types=[];
const bound=[[5,4,3],[4,3,3],[3,3,3]];
for(let a=0;a<=6;a++)for(let b=0;b<=a;b++)for(let c=0;c<=b;c++)for(let d=0;d<=c;d++){
 const m=[a,b,c,d];if(a+b+c+d!==15)continue;
 let good=true;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++)if(m[i]+m[j]+m[k]>15||(m[j]>=4&&m[k]>bound[m[i]-4][m[j]-4]))good=false;
 if(good)types.push(m);
}
function near(Q){
 const layers=T.map((_,i)=>layer(Q,i)), rows=[],cats=[];
 const tabs=new Map();for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(j!==i)for(let k=0;k<4;k++)if(k!==i&&k!==j)tabs.set([i,j,k].join(),cross(i,j,k));
 const cache=layers.map(()=>new Map());
 function subs(i,allowed,n){let key=allowed*8+n,m=cache[i];if(!m.has(key))m.set(key,subchoices(allowed,layers[i].full,n));return m.get(key);}
 for(let profile of types)for(let {sizes,i,j,k,l} of assignments(profile)){
  const t1=tabs.get([i,j,k].join()),t2=tabs.get([i,j,l].join()),t3=tabs.get([i,k,l].join()),t4=tabs.get([j,k,l].join());
  let pairs=0,accepted=0;
  for(let a of layers[i].canon[sizes[i]])for(let b of layers[j].canon[sizes[j]]){
   pairs++;
   const cs=subs(k,ALL^banned(t1,a,b),sizes[k]);if(!cs.length)continue;
   const ds=subs(l,ALL^banned(t2,a,b),sizes[l]);if(!ds.length)continue;
   for(let c of cs)for(let d of ds)if(!((banned(t3,a,c)|banned(t4,b,c))&d)){
    let m=[];m[i]=a;m[j]=b;m[k]=c;m[l]=d;cats.push(m);accepted++;
   }
  }
  rows.push({sizes,pairs,accepted});
 }
 return {Q,rows,cats,layers,tabs};
}
function normalizeNear(m){
 const [i,j]=[0,1,2,3].sort((a,b)=>pc(m[b])-pc(m[a])||a-b);
 const choices=(a)=>{const v=A.map(s=>translate(a,s)),lo=Math.min(...v);return A.filter(s=>v[s]===lo);};
 const coeff=T.map(t=>F.flatMap(a=>F.map(b=>[a,b])).find(([a,b])=>a2[mul(a,T[i],2)][mul(b,T[j],2)]===t));
 let out=[];
 for(let s of choices(m[i]))for(let t of choices(m[j]))out.push(m.map((v,h)=>translate(v,a2[mul(coeff[h][0],s,2)][mul(coeff[h][1],t,2)])));
 return out;
}


// Cache the images of each of the 108 orbit labels under each linear generator.
const permCache=new Map(),shiftCache=new Map(),coefCache=new Map();
function fastTransform(M,P,m){
 let key=M.join()+"/"+P.join(),perm=permCache.get(key);
 if(!perm){perm=[];for(let i=0;i<4;i++){let row=[];for(let k=0;k<27;k++){let a=[0,0,0,0];a[i]=1<<k;let b=transform(M,P,a),j=b.findIndex(x=>x!==0);assert(j>=0&&pc(b[j])===1,"orbit permutation");row.push([j,b[j]]);}perm.push(row)}permCache.set(key,perm)}
 let out=[0,0,0,0];for(let i=0;i<4;i++)for(let k of bits(m[i])){let [j,b]=perm[i][k];out[j]|=b}return out;
}
function fastShifts(m){let v=shiftCache.get(m);if(!v){v=A.map(s=>translate(m,s));shiftCache.set(m,v)}return v}
function fastNormalize(m){
 const [i,j]=[0,1,2,3].sort((a,b)=>pc(m[b])-pc(m[a])||a-b);
 const key=4*i+j;let shifts=coefCache.get(key);
 if(!shifts){const coeff=T.map(t=>F.flatMap(a=>F.map(b=>[a,b])).find(([a,b])=>a2[mul(a,T[i],2)][mul(b,T[j],2)]===t));shifts=A.map(s=>A.map(t=>coeff.map(([a,b])=>a2[mul(a,s,2)][mul(b,t,2)])));coefCache.set(key,shifts)}
 const vs=m.map(fastShifts),lo=Math.min(...vs[i]),hi=Math.min(...vs[j]),out=[];
 for(let s=0;s<9;s++)if(vs[i][s]===lo)for(let t=0;t<9;t++)if(vs[j][t]===hi)out.push(vs.map((v,h)=>v[shifts[s][t][h]]));return out;
}

function run15(qi){
 const Q=Qs[qi],{rows,cats,layers,tabs}=near(Q),lookup=new Map(cats.map((m,i)=>[m.join(),i]));
 assert(lookup.size===cats.length,'duplicate normalized pattern');
 const Ms=stabilizer(Q),id=[1,0,0,1],zero=[0,0,0,0],generators=[...Ms.map(m=>[m,zero]),...[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]].map(p=>[id,p])];
 const seen=new Set(),classes=[],classOf=new Map();
 for(let i=0;i<cats.length;i++)if(!seen.has(i)){
  let queue=[i];seen.add(i);
  for(let k=0;k<queue.length;k++)for(let [M,P] of generators)for(let m of fastNormalize(fastTransform(M,P,cats[queue[k]]))){
    let v=lookup.get(m.join());assert(v!==undefined,'transformed pattern missing');if(!seen.has(v)){seen.add(v);queue.push(v);}
  }
  for(const v of queue)classOf.set(v,classes.length);
  let m=cats[i],extensions=[];
  for(let c=0;c<4;c++)for(let k=0;k<27;k++)if(!(m[c]&(1<<k))){
    let a=m.slice();a[c]|=1<<k;
    if(pc(a[c])>6||!layers[c].full[pc(a[c])].has(a[c]))continue;
    let ok=true;for(let x=0;x<4;x++)for(let y=x+1;y<4;y++)for(let z=y+1;z<4;z++)if(banned(tabs.get([x,y,z].join()),a[x],a[y])&a[z])ok=false;
    if(ok)extensions.push([c,k]);
  }
  classes.push({mask:m,size:queue.length,extensions});
 }
 assert(seen.size===cats.length,'coverage');
 const parents=[[3154449,2753569,67117312,16781440],[3154449,2753569,67117312,16781440],[3154449,2753569,67117312,16781440],[2433033,16778368,2687752,67109889],[2756641,33562632,2368530,264320],[4210720,8389136,950275,2392594]];
 for(const c of classes)c.deletions={};
 for(const pi of [[0],[1],[2,3,4,5]][qi]){
  const m=parents[pi],pos=m.flatMap((v,i)=>bits(v).map(k=>[i,k]));assert(pos.length===18,'parent size');
  for(let a=0;a<18;a++)for(let b=a+1;b<18;b++)for(let c=b+1;c<18;c++){
   const removed=[pos[a],pos[b],pos[c]],v=m.slice();for(const [i,k] of removed)v[i]^=1<<k;
   const ids=fastNormalize(v).map(w=>classOf.get(lookup.get(w.join())));
   assert(ids.every(id=>id===ids[0]&&id!==undefined),'triple deletion class');
   const rec=classes[ids[0]];if(!(pi in rec.deletions))rec.deletions[pi]={mask:v,removed};
  }
 }
 return {Q,types,rows,total:cats.length,classes};
}
console.log(JSON.stringify(run15(Number(process.argv[2]??0))));
