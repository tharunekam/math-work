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
function subchoices(allowed,full,n){let out=[];for(let s=allowed;s;s=(s-1)&allowed)if(pc(s)===n&&full[n].has(s))out.push(s);return out}

// Two saturated sections: normalize first section to zero height and its
// two six-layers by independent A translations, expand all second sections.
const tabs=new Map();
for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++)tabs.set([i,j,k].join(),cross(i,j,k));
function compatible(Q,M){
 for(let i=0;i<4;i++){
  const p=geom[i].orbits, sets=F.map(h=>M[i][h]===undefined?[]:bits(M[i][h]).flatMap(x=>p[x]));
  for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)for(const x of sets[a])for(const y of sets[b]){
   if(x%9!==y%9)continue;
   const h=a2[Math.floor(x/9)][n2[Math.floor(y/9)]],w=3*h+(a-b+3)%3;
   if(Q.includes(w)||Q.includes(mul(2,w,3)))return false;
  }
  const third=new Set(sets[2]);for(const x of sets[0])for(const y of sets[1])if(third.has(n4[a4[x][y]]))return false;
 }
 for(let x of F)for(let y of F){
  const z=[x,y,(x+y)%3,(2*x+y)%3],m=z.map((h,i)=>M[i][h]??0);
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++)
   if(banned(tabs.get([i,j,k].join()),m[i],m[j])&m[k])return false;
 }
 return true;
}

const V7=Array.from({length:2187},(_,x)=>vec(x,7)), neg=V7.map(a=>enc(a.map(x=>2*x)));
const canonical=x=>Math.min(x,neg[x]);
const ix=V7.map((_,x)=>canonical(x)), N=2187;
const plus=new Uint16Array(N*N),minus=new Uint16Array(N*N);
for(let x=1;x<N;x++)if(ix[x]===x)for(let y=1;y<x;y++)if(ix[y]===y){
 let a=0,b=0;for(let k=0;k<7;k++){a=3*a+(V7[x][k]+V7[y][k])%3;b=3*b+(V7[x][k]+3-V7[y][k])%3;}
 plus[x*N+y]=plus[y*N+x]=ix[a];minus[x*N+y]=minus[y*N+x]=ix[b];
}

function transform(a,b){
 for(let d=1;d<N;d*=3)for(let start=0;start<N;start+=3*d)for(let i=start;i<start+d;i++){
  const j=i+d,k=j+d, x=a[i],y=a[j],z=a[k],u=b[i],v=b[j],w=b[k];
  a[i]=x+y+z;b[i]=u+v+w;
  a[j]=x-v+w-z;b[j]=u+y-v-z;
  a[k]=x+v-y-w;b[k]=u-y+z-w;
 }
}
function spectrum(present){
 const a=new Int32Array(N),b=new Int32Array(N);
 for(let x=1;x<N;x++)if(present[x]){a[x]=a[neg[x]]=1;}

 transform(a,b);
 assert(a[0]===224&&b[0]===0,'mass');
 let hist={};for(let x=1;x<N;x++)if(ix[x]===x){assert(b[x]===0,'real spectrum');let m=(a[x]+112)/3;assert(Number.isInteger(m)&&m>=0&&m<=112,'section size');hist[m]=(hist[m]||0)+1;}
 assert(Object.values(hist).reduce((a,b)=>a+b,0)===1093,'sections');
 assert(Object.entries(hist).reduce((a,[m,n])=>a+Number(m)*n,0)===112*364,'first moment');
 assert(Object.entries(hist).reduce((a,[m,n])=>a+Number(m)*(Number(m)-1)*n,0)===112*111*121,'second moment');
 const low=new Int32Array(N),im=new Int32Array(N);let m=0;
 for(let x=1;x<N;x++)if(ix[x]===x&&(a[x]+112)/3===22){low[x]=low[neg[x]]=1;m++;}
 transform(low,im);let max=0,counts={};
 for(let x=1;x<N;x++)if(present[x]){assert(im[x]===0,'real');let k=(low[x]+m)/3;assert(Number.isInteger(k),'integer');max=Math.max(max,k);counts[k]=(counts[k]||0)+1;}
 assert(Object.entries(counts).reduce((a,[k,n])=>a+Number(k)*n,0)===m*22,'incidence');
 assert(108*max<24*m,'weight obstruction');
 return {m,max,contradiction:true};
}

function extension(Q,M){
  const encode=(i,h,p)=>ix[((Math.floor(p/9)*3+h)*9+p%9)*9+T[i]];
  const pts=Q.map(q=>q*81), candidates=[];
  let fixedCounts=M.map(m=>m.reduce((sum,x)=>sum+pc(x??0),0));
  for(let i=0;i<4;i++)for(let h=0;h<3;h++){
    if(M[i][h]!==undefined){for(const k of bits(M[i][h]))pts.push(...geom[i].orbits[k].map(p=>encode(i,h,p)));}
    else if(fixedCounts[i]<12)for(let k=0;k<27;k++)candidates.push({i,h,k,p:geom[i].orbits[k].map(p=>encode(i,h,p))});
  }
  const target=36-fixedCounts.reduce((a,b)=>a+b,0);
  const present=new Uint8Array(N), banned=new Uint16Array(N);
  for(const p of pts)present[p]=1;
  const pair=(x,y)=>[plus[x*N+y],minus[x*N+y]];
  for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){const k=pts[i]*N+pts[j],a=plus[k],b=minus[k];assert(!present[a]&&!present[b]&&a&&b,'base not cap');banned[a]++;banned[b]++;}
  function can(c){
    if(fixedCounts[c.i]>=12||c.p.some(p=>present[p]||banned[p]))return false;
    for(let i=0;i<3;i++)for(let j=0;j<i;j++)for(const z of pair(c.p[i],c.p[j]))if(present[z]||c.p.includes(z))return false;
    return true;
  }
  const initial=candidates.filter(can);
  for(const c of initial){c.base=[];for(const p of c.p)for(const x of pts)c.base.push(...pair(p,x));for(let i=0;i<3;i++)for(let j=0;j<i;j++)c.base.push(...pair(c.p[i],c.p[j]));}
  let chosen=[],nodes=0,leaves=0,complete=0,firstComplete=null,first=null,holes={},spectra={};
  function dfs(pool,left){
    nodes++;if(!left){leaves++;let missing=0;for(let x=1;x<N;x++)if(ix[x]===x&&!present[x]&&!banned[x])missing++;holes[missing]=(holes[missing]||0)+1;first??=chosen.map(c=>[c.i,c.h,c.k]);if(!missing){complete++;firstComplete??=chosen.map(c=>[c.i,c.h,c.k]);const h=spectrum(present);let key=JSON.stringify(h);spectra[key]=(spectra[key]||0)+1;}return null;}
    if(pool.length<left)return null;
    let capacity=0;for(let i=0;i<4;i++)capacity+=Math.min(12-fixedCounts[i],pool.filter(c=>c.i===i).length);
    if(capacity<left)return null;
    for(let a=0;a<=pool.length-left;a++){
      const c=pool[a];if(!can(c))continue;
      const changes=c.base.slice();
      for(const d of chosen)for(const p of c.p)for(const q of d.p)changes.push(...pair(p,q));
      for(const z of changes)banned[z]++;
      for(const p of c.p)present[p]=1;
      chosen.push(c);fixedCounts[c.i]++;
      const result=dfs(pool.slice(a+1).filter(can),left-1);
      fixedCounts[c.i]--;chosen.pop();for(const p of c.p)present[p]=0;for(const z of changes)banned[z]--;
      if(result)return result;
    }
    return null;
  }
  const witness=dfs(initial,target);
  return {initial:initial.length,nodes,witness:first,leaves,complete,firstComplete,holes,spectra};
}

let report=[];
for(const Q of Qs){
 const layers=T.map((_,i)=>layer(Q,i)), cats=[], expanded=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const [k,l]=[0,1,2,3].filter(x=>x!==i&&x!==j);
  const t1=cross(i,j,k),t2=cross(i,j,l),t3=cross(i,k,l),t4=cross(j,k,l),cat=[];
  for(let a of layers[i].canon[6])for(let b of layers[j].canon[6]){
   const cs=subchoices(ALL^banned(t1,a,b),layers[k].full,3);
   if(!cs.length)continue;
   const ds=subchoices(ALL^banned(t2,a,b),layers[l].full,3);
   for(let c of cs)for(let d of ds)if(!((banned(t3,a,c)|banned(t4,b,c))&d)){
    const m=[];m[i]=a;m[j]=b;m[k]=c;m[l]=d;cat.push(m);
   }
  }
  cats.push(...cat);
  const coeff=T.map(t=>F.flatMap(a=>F.map(b=>[a,b])).find(([a,b])=>a2[mul(a,T[i],2)][mul(b,T[j],2)]===t));
  for(const m of cat)for(const s of A)for(const t of A)expanded.push(m.map((v,h)=>translate(v,a2[mul(coeff[h][0],s,2)][mul(coeff[h][1],t,2)])));
 }
 const ex=[...new Map(expanded.map(m=>[m.join(),m])).values()], index=T.map((_,i)=>{
  const m=new Map();for(const z of ex){if(!m.has(z[i]))m.set(z[i],[]);m.get(z[i]).push(z)}return m;
 });
 let count={Q,normalized:cats.length,expanded:ex.length,joined:0,passed:0,joined6:0,passed6:0,joined3:0,passed3:0,example:null,extendible:0,extensionNodes:0,extensionHistogram:{},extensionExample:null,leaves:0,completeCaps:0,completeJoins:0,holes:{},completeExample:null,spectra:{}};
 for(let x of F)for(let y of F)if(x||y){
  const z=[x,y,(x+y)%3,(2*x+y)%3], h=z.indexOf(0);assert(z.filter(v=>!v).length===1,'unique shared chart');
  for(const a of cats)for(const b of index[h].get(a[h])??[]){
   count.joined++;const k=pc(a[h]);count['joined'+k]++;
   const M=T.map((_,i)=>{const m=Array(3);m[0]=a[i];m[z[i]]=b[i];return m});
   if(!compatible(Q,M))continue;
   count.passed++;count['passed'+k]++;count.example??={z,a,b}; const e=extension(Q,M);count.extensionNodes+=e.nodes;for(const [h,n] of Object.entries(e.spectra))count.spectra[h]=(count.spectra[h]||0)+n;count.leaves+=e.leaves;count.completeCaps+=e.complete;if(e.complete){count.completeJoins++;count.completeExample??={z,a,b,extra:e.firstComplete};}for(const [h,n] of Object.entries(e.holes))count.holes[h]=(count.holes[h]||0)+n;count.extensionHistogram[e.initial]=(count.extensionHistogram[e.initial]||0)+1;if(e.witness){count.extendible++;count.extensionExample??={z,a,b,extra:e.witness};}
  }
 }
 report.push(count);
}
console.log(JSON.stringify(report.map(({Q,completeCaps,spectra})=>({Q,completeCaps,spectra}))));
