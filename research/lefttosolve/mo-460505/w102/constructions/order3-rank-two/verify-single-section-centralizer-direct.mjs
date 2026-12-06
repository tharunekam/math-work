// Independent direct full-matrix orbit enumeration; shared physical catalogue generator from the pinned previous source.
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
function subchoices(allowed,full,n){let out=[];for(let s=allowed;s;s=(s-1)&allowed)if(pc(s)===n&&full[n].has(s))out.push(s);return out}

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

const reps=[[0],[0],[0,18,19,90]];
const norm3=a=>(a%3+3)%3;
const matrix=(n)=>[Math.floor(n/27)%3,Math.floor(n/9)%3,Math.floor(n/3)%3,n%3];
const mv=(m,x)=>[norm3(m[0]*x[0]+m[1]*x[1]),norm3(m[2]*x[0]+m[3]*x[1])];
const av=(a,b)=>[norm3(a[0]+b[0]),norm3(a[1]+b[1])];
const e2=x=>3*x[0]+x[1];
const quad=q=>{let a=vec(q,3);return Math.min(q,enc(a.map(x=>-x)))};
function runDirect(){
 const report=[];
 for(let z=0;z<Qs.length;z++){
  const Q=Qs[z], cats=catalog(Q), index=new Map(cats.map((m,i)=>[m.join(),i])),Ms=[];
  // Independent full scan of all (M,u,s) extensions.
  for(let n=0;n<81;n++){
   const M=matrix(n);if(norm3(M[0]*M[3]-M[1]*M[2])===0)continue;
   for(let u=0;u<9;u++)for(let s=1;s<=2;s++){
    let image=Q.map(q=>{let a=vec(q,3),b=mv(M,a.slice(0,2)),c=av(b,vec(u,2).map(x=>norm3(x*a[2])));return quad(enc([...c,norm3(s*a[2])]));}).sort((a,b)=>a-b);
    if(image.join()===Q.join()&&!Ms.some(x=>x.join()===M.join()))Ms.push(M);
   }
  }
  const classes=[];
  // Direct orbit from a representative using every M and P, then all R.
  // R is not independently normalized: retain every image that appears in
  // the normalized catalogue, including those with nontrivial stabilizers.
  for(const i of reps[z]){
   let m=cats[i],pts=[];
   for(let k=0;k<4;k++)for(let b of bits(m[k]))for(let p of geom[k].orbits[b])pts.push([vec(Math.floor(p/9),2),vec(p%9,2),vec(T[k],2)]);
   const found=new Set();
   for(const M of Ms)for(let pn=0;pn<81;pn++){
    const P=matrix(pn), img=pts.map(([a,j,t])=>[av(mv(M,a),mv(P,j)),av(mv(M,j),mv(P,t)),mv(M,t)]);
    const masks=[0,0,0,0];
    for(let [a,j,t] of img){
     let k=T.indexOf(e2(t)),sgn=1;
     if(k<0){sgn=2;k=T.indexOf(e2(t.map(x=>norm3(-x))));}
     assert(k>=0,'chart');let aa=e2(a.map(x=>norm3(sgn*x))),jj=e2(j.map(x=>norm3(sgn*x)));
     masks[k]|=1<<geom[k].label[9*aa+jj];
    }
    // Each of the 81 R gives independently a linear translation of labels.
    for(let rn=0;rn<81;rn++){
     const R=matrix(rn), mm=masks.map((v,k)=>translate(v,e2(mv(R,vec(T[k],2)))));
     const idx=index.get(mm.join());if(idx!==undefined)found.add(idx);
    }
   }
   classes.push([...found].sort((a,b)=>a-b));
  }
  const all=classes.flat();assert(all.length===cats.length&&new Set(all).size===cats.length,'partition');
  report.push({Q,classes:classes.map(a=>a.length),members:classes});
 }
 return report;
}
console.log(JSON.stringify(runDirect()));
