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

// Independent final cap test in all seven vector coordinates, not layer tables.
const W=Array.from({length:2187},(_,i)=>i), B3=Array.from({length:27},(_,i)=>i);
const a3=B3.map(x=>B3.map(y=>add(x,y,3))), n3=B3.map(x=>mul(2,x,3));
const neg=x=>27*n4[Math.floor(x/27)]+n3[x%27];
const plus=(x,y)=>27*a4[Math.floor(x/27)][Math.floor(y/27)]+a3[x%27][y%27];
const rep=x=>Math.min(x,neg(x));
const pts=W.filter(x=>x&&x===rep(x)), id=new Int16Array(2187);id.fill(-1);
pts.forEach((x,i)=>{id[x]=i;id[neg(x)]=i});
const np=pts.length, sumTable=new Int16Array(np*np), diffTable=new Int16Array(np*np);
for(let i=0;i<np;i++)for(let j=0;j<np;j++){
 sumTable[i*np+j]=id[plus(pts[i],pts[j])];
 diffTable[i*np+j]=id[plus(pts[i],neg(pts[j]))];
}
function compatible(Q,M){
 const v=Q.map(q=>id[q*81]),seen=new Uint8Array(np);
 for(let i=0;i<4;i++)for(let z=0;z<3;z++)for(const k of bits(M[i][z]??0))for(const p of geom[i].orbits[k]){
  const h=3*Math.floor(p/9)+z, j=p%9;
  v.push(id[(9*h+j)*9+T[i]]);
 }
 for(const x of v){assert(x>=0&&!seen[x],'distinct physical points');seen[x]=1}
 for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){
  const k=v[i]*np+v[j];
  if(seen[sumTable[k]]||seen[diffTable[k]])return false;
 }
 return true;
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
 let count={Q,normalized:cats.length,expanded:ex.length,joined:0,passed:0,joined6:0,passed6:0,joined3:0,passed3:0,example:null,pairClasses:{},differentLargeChartPairs:0};
 for(let x of F)for(let y of F)if(x||y){
  const z=[x,y,(x+y)%3,(2*x+y)%3], h=z.indexOf(0);assert(z.filter(v=>!v).length===1,'unique shared chart');
  for(const a of cats)for(const b of index[h].get(a[h])??[]){
   count.joined++;const k=pc(a[h]);count['joined'+k]++;
   const M=T.map((_,i)=>{const m=Array(3);m[0]=a[i];m[z[i]]=b[i];return m});
   if(!compatible(Q,M))continue;
   count.passed++;count['passed'+k]++; const ka=a.map(pc).map((v,i)=>v===6?i:-1).filter(i=>i>=0).join('');const kb=b.map(pc).map((v,i)=>v===6?i:-1).filter(i=>i>=0).join('');const key=ka+'/'+kb+'/'+k;count.pairClasses[key]=(count.pairClasses[key]||0)+1;if(ka!==kb)count.differentLargeChartPairs++;count.example??={z,a,b};
  }
 }
 assert(count.differentLargeChartPairs===0,'different large chart pairs');report.push(count);
}
console.log(JSON.stringify(report));
