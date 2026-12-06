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

function completion(Q,i,L,m0){
 // Fixed h3=0 layer, others have h3=1,2. In the same chart,
 // all cross-layer collinear triples have one point of each layer.
 const orbit=geom[i].orbits;
 const pd=(x,y,d)=>{let h=a2[Math.floor(x/9)][n2[Math.floor(y/9)]];let w=3*h+d;return x%9===y%9&&(Q.includes(w)||Q.includes(mul(2,w,3)))};
 let adj=Array(27).fill(0),allowed1=ALL,allowed2=ALL;
 for(let x of bits(m0))for(let y=0;y<27;y++){
  for(let p of orbit[x])for(let q of orbit[y]){
   if(pd(p,q,2))allowed1&=~(1<<y);
   if(pd(p,q,1))allowed2&=~(1<<y);
   adj[y]|=1<<geom[i].label[n4[a4[p][q]]];
  }
 }
 // Q direction from layer 1 to layer 2 has h3 difference -1=2.
 for(let y=0;y<27;y++)for(let z=0;z<27;z++)if(orbit[y].some(p=>orbit[z].some(q=>pd(p,q,2))))adj[y]|=1<<z;
 let best=pc(m0);
 for(let n=0;n<=6;n++)for(let m1 of L.full[n]){
  if(m1&~allowed1)continue;
  let ok=allowed2;for(let y of bits(m1))ok&=~adj[y];
  for(let m2=ok;;m2=(m2-1)&ok){
   let k=pc(m2);
   if(k<=6&&n+k+pc(m0)>best&&L.full[k].has(m2))best=n+k+pc(m0);
   if(!m2)break;
  }
  if(best===12)return 12;
 }
 return best;
}
let total=0,surviving=0;
for(let qi=0;qi<3;qi++){
 const Q=Qs[qi],layers=T.map((_,i)=>layer(Q,i)); let memo=new Map(),stats={};
 function cmp(i,m){let key=i+':'+m;if(!memo.has(key))memo.set(key,completion(Q,i,layers[i],m));return memo.get(key)}
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const [k,l]=[0,1,2,3].filter(x=>x!==i&&x!==j);
  const t1=cross(i,j,k),t2=cross(i,j,l),t3=cross(i,k,l),t4=cross(j,k,l);
  for(let a of layers[i].canon[6])for(let b of layers[j].canon[6]){
   const cs=subchoices(ALL^banned(t1,a,b),layers[k].full,3);
   if(!cs.length)continue;
   const ds=subchoices(ALL^banned(t2,a,b),layers[l].full,3);
   for(let c of cs)for(let d of ds){
    if((banned(t3,a,c)|banned(t4,b,c))&d)continue;
    total++;let sizes=[cmp(i,a),cmp(j,b),cmp(k,c),cmp(l,d)];
    let key=[i,j,...sizes].join(',');stats[key]=(stats[key]||0)+1;
    if(sizes.reduce((a,b)=>a+b,0)>=36)surviving++;
   }
  }
 }
 console.log('Q',Q,stats,'distinct chart checks',memo.size);
}
console.log('total',total,'surviving chart capacity',surviving);
