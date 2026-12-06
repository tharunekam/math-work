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
const expected=[[54,54,27,27],[108,54,54,54],[108,108,108,108]];
let total=0;
for(let qi=0;qi<3;qi++){
 let layers=T.map((_,i)=>layer(Qs[qi],i));
 assert(layers.every((l,i)=>l.canon[6].size===expected[qi][i]),'six-set census');
 console.log('Q',Qs[qi], 'canonical layer counts',layers.map(l=>l.canon.map(s=>s.size)));
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=0;k<4;k++)if(k!==i&&k!==j){
  let tab=cross(i,j,k), mx=[], checked=0;
  for(let na=4;na<=6;na++)for(let nb=4;nb<=6;nb++){
   let best=0;
   for(let a of layers[i].canon[na]){
    let row=Array(27).fill(0);for(let x of bits(a))for(let y=0;y<27;y++)row[y]|=tab[x][y];
    for(let b of layers[j].canon[nb]){
     let ban=0;for(let y of bits(b))ban|=row[y];
     let allowed=ALL^ban;
     for(let s=allowed;s;s=(s-1)&allowed){const n=pc(s);if(n>best&&n<=6&&layers[k].full[n].has(s))best=n}
     checked++;
    }
   }
   mx.push(best);
   assert(na+nb+best<=15,'cross-layer bound');
   if(na===6&&nb===6)assert(best<=3,'two six-layers');
  }
  total+=checked;console.log('pair',i,j,'third',k,'max',mx.join(','),'pairs',checked);
 }
}
console.log('total normalized pairs',total);
