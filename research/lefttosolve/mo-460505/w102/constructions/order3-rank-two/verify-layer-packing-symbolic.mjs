// Independent symbolic replay of the rank-two layer bounds.
// All operations are in F_3^2. Layer labels are 27-bit masks.
const F=[0,1,2], A=Array.from({length:9},(_,i)=>i), Qs=[[1,3,9,13],[1,3,10,14],[1,4,10,13]];
const add=A.map(x=>A.map(y=>3*((Math.floor(x/3)+Math.floor(y/3))%3)+(x+y)%3));
const mul=(s,x)=>3*((s*Math.floor(x/3))%3)+(s*(x%3))%3;
const neg=A.map(x=>mul(2,x)), T=A.filter(x=>x&&x<neg[x]), B=T.map(t=>3*((3-t%3)%3)+Math.floor(t/3));
const pc=x=>{let n=0;while(x){x&=x-1;n++}return n}, bits=x=>{let a=[];while(x){let b=x&-x;a.push(31-Math.clz32(b));x^=b}return a};
const ALL=(1<<27)-1;
const sum=xs=>xs.reduce((a,b)=>add[a][b],0);
const assert=(x,m)=>{if(!x)throw Error(m)};
function layer(Q,i){
 const t=T[i],b=B[i],dirs=new Set([...Q.filter(q=>q%3===0).map(q=>q/3),t]);
 const targets=[0,add[neg[t]][b],add[neg[t]][neg[b]]];
 const ok=[];
 for(let m=0;m<512;m++){
  let x=bits(m),valid=true;
  for(let j=0;j<x.length;j++)for(let k=j+1;k<x.length;k++){
   let d=add[x[j]][neg[x[k]]];
   if(dirs.has(d)||dirs.has(neg[d]))valid=false;
   for(let l=k+1;l<x.length;l++)if([0,neg[t]].includes(sum([x[j],x[k],x[l]])))valid=false;
  }
  if(valid)ok.push(m);
 }
 const full=Array.from({length:7},()=>new Set()),canon=Array.from({length:7},()=>new Set());
 function translate(m,a){let s=0;for(let p of bits(m))s|=1<<(9*Math.floor(p/9)+add[p%9][a]);return s}
 for(let x of ok)for(let y of ok){
  let forbidden=0;for(let a of bits(x))for(let b of bits(y))for(let c of targets)forbidden|=1<<add[c][neg[add[a][b]]];
  for(let z of ok)if(!(z&forbidden)){
   let m=x|(y<<9)|(z<<18),n=pc(m);
   assert(n<=6,'layer bound');full[n].add(m);
   if(A.every(a=>translate(m,a)>=m))canon[n].add(m);
  }
 }
 return {full,canon};
}
function cross(i,j,k){
 let inds=[i,j,k],lam=[1,2].flatMap(y=>[1,2].map(z=>[1,y,z])).find(l=>sum(inds.map((i,a)=>mul(l[a],T[i])))===0);
 let tab=Array.from({length:27},()=>Array(27).fill(0));
 for(let v of F)for(let w of F)for(let z of F){
  let vs=[v,w,z],corrections=new Set();
  for(let a of F)for(let b of F)for(let c of F){
   let us=[a,b,c];
   if(sum(inds.map((i,p)=>mul(lam[p],add[mul(us[p],T[i])][mul(vs[p],B[i])]))))continue;
   corrections.add(neg[sum(inds.map((i,p)=>mul(lam[p],add[us[p]===2?T[i]:0][mul(us[p]*vs[p],B[i])])) )]);
  }
  assert(corrections.size===1,'correction');
  let f=[...corrections][0];
  for(let x of A)for(let y of A){
   let c=mul(lam[2],sum([f,neg[x],neg[mul(lam[1],y)]]));
   tab[v*9+x][w*9+y]|=1<<(z*9+c);
  }
 }
 return tab;
}
const base=[5,4,3,4,3,3,3,3,3];let total=0,rows=0;
for(let qi=0;qi<3;qi++){
 let L=T.map((_,i)=>layer(Qs[qi],i));
 console.log('Q',Qs[qi],L.map(l=>l.canon.map(s=>s.size)));
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=0;k<4;k++)if(k!==i&&k!==j){
  const tab=cross(i,j,k);let mx=[];
  for(let a=4;a<=6;a++)for(let b=4;b<=6;b++){
   let best=0;
   for(let x of L[i].canon[a]){
    let rows=Array(27).fill(0);for(let p of bits(x))for(let q=0;q<27;q++)rows[q]|=tab[p][q];
    for(let y of L[j].canon[b]){
     let ban=0;for(let q of bits(y))ban|=rows[q];let allowed=ALL^ban;
     for(let s=allowed;s;s=(s-1)&allowed){let n=pc(s);if(n>best&&n<=6&&L[k].full[n].has(s))best=n}
     total++;
    }
   }
   mx.push(best);
  }
  assert(mx.every((v,i)=>v<=base[i]),'universal table');
  console.log(qi,i,j,k,mx.join(','));rows++;
 }
}
assert(rows===36&&total===30776922,'domain size');
console.log('all rows and normalized pairs',rows,total);
