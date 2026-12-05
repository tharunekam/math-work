function independentCells(){
 const dirs=[];
 function perm(a,rest){if(!rest.length){if(a.filter((v,i)=>i>0&&a[i-1]>v).length===2)dirs.push(a);return}
  for(const v of rest)perm([...a,v],rest.filter(w=>w!==v));}
 perm([],[1,2,3,4,5]);
 const rays=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++)rays.push([a,b,c]);
 const cells=dirs.map(a=>{const seq=[0,...a,0];const cell=[];
  for(let h=0;h<6;h++){const ones=[];
   for(let i=0;i<6;i++){const u=seq[i],v=seq[i+1];if(u<v?(u<=h&&h<v):(u<=h||h<v))ones.push(i)}
   if(ones.length!==3)throw Error('Bad hypersimplex vertex');
   cell.push(rays.findIndex(q=>q.every((x,j)=>x===ones[j])));
  }return cell;
 });
 if(cells.length!==66)throw Error('Bad hypersimplex dimensions');
 return {cells,rays};
}
function setupWords(n){
 const words=[],quads=[];
 for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
  if(i!==k)words.push([i,j,k]);
  for(let l=k;l<n;l++)quads.push([i,j,k,l]);
 }
 const key=t=>t[0]*n*n+t[1]*n+t[2];
 const ids=new Map(words.map((t,i)=>[key(t),i]));
 const get=(i,j,k)=>ids.get(key([i,j,k].sort((a,b)=>a-b)))??-1;
 const bars=[];
 for(const q of quads){
  const w=q.map((_,i)=>get(...q.filter((_,j)=>i!==j)));
  if(w.every(k=>k>=0))bars.push([...new Set(w)]);
 }
 return {words,get,bars};
}
function reductions6(rows){
 const six=setupWords(6),five=setupWords(5);
 const forbidden=five.bars.map(w=>w.reduce((s,j)=>s|1<<j,0));
 const tables=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
  const index=x=>x===j?i:x-Number(x>j);
  const dest=six.words.map(w=>five.get(...w.map(index)));
  tables.push({i,j,dest});
 }
 return rows.map(([m,count])=>{
  const bits=six.words.map((_,k)=>Math.floor(m/2**k)%2);
  const b=(i,j,k)=>bits[six.get(i,j,k)]||0;
  for(const {i,j,dest} of tables){
   if(b(i,i,j)||b(i,j,j))continue;
   let image=0;
   for(let k=0;k<bits.length;k++)if(bits[k])image|=(1<<dest[k]);
   if(!forbidden.some(f=>(image&f)===f))return [m,count,'quotient',i,j,image];
   {
    let compatible=true;
    for(let t=0;t<6;t++)if(t!==i&&t!==j&&b(i,i,t)+b(j,j,t)<2*b(i,j,t))compatible=false;
    if(compatible)return [m,count,'convex',i,j];
   }
  }
  return [m,count,'open'];
 });
}function localCompression(){
 const {cells,rays}=independentCells(),ws=setupWords(6),pairs=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push([i,j]);
 function weights(mask){
  const bit=(i,j,k)=>{const h=ws.get(i,j,k);return h<0?0:Math.floor(mask/2**h)%2};
  const lin=pairs.map(([i,j])=>Array.from({length:6},(_,k)=>k===i?-bit(i,i,j):k===j?-bit(i,j,j):bit(i,i,k)+bit(j,j,k)-2*bit(i,j,k)));
  return lin.map(L=>rays.map(s=>s.reduce((z,k)=>z+L[k],0)));
 }
 function find(A,id,max=3){
  const cols=A.map(w=>cells[id].map(k=>w[k]));
  for(let i=0;i<15;i++)if(cols[i].every(v=>v>=0))return [[i,1]];
  if(max<2)return null;
  for(let i=0;i<15;i++)for(let j=i+1;j<15;j++){
   const U=cols[i],V=cols[j];let lo=0,ld=1,hi=1,hd=0,ok=true;
   for(let k=0;k<6;k++){
    if(U[k]===0&&V[k]<0){ok=false;break}
    if(U[k]>0&&-V[k]*ld>lo*U[k]){lo=-V[k];ld=U[k]}
    if(U[k]<0&&(-U[k])*hi>V[k]*hd){hi=V[k];hd=-U[k]}
   }
   if(!ok || lo*hd>hi*ld)continue;
   if(lo<0||ld<=0||!U.every((v,k)=>lo*v+ld*V[k]>=0))continue;
   return [[i,lo],[j,ld]].filter(v=>v[1]>0);
  }
  if(max<3)return null;
  for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++){
   const a=cols[i],b=cols[j],c=cols[k];
   if(a.some((x,t)=>Math.max(x,b[t],c[t])<0))continue;
   for(let p=0;p<6;p++)for(let q=p+1;q<6;q++){
    let x=b[p]*c[q]-b[q]*c[p],y=c[p]*a[q]-c[q]*a[p],z=a[p]*b[q]-a[q]*b[p];
    if(x<0){x=-x;y=-y;z=-z}
    if(x<=0||y<=0||z<=0)continue;
    if(a.every((u,t)=>u*x+b[t]*y+c[t]*z>=0))return [[i,x],[j,y],[k,z]];
   }
  }
  return null;
 }
 return {weights,find};
}function stationary6(){
 const geo=independentCells(),ws=setupWords(6);
 const cases=geo.cells.map(c=>{const ids=[];for(let i=0;i<6;i++)for(let j=i;j<6;j++)ids.push([c[i],c[j]]);return ids});
 function initialize(mask){
  const bits=ws.words.map((_,i)=>Math.floor(mask/2**i)%2);
  const t=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>Array.from({length:6},(_,k)=>bits[ws.get(i,j,k)]??0)));
  return t.map(A=>geo.rays.map(ru=>geo.rays.map(rv=>5-ru.reduce((s,j)=>s+rv.reduce((a,k)=>a+A[j][k],0),0))));
 }
 function two(cols){
  for(let i=0;i<cols.length;i++)if(cols[i].every(v=>v>=0))return [[i,1]];
  for(let i=0;i<cols.length;i++)for(let j=i+1;j<cols.length;j++){
   const U=cols[i],V=cols[j];let low=-1,ld=0,high=1,hd=0,ok=true;
   for(let t=0;t<U.length;t++){
    const m=U[t]-V[t],b=V[t];
    if(!m && b<0){ok=false;break}
    if(m>0 && (-b)*ld>low*m){low=-b;ld=m}
    if(m<0 && b*hd<high*(-m)){high=b;hd=-m}
   }
   if(!ok||low*hd>high*ld)continue;
   const [num,den]=ld?[low,ld]:hd?[high,hd]:[0,1];
   if(U.every((v,k)=>num*v+(den-num)*V[k]>=0))return [[i,num],[j,den-num]].filter(p=>p[1]!==0);
  }return null;
 }
 return {initialize,two,cols:(Q,c)=>Q.map(h=>cases[c].map(([u,v])=>h[u][v]))};
}function tripleMix(C){
 for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<6;k++){
  const a=C[i].map((v,t)=>v-C[k][t]),b=C[j].map((v,t)=>v-C[k][t]),c=C[k].map(x=>-x);
  const rows=a.length;a.push(1,-1,0,0);b.push(0,0,1,-1);c.push(-150,-150,-150,-150);
  for(let s=0;s<a.length;s++)for(let t=s+1;t<a.length;t++){
   let den=a[s]*b[t]-a[t]*b[s];if(!den)continue;
   let x=c[s]*b[t]-c[t]*b[s],y=a[s]*c[t]-a[t]*c[s];
   if(den<0){den=-den;x=-x;y=-y}
   let ok=true;for(let h=0;h<rows;h++)if(x*a[h]+y*b[h]<c[h]*den){ok=false;break}
   if(ok)return [[i,x],[j,y],[k,den-x-y]].filter(v=>v[1]!==0);
  }
 }
 return null;
}function smallerSix(){
 const geo=independentCells(), W=setupWords(6), QH=stationary6();
 const i2=Array.from({length:6},(_,i)=>Array.from({length:6-i},(_,j)=>[i,i+j])).flat();
 const i3=[];for(let i=0;i<6;i++)for(let j=i;j<6;j++)for(let k=j;k<6;k++)i3.push([i,j,k]);
 const basis=geo.rays.map(s=>Array.from({length:6},(_,i)=>s.includes(i)?1:0));
 const roots=geo.cells.map(ids=>ids.map(i=>basis[i]));
 const GCD=(a,b)=>b?GCD(b,a%b):Math.abs(a);
 function prep(mask){
  const bits=W.words.map((_,i)=>Math.floor(mask/2**i)%2);
  const A=Array.from({length:6},(_,a)=>Array.from({length:6},(_,b)=>Array.from({length:6},(_,c)=>bits[W.get(a,b,c)]??0)));
  const bcache=new Map(),ccache=new Map(),solcache=new Map();
  const id=v=>{if(!v.key)v.key=v.join(',');return v.key};
  function obs(u,v){
   const ku=id(u),kv=id(v),key=ku<kv?ku+'|'+kv:kv+'|'+ku;let row=bcache.get(key);if(row)return row;
   const su=u.reduce((s,x)=>s+x,0),sv=v.reduce((s,x)=>s+x,0);
   row=A.map(h=>{let s=0;for(let j=0;j<6;j++)if(u[j])for(let k=0;k<6;k++)s+=u[j]*v[k]*h[j][k];
    return 5*su*sv-9*s});
   bcache.set(key,row);return row;
  }
  function cube(u,v,w){
   const z=obs(u,v);return z.reduce((s,x,i)=>s+x*w[i],0);
  }
  function leaf(V){
   const key=V.map(id).sort().join('|');if(solcache.has(key))return solcache.get(key);
   const result=()=>{
    if(i3.every(([a,b,c])=>cube(V[a],V[b],V[c])>=0))return ['C'];
    const B=i2.map(([a,b])=>obs(V[a],V[b]));
    const cols=Array.from({length:6},(_,i)=>B.map(z=>z[i]));const q=QH.two(cols)??tripleMix(cols);
    if(q){const sum=q.reduce((s,z)=>s+z[1],0);
     if(sum>0&&Number.isSafeInteger(sum)&&q.every(z=>Number.isSafeInteger(z[1]))&&
       B.every(b=>q.reduce((s,[i,x])=>s+BigInt(x)*BigInt(b[i]),0n)>=0n))return ['M',q];
    }
    return false;
   };const ret=result();solcache.set(key,ret);return ret;
  }
  function branch(V,p,q){let w=V[p].map((x,k)=>x+V[q][k]);const g=w.reduce(GCD,0);w=w.map(x=>x/g);
    const a=[...V],b=[...V];a[p]=w;b[q]=w;return[a,b]}
  function solve(V,depth,res){
   const r=leaf(V);if(r)return r;if(!depth||++res.c>res.max)return false;
   const options=[];
   for(let p=0;p<6;p++)for(let q=p+1;q<6;q++){
    const [a,b]=branch(V,p,q),fa=leaf(a),fb=leaf(b);
    if(fa&&fb)return ['S',p,q,fa,fb];
    const norm=v=>v.reduce((s,x)=>s+x),pa=norm(V[p]),qa=norm(V[q]);const dist=V[p].reduce((s,x,i)=>s+(x/pa-V[q][i]/qa)**2,0);
    options.push({p,q,a,b,fa,fb,cost:(fa||fb?2:0)+dist});
   }
   options.sort((a,b)=>b.cost-a.cost);
   for(const o of options.slice(0,res.width)){const a=o.fa||solve(o.a,depth-1,res);if(!a)continue;
    const b=o.fb||solve(o.b,depth-1,res);if(b)return ['S',o.p,o.q,a,b];if(res.c>res.max)break;}
   return false;
  }
  return (id,depth,limit,width)=>solve(roots[id],depth,{c:0,max:limit,width});
 }
 return prep;
}
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
const [root,begin,output]=process.argv.slice(2);
const start=Number(begin);
if(!Number.isInteger(start)||start<0||start>=41138||start%2048!==0)throw Error('Choose a 2048-row packet boundary');
const tsv=fs.readFileSync(path.join(root,'six-colour-maximal-representatives.tsv'));
if(createHash('sha256').update(tsv).digest('hex')!=='13fc337400495453a09b9f89a95a900b6243f9bce33ed43cd9f1a12a83f17f20')throw Error('Invalid input census');
const rows=tsv.toString().trim().split('\n').slice(1).map(l=>l.split('\t').map(Number));
const first=JSON.parse(fs.readFileSync(path.join(root,'first-pass.json'))),stop=Math.min(rows.length,start+2048);
const reduced=reductions6(rows.slice(start,stop)),chord=localCompression(),mom=stationary6(),split=smallerSix(),out=[];
for(const part of first.parts.filter(p=>p.start>=start&&p.start<stop)){
 const name=String(part.start).padStart(5,'0')+'.bin',data=fs.readFileSync(path.join(root,'cones',name));
 const gh=createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');
 if(gh!==part.sha)throw Error('Invalid primary witness');
 let pos=0;
 function skip(){
  const byte=data[pos++];if(!Number.isInteger(byte))throw Error('Truncated branch');
  if(byte===0)return;
  if(byte===255)throw Error('Unresolved marker inside tree');
  skip();skip();
 }
 for(let r=part.start;r<part.end;r++){let A,Q,solve;
  for(let c=0;c<66;c++){
   if(data[pos]!==255){skip();continue}pos++;
   const [mask,,kind,p,q,img]=reduced[r-start];let cert;
   if(kind==='quotient')cert=['Q',p,q,img];
   else if(kind==='convex')cert=['A',p,q];
   else{
    A??=chord.weights(mask);const L=chord.find(A,c,2);
    if(L)cert=['L',L];
    else {
     Q??=mom.initialize(mask);const cols=mom.cols(Q,c),M=mom.two(cols)??tripleMix(cols);
     if(M)cert=['M',M];
     else{
      solve??=split(mask);cert=solve(c,3,24,2)||solve(c,6,160,4);
      if(!cert)throw Error('Failed to close row '+r+' cell '+c);
     }
    }
   }
   out.push([r,c,cert]);
  }
 }
 if(pos!==data.length)throw Error('Trailing bytes');
}
fs.writeFileSync(output,JSON.stringify(out));
