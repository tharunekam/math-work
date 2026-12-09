'use strict';
const {matrix}=require('./seven-core-transversal-index.cjs');
const seq=n=>Array.from({length:n},(_,i)=>i),encode=a=>a.reduce((s,v)=>s*6+v,0);
function perms(k){const res=[];function rec(v,left){if(!left.length){res.push(v);return;}for(const x of left)rec([...v,x],left.filter(i=>i!==x));}rec([],seq(k));return res;}
const p4=perms(4),p3=perms(3);
function backgroundBookThree(words){
 const output=new Map();
 for(const w of words){const A=matrix(w,7),q=Math.max(...w)+1;for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++){
  const R=[a,b,c],U=seq(7).filter(i=>!R.includes(i)),spots=[];let best=Infinity;
  for(const p of p4){const S=p.map(j=>U[j]),map=Array(q).fill(-1),base=[];let next=0;
   for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const k=A[S[i]][S[j]];if(map[k]<0)map[k]=next++;base.push(map[k]);}const h=encode(base);if(h>best)continue;
   if(h<best){best=h;spots.length=0;}spots.push({S,map,next,base});}
  let db=output.get(best);if(!db){db={base:spots[0].base,rows:new Map()};output.set(best,db);}
  for(const {S,map,next} of spots){
   function assign(m,available){const k=m.findIndex(x=>x<0);if(k>=0){for(const v of available){m[k]=v;assign(m,available.filter(x=>x!==v));m[k]=-1;}return;}
    const radial=R.map(j=>encode(S.map(i=>m[A[i][j]])));
    for(const [i,j,k]of p3){const t=[radial[i],radial[j],radial[k],m[A[R[i]][R[j]]],m[A[R[i]][R[k]]],m[A[R[j]][R[k]]]],tag=t.join(',');db.rows.set(tag,t);}
   }assign(map.slice(),seq(6).slice(next));
  }
 }}
 return [...output.values()].map(o=>({base:o.base,rows:[...o.rows.values()]})).sort((a,b)=>encode(a.base)-encode(b.base));
}
function backgroundBookTwo(words){const data=new Map(),p5=perms(5);for(const w of words){const A=matrix(w,7),q=1+Math.max(...w);for(let a=0;a<7;a++)for(let b=a+1;b<7;b++){
 const U=seq(7).filter(i=>i!==a&&i!==b),spots=[];let best=Infinity;for(const p of p5){const S=p.map(i=>U[i]),map=Array(q).fill(-1),base=[];let k=0;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const h=A[S[i]][S[j]];if(map[h]<0)map[h]=k++;base.push(map[h]);}const tag=encode(base);if(tag>best)continue;if(tag<best){best=tag;spots.length=0;}spots.push({S,map,base,k});}
 let db=data.get(best);if(!db){db={base:spots[0].base,rows:new Map()};data.set(best,db);}for(const {S,map,k} of spots){function rec(m,avail){const v=m.findIndex(x=>x<0);if(v>=0){for(const t of avail){m[v]=t;rec(m,avail.filter(z=>z!==t));m[v]=-1;}return;}const u=encode(S.map(i=>m[A[i][a]])),v1=encode(S.map(i=>m[A[i][b]])),h=m[A[a][b]];for(const row of [[u,v1,h],[v1,u,h]])db.rows.set(row.join(','),row);}
 rec(map.slice(),seq(6).slice(k));}
 }}return [...data.values()].map(x=>({base:x.base,rows:[...x.rows.values()]})).sort((a,b)=>encode(a.base)-encode(b.base));}
function backgroundBook(words,count=4){if(count===4)return backgroundBookThree(words);if(count===5)return backgroundBookTwo(words);throw Error('expected four or five background points');}
module.exports={backgroundBook};
