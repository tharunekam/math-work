'use strict';
const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const scale=(a,n)=>trim(a.map(x=>x*BigInt(n)));
const sub=(a,b)=>add(a,scale(b,-1));
const times=(a,b)=>{if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)};
const ig=(a,b)=>b?ig(b,a%b):a<0n?-a:a, content=a=>a.reduce(ig,0n)*(a.at(-1)<0n?-1n:1n);
const prim=a=>{if(!a.length)return [];const d=content(a);return a.map(x=>x/d)};
const key=a=>a.join(','),shift=(a,n)=>a.length?Array(n).fill(0n).concat(a):[],norm=(a,b)=>add(add(times(a,a),times(a,b)),times(b,b));
function divide(a,b){if(!b.length)throw Error('zero polynomial divisor');let z=[];while(a.length>=b.length){const h=a.length-b.length,k=a.at(-1)/b.at(-1);if(k*b.at(-1)!==a.at(-1))throw Error('nonintegral polynomial quotient');z=add(z,shift([k],h));a=sub(a,shift(scale(b,k),h));}if(a.length)throw Error('inexact polynomial division');return z}
/* Compute u,v,m with u*a+v*b=m*g. Each pseudo-remainder step acts
   on its polynomial and both representations by the same integer operations. */
function relation(a,b){
 const unit=[1n],zero=[];let A=[a,unit,zero],B=[b,zero,unit];
 while(B[0].length){
  while(A[0].length>=B[0].length){
   const h=A[0].length-B[0].length,k=A[0].at(-1),v=B[0].at(-1);
   A=A.map((p,i)=>sub(scale(p,v),shift(scale(B[i],k),h)));
   const d=A.flat().reduce(ig,0n);if(d>1n)A=A.map(p=>p.map(t=>t/d));
  }[A,B]=[B,A];
 }
 const g=prim(A[0]),m=content(A[0]);if(key(add(times(a,A[1]),times(b,A[2])))!==key(scale(g,m)))throw Error('invalid Bezout witness');
 return {g,m,u:A[1],v:A[2]};
}
const gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const h=a.length-b.length;a=prim(sub(scale(a,b.at(-1)),shift(scale(b,a.at(-1)),h)));}[a,b]=[b,a];}return a};
const derivative=a=>a.slice(1).map((v,i)=>v*BigInt(i+1));
function generate(F,C,visit=()=>{}){
 const q=C.Q.map(BigInt),K=C.K.map(a=>a.map(BigInt)),P=C.P.map(p=>p.map(a=>a.map(BigInt)));
 const bad=[q,...K];for(let i=0;i<5;i++)for(let j=0;j<i;j++)bad.push(sub(K[i],K[j]));
 if(bad.some(v=>!v.length))throw Error('degenerate family palette');
 const pool=[[]],index=new Map([['',0]]),intern=a=>{const k=key(a);if(!index.has(k)){index.set(k,pool.length);pool.push(a);}return index.get(k)};
 const badIds=bad.map(intern),cleanCache=new Map(),gcdCache=new Map(),simplifications=[],bezouts=[];
 const stats={anchors:0,calls:0,prefixes:0,blocked:0,leaves:0,rawDegrees:0};
 function clean(raw){
  const rawId=intern(raw);if(cleanCache.has(rawId))return cleanCache.get(rawId);
  if(!raw.length){cleanCache.set(rawId,0);return 0;}
  const old=content(raw);let f=prim(raw),removals=[],radical=[];
  for(let j=0;j<bad.length;j++){
   if(f.length<=1)break;
   const bv=bad[j];for(;;){const factor=gcd(f,bv);if(factor.length<=1)break;
    const proof=[intern(factor),j,intern(divide(bv,factor))];removals.push(proof);f=divide(f,factor);}
  }
  const sf=f.length<=1?f:divide(f,gcd(f,derivative(f)));
  while(f.length>1){const factor=gcd(f,sf);if(factor.length<=1)throw Error('radical cover failed');radical.push([intern(factor),intern(divide(sf,factor))]);f=divide(f,factor);}
  if(f.length!==1||f[0]!==1n)throw Error('primitive content mismatch');
  const out=intern(sf);simplifications.push({raw:rawId,scale:String(old),removals,radical,out});
  cleanCache.set(rawId,out);stats.rawDegrees=Math.max(stats.rawDegrees,raw.length-1);return out;
 }
 const one=intern([1n]);
 function meet(p,h){
  if(p===0||p===h)return h;if(h===0)return p;if(h===one||p===one)return one;
  const a=Math.min(p,h),b=Math.max(p,h),ky=a+','+b;
  if(gcdCache.has(ky))return gcdCache.get(ky);
  const {g,m,u,v}=relation(pool[a],pool[b]),id=intern(g);
  bezouts.push({a,b,out:id,scale:String(m),u:intern(u),v:intern(v)});gcdCache.set(ky,id);return id;
 }
 const W=Array.from({length:7},()=>Array(7).fill(-1));let wi=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)W[i][j]=W[j][i]=+F.word[wi++];
 const [o,e,c]=F.triangle,other=[0,1,2,3,4,5,6].filter(n=>!F.triangle.includes(n)),L=h=>h===5?[[],[1n]]:[K[h],[]];
 const X=(q,a,b,c)=>add(sub(add(q,a),scale(b,2)),c),Y=(q,a,b,c)=>sub(add(add(q,a),b),scale(c,2)),q9=scale(q,9),stars=[];
 for(let i=0;i<6;i++)for(let j=0;j<6;j++)for(let k=0;k<6;k++){
  if(i===5&&j===5&&k===5)continue;stats.anchors++;
  const u=L(i),v=L(j),w=L(k),x=[X(q,u[0],v[0],w[0]),X([],u[1],v[1],w[1])],y=[Y(q,u[0],v[0],w[0]),Y([],u[1],v[1],w[1])];
  const c0=sub(norm(x[0],y[0]),times(q9,u[0])),c2=norm(x[1],y[1]),
    c1=sub(add(add(times(scale(x[0],2),x[1]),times(x[0],y[1])),add(times(y[0],x[1]),times(scale(y[0],2),y[1]))),times(q9,u[1]));
  const first=!c1.length&&!c2.length?clean(c0):0;
  const tri=36*i+6*j+k;
  visit({tri,initial:intern(!c1.length&&!c2.length?c0:[]),out:first});
  if(first===one){stats.blocked++;continue;}
  const rows=other.map(n=>{const px=P[n][0],py=P[n][1],dx=add(scale(px,2),py),dy=add(px,scale(py,2));
    return Array.from({length:6},(_,h)=>{const r=L(h),B=sub(times(q9,sub(add(K[W[o][n]],u[0]),r[0])),add(times(x[0],dx),times(y[0],dy))),
      A=sub(times(q9,sub(u[1],r[1])),add(times(x[1],dx),times(y[1],dy)));
     const raw=A.length?add(sub(times(c0,times(A,A)),times(c1,times(A,B))),times(c2,times(B,B))):B;
     return {a:A,b:B,raw};});});
  const word=Array(7).fill(-1);word[o]=i;word[e]=j;word[c]=k;
  function dfs(level,lines,p,prefix){
   if(level===4){stars.push({word:word.join(''),p:p===0?null:pool[p].map(String)});stats.leaves++;return;}
   stats.prefixes++;
   for(let h=0;h<6;h++){
    stats.calls++;const l=rows[level][h],raws=[l.raw],path=[];
    for(const past of lines)raws.push(sub(times(l.a,past.b),times(past.a,l.b)));
    let g=p;for(const raw of raws){const normalized=clean(raw);const next=meet(g,normalized);path.push([intern(raw),normalized,next]);g=next;if(g===one)break;}
    visit({tri,prefix,level,h,start:p,path,out:g});
    if(g===one){stats.blocked++;continue;}word[other[level]]=h;dfs(level+1,[...lines,l],g,6*prefix+h);
   }
  }dfs(0,[],first,0);
 }
 return {idx:F.idx,badIds,pool:pool.map(a=>a.map(String)),simplifications,bezouts,stats,stars};
}
module.exports={generate,relation,add,sub,scale,times,key};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
  fspec=read('seven-five-family-conics.json'),charts=read('seven-five-conic-stars.json'),expected=read('complete-conic-spoke-coverage.json');
 const args=process.argv.slice(2),only=args.find(a=>/^\d+$/.test(a)),all=[];
 for(const f of fspec.filter(f=>!only||f.idx===Number(only))){
  const c=charts.find(z=>z.idx===f.idx&&!z.vertical),packet=generate(f,c);
  const bank=expected.find(e=>e.idx===f.idx),historical=new Map(c.stars.map(e=>[e.word,e.p]));
  if(packet.stars.length!==bank.complete||new Set(packet.stars.map(e=>e.word)).size!==bank.complete)throw Error("physical star count");
  for(const w of packet.stars)if(!historical.has(w.word)||JSON.stringify(historical.get(w.word))!==JSON.stringify(w.p))throw Error("leaf parameter mismatch");
  all.push({idx:f.idx,...packet.stats,pool:packet.pool.length,simplifications:packet.simplifications.length,bezouts:packet.bezouts.length,bytes:JSON.stringify(packet).length});
  if(args.includes('--full'))console.log(JSON.stringify(packet));
 }
 if(!args.includes('--full'))console.log(JSON.stringify(all));
}
