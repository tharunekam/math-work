// Independent exact replay: actual chart points generate collinearity clauses.
const assert=(v,m)=>{if(!v)throw Error(m)};
const P=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]), mod=x=>(x%3+3)%3;
const add=(a,b)=>3*mod(P[a][0]+P[b][0])+mod(P[a][1]+P[b][1]);
const sm=(a,k)=>3*mod(k*P[a][0])+mod(k*P[a][1]);
const mul=(a,b)=>3*mod(P[a][0]*P[b][0]-P[a][1]*P[b][1])+mod(P[a][0]*P[b][1]+P[a][1]*P[b][0]);
const sq=P.map((_,i)=>mul(i,i)), pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
const pts=[];for(let c=0;c<9;c++)for(let d=0;d<3;d++)for(let u=0;u<9;u++)pts.push({h:add(c,sm(sq[u],-1)),d,u,label:9*d+c});
const bad=new Set(),inf=new Map();
for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){
 const a=pts[i],b=pts[j],h=sm(add(a.h,b.h),-1),d=mod(-a.d-b.d),u=sm(add(a.u,b.u),-1);
 const z=9*d+add(h,sq[u]), mask=(1<<a.label)|(1<<b.label)|(1<<z);bad.add(mask);
 if(a.u!==b.u)continue;
 const dh=add(a.h,sm(b.h,-1)),dr=mod(a.d-b.d), pair=(1<<a.label)|(1<<b.label);
 const q=dr===0?(P[dh][0]===0?9:P[dh][1]===0?10:11):sm(dh,dr); // infinity slopes 0..8, axes 9 and 10
 inf.set(pair,(inf.get(pair)||0)|(1<<q));
}
assert([...bad].every(x=>pop(x)>=2),'unexpected singleton');
const caps=[];
for(let a=0;a<27;a++)for(let b=a+1;b<27;b++)for(let c=b+1;c<27;c++)for(let d=c+1;d<27;d++){
 const v=[a,b,c,d],mask=v.reduce((m,j)=>m|(1<<j),0);let slopes=0,ok=true;
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const m=(1<<v[i])|(1<<v[j]);if(bad.has(m))ok=false;slopes|=inf.get(m)||0;
  for(let k=j+1;k<4;k++)if(bad.has(m|(1<<v[k])))ok=false;
 }
 if(ok&&!(slopes&((1<<9)|(1<<10))))caps.push([mask,slopes]);
}
const patterns=[new Map(),new Map()];
function addR(R,rep,D){
 for(const [S,slopes] of caps){
  if(pop(S&R)!==3||D>=0&&(slopes>>D&1))continue;
  if(rep>=0&&(!(S>>rep&1)||pop((S&R)>>(9*Math.floor(rep/9))&511)!==1))continue;
  patterns[rep>=0?1:0].set([R,S,rep].join(','),[R,S,rep]);
 }
}
for(let z=1;z<9;z++)for(let B=0;B<9;B++)for(let D=0;D<9;D++){
 let R=0;for(let j=0;j<3;j++)for(let d=0;d<3;d++){
  const u=sm(z,j),h=add(sm(B,j),sm(D,d));R|=1<<(9*d+add(h,sq[u]));
 }
 if(pop(R)===9)addR(R,-1,D);
}
for(let a=0;a<9;a++)for(let b=0;b<9;b++)for(let ell=1;ell<9;ell++){
 let R0=0,rep=-1;for(let u=0;u<9;u++){
  const [x,y]=P[u],h=add(sm(a,x),sm(b,y)),d=mod(P[ell][0]*x+P[ell][1]*y),j=9*d+add(h,sq[u]);
  if(R0>>j&1){assert(rep<0,'multiple repeats');rep=j}R0|=1<<j;
 }
 assert(pop(R0)===8&&rep>=0,'bad rank-one graph');
 let R=0;for(let j=0;j<27;j++)if(R0>>j&1)R|=1<<(9*Math.floor(j/9)+add(j%9,sm(rep%9,-1)));
 addR(R,9*Math.floor(rep/9),-1);
}
assert(patterns[0].size===5184&&patterns[1].size===2808,'pattern count '+patterns.map(x=>x.size));
// Enumerate line subsets, reject nonshort collisions, and store minimum weight.
const line=Array.from({length:6},(_,j)=>P.reduce((m,p,i)=>(j<3?p[1]===j:p[0]===j-3)?m|(1<<i):m,0));
const cache=new Map();
function cell(r,s,rep){
 const key=[r,s,rep].join(',');if(cache.has(key))return cache.get(key);
 const C=new Map();
 for(let mask=0;mask<64;mask++){
  let a=0,b=0,ma=0,mb=0,used=r&~s,w=0,ok=true;
  const degree=P.map((_,i)=>Number(Boolean(r>>i&1))+Number(rep===i));
  for(let j=0;j<6;j++)if(mask>>j&1){
   if(line[j]&~s&used){ok=false;break}used|=line[j]&~s;
   if(j<3){a++;ma+=Number(Boolean(line[j]&s))}else{b++;mb+=Number(Boolean(line[j]&s))}
   for(let i=0;i<9;i++)if(line[j]>>i&1)degree[i]++;
  }
  if(!ok||a&&b&&(a!==1||b!==1))continue;
  for(let i=0;i<9;i++)if(s>>i&1)w+=Math.floor((degree[i]+1)/3);
  const k=[a,b,ma,mb].join(',');if(!C.has(k)||C.get(k)>w)C.set(k,w);
 }
 const out=[...C].map(([k,w])=>[k,w,Number(Boolean(s))]);cache.set(key,out);return out;
}
const indices=patterns.map((M,k)=>{
 const I=new Map(), sigs=new Set();
 for(const [R,S,rep] of M.values()){
  const C=Array.from({length:3},(_,d)=>cell(R>>(9*d)&511,S>>(9*d)&511,rep>=0&&Math.floor(rep/9)===d?rep%9:-1));
  const sk=C.map(a=>a.map(x=>x.join(':')).sort().join(';')).join('|');if(sigs.has(sk))continue;sigs.add(sk);
  for(const a of C[0])for(const b of C[1])for(const c of C[2]){
   const key=[a[0],b[0],c[0]].join('|'), v=[a[1],b[1],c[1],a[2],b[2],c[2]].join(',');
   if(!I.has(key))I.set(key,new Set());I.get(key).add(v);
  }
 }
 assert(sigs.size===[36,54][k]&&I.size===[294,857][k], 'signature mismatch '+sigs.size+' '+I.size);
 return new Map([...I].map(([key,vs])=>[key,[...vs].map(v=>v.split(',').map(Number))]));
});
const V=P.map(([x,y])=>[x,y,mod(x+y),mod(x-y)]),subsets=[];
for(let mask=0;mask<512;mask++)if(pop(mask)===4)subsets.push(V.filter((_,j)=>mask>>j&1));
let count=0,hist={},types={};
for(let major=0;major<2;major++)for(let s=0;s<27;s++)for(let F=0;F<2;F++)for(const K of subsets){
 const n=Array(12).fill(0);n[3*major+s%3]++;n[3*major+Math.floor(s/3)%3]++;n[3*(1-major)+Math.floor(s/9)]++;
 const cells=K.map(p=>p.map((d,t)=>3*t+d));
 const f=n.map((v,i)=>v+cells.filter(row=>row.includes(i)).length-1+Number(Math.floor(i/3)===F));
 if(f.some(v=>v<0)||cells.some(row=>row.reduce((a,i)=>a+n[i],0)===3))continue;
 for(let color=0;color<15;color++){
  const a=n.slice(),b=Array(12).fill(0);cells.forEach((row,k)=>row.forEach(i=>(color>>k&1?a:b)[i]++));
  if(a.some((v,i)=>v>3||b[i]>3||(v*b[i]>0&&v+b[i]!==2)))continue;
  const mixed=a.map((v,i)=>v*b[i]>0);if(mixed.some((v,i)=>v&&!f[i]))continue;
  let type=0;
  for(let mask=0;mask<256;mask++){
   const omit=Array.from({length:4},(_,k)=>mask>>(2*k)&3);if(cells.some((row,k)=>mixed[row[omit[k]]]))continue;
   const ma=n.slice(),mb=Array(12).fill(0);cells.forEach((row,k)=>row.forEach((i,t)=>{if(t!==omit[k])(color>>k&1?ma:mb)[i]++}));
   const lo=ma.map((v,i)=>mixed[i]?1:Math.max(v+mb[i],Number(f[i]>0)));
   const hi=ma.map((v,i)=>Math.min(i<6?2:1,mixed[i]?3:v+mb[i]+3-a[i]-b[i]));
   if(lo.some((v,i)=>v>hi[i])||[4,4,2,2].some((sz,t)=>lo.slice(3*t,3*t+3).reduce((x,y)=>x+y)>sz||hi.slice(3*t,3*t+3).reduce((x,y)=>x+y)<sz))continue;
   const key=[0,1,2].map(d=>{let i=3*F+d;return [a[i],b[i],ma[i],mb[i]].join(',')}).join('|'), w=f.slice(3*F,3*F+3);
   for(let k=0;k<2;k++)if(!(type>>k&1)&&(indices[k].get(key)||[]).some(v=>w.every((x,d)=>v[d]<=x&&(x===0||v[d+3]))))type|=1<<k;
   if(type===3)break;
  }
  if(type){count++;const k=F+','+pop(color);hist[k]=(hist[k]||0)+1;types[type]=(types[type]||0)+1;}
 }
}
assert(count===36&&hist['0,2']===18&&hist['1,2']===18&&types[2]===36,'result mismatch');
console.log(JSON.stringify({patterns:patterns.map(x=>x.size),indices:indices.map(x=>x.size),count,hist,types}));
