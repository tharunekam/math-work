'use strict';
const faces=n=>{const E=n*(1<<(n-1)),idx=(x,i)=>i*(1<<(n-1))+(x&((1<<i)-1))+((x>>(i+1))<<i),pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
 const fs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<(1<<n);x++)if(!((x>>i)&1)&&!((x>>j)&1)){
 const e=[idx(x,i),idx(x^(1<<j),i),idx(x,j),idx(x^(1<<i),j)];const p=[pop(x)&1,1^(pop(x)&1),pop(x)&1,1^(pop(x)&1)];
 fs.push({i,j,x,e,p,mask:e.reduce((v,k)=>v|(1<<k),0)});
 }return {E,fs,pop};};
const g=faces(3),cnt=3**g.E,pw=Array.from({length:g.E},(_,i)=>3**i),tri=Array(1<<g.E).fill(0);
for(let k=1;k<tri.length;k++){const i=31-Math.clz32(k&-k);tri[k]=tri[k^(1<<i)]+pw[i];}
const covered=[],allTwo=[],free=[];
for(let h=0;h<tri.length;h++){const sizes=g.fs.map(f=>g.pop(f.mask&h));
 if(!sizes.includes(4))free.push(h);if(sizes.every(t=>t>0&&t<4))covered.push(h);
 if(sizes.every(t=>t===2))allTwo.push(h);}
const good=new Uint8Array(cnt),possible=new Uint8Array(cnt);for(const two of [[free,possible],[covered,good]]){const [c,b]=two;for(let i=0;i<c.length;i++)for(let j=0;j<=i;j++)b[tri[c[i]]+tri[c[j]]]=1;}
const out={total:cnt,covered:covered.length,allTwo:allTwo.length,squareFree:free.length,between:0,betweenButImpossible:0,fromFree:0,fromFreeImpossible:0,strict:0,strictImpossible:0,threshold:0,thresholdAny:0,exactTwo:0,profileExamples:{}};

const ixE=(x,i)=>4*i+(x&((1<<i)-1))+((x>>(i+1))<<i);
const localData=Array.from({length:8},(_,x)=>({
  center:[0,1,2].map(i=>ixE(x,i)),
  far:[[0,1],[0,2],[1,2]].map(([i,j])=>[i,j,ixE(x^(1<<j),i),ixE(x^(1<<i),j)])
}));
function localOK(c,x){
 const data=localData[x];
 for(let a=0;a<8;a++){
   const S=data.center.map((e,i)=>c[e]===0?0:c[e]===2?3:(1<<((a>>i)&1)));
   if(data.far.every(([i,j,e,f])=>{
     const d=c[e]+c[f], s=g.pop(S[i]&S[j]);
     return s<=Math.min(4-d,d-2+c[data.center[i]]+c[data.center[j]]);
   }))return true;
 }return false;
}
out.localEverywhere=0;out.localButNoChildren=0;out.fromFreeLocalButNoChildren=0;
for(let code=0;code<cnt;code++){
 let z=code,c=Array(g.E);for(let i=0;i<g.E;i++){c[i]=z%3;z=Math.floor(z/3);}
 const stats=g.fs.map(f=>{const v=f.e.map(e=>c[e]),L=v.reduce((u,w)=>u+w,0);return {v,L};});
 if(stats.some(s=>s.L<2||s.L>6))continue;
 const loc=localData.every((_,x)=>localOK(c,x));if(good[code]&&!loc)throw Error('local necessity');if(loc)out.localEverywhere++;if(loc&&!good[code]){out.localButNoChildren++;if(possible[code])out.fromFreeLocalButNoChildren++;out.profileExamples.localMiss??={code,c,loads:stats.map(s=>s.L)};}out.between++;if(!good[code])out.betweenButImpossible++;if(possible[code])out.fromFree++;
 if(possible[code]&&!good[code]){out.fromFreeImpossible++;out.profileExamples.unrealizable??={code,c,loads:stats.map(s=>s.L)};}
 if(stats.every(s=>s.L>2&&s.L<6)){out.strict++;if(!good[code])out.strictImpossible++;}
 if(stats.every(s=>s.L===4)){out.exactTwo++;if(!good[code])throw Error('middle');}
 const chk=mask=>stats.every((s,k)=>{const is=g.fs[k].e.map(e=>((mask>>e)&1));const h=[[],[]];s.v.forEach((v,m)=>h[is[m]].push(v));
 const R=Math.abs(h[0][0]-h[0][1])+Math.abs(h[1][0]-h[1][1]);
 return Math.abs(s.L-4)<=R;});
 const p=g.fs.reduce((r,f)=>r|f.e.reduce((a,e,k)=>a|(f.p[k]<<e),0),0);
 if(chk(p)){out.threshold++;if(!good[code])throw Error('fixed');}
 if(allTwo.some(chk)){out.thresholdAny++;if(!good[code])throw Error('all allowable');}
}

function obstruction(c){const cons=[];for(const f of g.fs){
const v=f.e.map(i=>c[i]);if(!v.includes(0)||!v.includes(2)){
 const h=f.e.filter(e=>c[e]===1);if(h.length)cons.push(h);
}}
return cons;}
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const ix=(x,i)=>i*4+(x&((1<<i)-1))+((x>>(i+1))<<i);
const inv=Array.from({length:8},(_,v)=>perms.map(sig=>Array.from({length:12},(_,e)=>{
 const i=e>>2,z=e&3,x=(z&((1<<i)-1))+((z>>i)<<(i+1));
 const y=[0,1,2].reduce((t,h)=>t|(((x>>h)&1)<<sig[h]),0)^v;
 return ix(y,sig[i]);}))).flat();
const ex={all:0,between:0,impossible:0,balanced:0,half:0,saturated:0};const counts=new Set();
for(const a of free)for(const m of inv){const b=m.reduce((u,e,i)=>u|(((a>>i)&1)<<e),0),code=tri[a]+tri[b];
 ex.all++;if(!g.fs.every(f=>{const s=g.pop(f.mask&a)+g.pop(f.mask&b);return s>=2&&s<=6;}))continue;
 ex.between++;if(!good[code]){
   ex.impossible++;counts.add(code);
   const sat=Array.from({length:12},(_,i)=>i).every(i=>((a>>i)&1)||g.fs.some(f=>(f.mask&(1<<i))&&g.pop(f.mask&a)===3));
   const h=g.pop(a)===6,bal=[0,1,2].every(i=>g.pop((a>>(i*4))&15)===2);
   ex.half+=Number(h);ex.balanced+=Number(bal);ex.saturated+=Number(sat);
   const C=pw.map(t=>Math.floor(code/t)%3);
   const k=bal?'balanced':h?'half':sat?'saturated':'arbitrary';
   ex[k+'Example']??={a,b,code,C,cons:obstruction(C)};
 }}
ex.distinct=counts.size;out.actualIsometries=ex;

const bad=[2,1,1,1,2,1,0,0,2,1,0,0],wantBad=bad.reduce((z,c,i)=>z+c*pw[i],0);
let first=null,other=null;
for(const a of free)for(const b of free)if(!first&&tri[a]+tri[b]===wantBad)first=[a,b];
for(const a of covered)for(const b of covered)if(!other&&[3,5,5].every((c,i)=>g.pop((a>>(4*i))&15)+g.pop((b>>(4*i))&15)===c))other=[a,b];
if(!first||!other)throw Error('small inputs');
out.smallSource={bad:first,good:other};
function checkSmall(){
 const n=5,D=faces(n),all=(1<<n)-1,bit=(a,i)=>(a>>i)&1,P=(x,i)=>g.pop(x&~(1<<i))&1;
 const H=(x,i)=>i>=3?P(x,i):bit(((x&16)?other:first)[(x>>3)&1],ix(x&7,i));
 const c=(x,i)=>H(x,i)+H(x^8,i);
 let red=Array(n).fill(0),counts=0,stars=0,full=0,min=99,max=0;
 for(let x=0;x<32;x++){
  for(let i=0;i<n;i++)if(!bit(x,i)){
   red[i]+=H(x,i);for(let j=i+1;j<n;j++)if(!bit(x,j)){
    const v=H(x,i)+H(x,j)+H(x^(1<<i),j)+H(x^(1<<j),i);
    const L=c(x,i)+c(x,j)+c(x^(1<<i),j)+c(x^(1<<j),i);
    if(v===4)full++;min=Math.min(L,min);max=Math.max(max,L);counts++;
   }
  }
  let ok=false;for(let z=0;z<32;z++){
   const S=Array.from({length:n},(_,i)=>[0,1<<bit(z,i),3][c(x,i)]);
   const yes=S.every((s,i)=>S.every((t,j)=>{if(i>=j)return true;
    const d=c(x^(1<<j),i)+c(x^(1<<i),j);return g.pop(s&t)<=Math.min(4-d,d-2+g.pop(s)+g.pop(t));}));
   if(yes){ok=true;break;}
  }
  if(!ok)throw Error('global small star');stars++;
 }
 if(full||red.some(x=>x!==8)||min<2||max>6)throw Error('actual small');
 return {rows:red,faces:counts,starSolutions:stars,full,min,max};
}
out.smallSource.actual=checkSmall();

function rare(h){
 const m=8,n=m+5+h,N=2**n,M=(1<<m)-1,B=31<<m,G=((1<<h)-1)<<(m+5),Y=240,V=5,U=Y|(8<<m),all=N-1;
 const H=new Uint32Array(N),parentRows=Array(n).fill(0),outRows=Array(n).fill(0);
 const bRow=(x,i)=>i>=3?(g.pop(x&~(1<<i))&1):((((x&16)?other:first)[(x>>3)&1]>>ix(x&7,i))&1);
 const smallS=Array.from({length:32},(_,x)=>{
  const c=(y,i)=>bRow(y,i)+bRow(y^8,i);
  for(let z=0;z<32;z++){
   const a=Array.from({length:5},(_,i)=>[0,1<<((z>>i)&1),3][c(x,i)]);
   if(a.every((p,i)=>a.every((q,j)=>{if(i>=j)return true;
     const d=c(x^(1<<j),i)+c(x^(1<<i),j);return g.pop(p&q)<=Math.min(4-d,d-2+g.pop(p)+g.pop(q));})))
     return a.map(v=>((v&1)?3:0)|((v&2)?12:0));
  }throw Error('small source');
 });
 for(let x=0;x<N;x++){
  const p=g.pop(x)&1?(all^x):x,sel=x&G,bb=(x>>m)&31;
  let z=p&G;
  if(sel){
    z|=p&B;let u=(g.pop(x&3)&1),v=(g.pop((x>>2)&3)&1),Q=u*v^((x>>1)&1)^((x>>3)&1);
    for(let i=0;i<4;i++)if((i<2?v:u)^(i&1))z|=1<<i;
    for(let i=4;i<8;i++)if(Q^(g.pop(x&Y)&1)^((x>>i)&1))z|=1<<i;
  }else{
    z|=p&M;for(let i=0;i<5;i++)if(bRow(bb,i))z|=1<<(m+i);
  }H[x]=z;
 }
 const C=Array.from({length:n},()=>new Uint8Array(N));
 for(let x=0;x<N;x++){
   const a=[H[x],H[x^U],H[x^V],H[x^U^V]];
   for(let i=0;i<n;i++)C[i][x]=a.reduce((t,f)=>t+((f>>i)&1),0);
 }
 const loads=Array(17).fill(0),faces=Array(5).fill(0);let solved=0,inequalities=0,positive=0;
 for(let x=0;x<N;x++){
   const S=Array.from({length:n},(_,i)=>(!(x&G)&&i>=m&&i<m+5)?smallS[(x>>m)&31][i-m]:[0,1,3,7,15][C[i][x]]);
   for(let i=0;i<n;i++){const I=1<<i;
     if(g.pop(S[i])!==C[i][x]||(H[x]&I)!==(H[x^I]&I))throw Error('star bit');
     if(!(x&I))parentRows[i]+=(H[x]>>i)&1;
     for(let j=i+1;j<n;j++){const J=1<<j,d=C[i][x^J]+C[j][x^I],L=C[i][x]+C[j][x]+d;
       if(g.pop(S[i]&S[j])>Math.min(8-d,d-4+C[i][x]+C[j][x]))throw Error('local star');inequalities++;
       if(x&(I|J))continue;loads[L]++;
       const s=((H[x]>>i)&1)+((H[x]>>j)&1)+((H[x^I]>>j)&1)+((H[x^J]>>i)&1);faces[s]++;
     }
   }solved++;
 }
 const num=faces.reduce((a,b)=>a+b,0),diff=num-loads[8];
 if(faces[4]||loads.slice(0,4).some(Boolean)||loads.slice(13).some(Boolean)||diff*2**h>4*num||parentRows.some(x=>x!==N/4))throw Error('aggregate');
 if(wantBad!==Array.from({length:12},(_,e)=>{const i=e>>2,z=e&3,x=(z&((1<<i)-1))+((z>>i)<<(i+1));return pw[e]*C[m+i][x<<m]/2;}).reduce((a,b)=>a+b,0))throw Error('odd cycle');
 return {n,h,ordinaryEdges:parentRows.reduce((a,b)=>a+b,0),parentRows,faces,loads,localStarsReconstructed:solved,inequalities,nonmiddle:diff,all:num};
}
out.rareSelector=[1,2,3].map(rare);
console.log(JSON.stringify(out,null,2));