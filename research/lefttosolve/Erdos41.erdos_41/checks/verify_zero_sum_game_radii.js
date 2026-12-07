"use strict";
function demand(ok,msg){if(!ok)throw Error(msg);}
function choose(xs,n){
  if(!n)return [[]];
  const out=[];
  for(let i=0;i<=xs.length-n;i++)for(const tail of choose(xs.slice(i+1),n-1))out.push([xs[i],...tail]);
  return out;
}
function det(a){
  if(a.length===0)return 1n;
  if(a.length===1)return a[0][0];
  let v=0n;
  for(let i=0;i<a.length;i++)v+=(i%2?-1n:1n)*a[0][i]*det(a.slice(1).map(r=>r.filter((_,j)=>j!==i)));
  return v;
}
function solution(a){
  const d=det(a);
  if(d===0n)return null;
  const v=a.map((_,i)=>det(a.map(r=>r.map((x,j)=>j===i?1n:x))));
  return {d:d<0n?-d:d,v:d<0n?v.map(x=>-x):v};
}
const sum=a=>a.reduce((x,y)=>x+y,0n);
function optimize(masks,n){
  const rows=Array.from({length:n},(_,i)=>i),cols=masks.map((_,i)=>i);
  let pack={num:0n,den:1n},cover=null;
  for(let k=1;k<=Math.min(rows.length,cols.length);k++)for(const r of choose(rows,k))for(const c of choose(cols,k)){
    const B=c.map(i=>r.map(j=>BigInt((masks[i]>>j)&1)));
    let w=solution(B);
    if(w&&w.v.every(x=>x>=0n)&&masks.every(m=>sum(r.map((j,s)=>(m&(1<<j))?w.v[s]:0n))<=w.d)){
      const val=sum(w.v);
      if(val*pack.den>pack.num*w.d)pack={num:val,den:w.d,v:w.v,r};
    }
    let z=solution(r.map((_,i)=>c.map((_,j)=>B[j][i])));
    if(z&&z.v.every(x=>x>=0n)&&rows.every(j=>sum(c.map((idx,s)=>(masks[idx]&(1<<j))?z.v[s]:0n))>=z.d)){
      const val=sum(z.v);
      if(cover===null||val*cover.den<cover.num*z.d)cover={num:val,den:z.d,v:z.v,c};
    }
  }
  demand(cover!==null&&pack.num*cover.den===cover.num*pack.den,"primal dual mismatch");
  return {pack,cover};
}
function b3(a){
  const s=new Set();
  for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
    const v=a[i]+a[j]+a[k];if(s.has(v))return false;s.add(v);
  }
  return true;
}
function test(a,hs,need){
  demand(b3(a),"parent");
  const lo=a[0]-Math.max(...hs),hi=a[a.length-1]+Math.max(...hs),sets=hs.map(()=>[]);
  const patterns=new Map();
  for(let y=lo;y<=hi;y++){
    let mask=0;
    hs.forEach((h,j)=>{
      if(a.filter(v=>Math.abs(v-y)<=h).length>=need[j]){mask|=1<<j;sets[j].push(y);}
    });
    if(mask&&!patterns.has(mask))patterns.set(mask,y);
  }
  if(sets.some(s=>!s.length))return {empty:true};
  const masks=[...patterns.keys()].filter(m=>![...patterns.keys()].some(t=>m!==t&&(m&t)===m));
  const {cover}=optimize(masks,hs.length);
  const nets=sets.map((s,j)=>{
    const net=[];
    for(const y of s)if(!net.length||y-net[net.length-1]>2*hs[j])net.push(y);
    return net;
  });
  const d=BigInt(Math.max(...nets.map(x=>x.length)));
  const n=(2n*d*cover.num+cover.den-1n)/cover.den;
  const support=cover.c.map((idx,k)=>[patterns.get(masks[idx]),cover.v[k]]).sort((a,b)=>a[0]-b[0]);
  const hits=new Set();
  for(let l=1n;l<=n;l++){
    let mass=0n;
    for(const [y,w] of support){mass+=w;if(n*mass>=l*cover.num){hits.add(y);break;}}
  }
  hs.forEach((h,j)=>demand([...hits].some(y=>a.filter(x=>Math.abs(x-y)<=3*h).length>=need[j]),"rounded cover"));
  return {empty:false,nonunit:cover.num!==cover.den,fraction:cover.num%cover.den!==0n,nets:Number(d),hits:hits.size};
}
function rangesFor(a,h,m){
  const events=new Map();
  for(const x of a){events.set(x-h,(events.get(x-h)||0)+1);events.set(x+h+1,(events.get(x+h+1)||0)-1);}
  const keys=[...events.keys()].sort((x,y)=>x-y),out=[];
  let old=0,begin=0;
  for(const x of keys){
    const count=old+events.get(x);
    if(old<m&&count>=m)begin=x;
    if(old>=m&&count<m)out.push([begin,x-1]);
    old=count;
  }
  return out;
}
function plantedGame(){
  const K=1000000,hs=[K,8*K,64*K],need=[2,4,8];
  const groups=[[-5,0,1,6],[-56,-38,-20,0,1,20,38,56],[-55,-35,-7,-3,1,5,33,54]];
  const a=[];
  for(let c=0;c<groups.length;c++)for(const offset of groups[c]){
    const t=(100+1000*c+offset)*K;
    let v=t+(7919*(a.length+1)**2)%100003;
    while(!b3([...a,v])){v++;demand(v<t+K/4,"placement escaped");}
    a.push(v);
  }
  a.sort((x,y)=>x-y);demand(b3(a),"ordinary planted B3");
  const ranges=hs.map((h,i)=>rangesFor(a,h,need[i])),masks=new Set();
  const cuts=[...new Set(ranges.flat().flatMap(([l,r])=>[l,r+1]))].sort((x,y)=>x-y);
  for(const y of cuts){
    let v=0;ranges.forEach((rs,i)=>{if(rs.some(([l,r])=>l<=y&&y<=r))v|=1<<i;});
    if(v)masks.add(v);
  }
  const maximal=[...masks].filter(m=>![...masks].some(t=>t!==m&&(m&t)===m)).sort((a,b)=>a-b);
  const sol=optimize(maximal,3).cover;
  demand(JSON.stringify(maximal)==="[3,5,6]"&&3n*sol.den===2n*sol.num,"genuine fractional game");
  return {sites:a,radii:hs,quotas:need,maximalIncidences:maximal,game:"2/3"};
}
function run(){
  let parents=0,tests=0,empty=0,nonunit=0,fraction=0,maxNets=0;
  function record(a,h,n){
    const r=test(a,h,n);tests++;if(r.empty){empty++;return;}
    nonunit+=Number(r.nonunit);fraction+=Number(r.fraction);maxNets=Math.max(maxNets,r.nets);
  }
  for(let mask=1;mask<2048;mask++){
    const a=Array.from({length:11},(_,i)=>i).filter(i=>mask&(1<<i));
    if(!b3(a))continue;parents++;
    record(a,[1,2,4,6],[1,2,2,3]);record(a,[1,2,3,4],[2,2,3,3]);
  }
  const a=[0,1,4,13,32,71,124,218,375,572,744,1204].filter((_,i)=>i<7);
  let full=a;
  if(!b3(full))full=[0,1,4,13,32];
  for(const h of [[1,3,8,17],[2,5,11,26],[1,4,9,15]])
    for(const n of [[2,2,3,4],[1,2,3,4],[2,3,3,5]])record(full,h,n);
  const synthetic=[[3,5,6],[3,6,12,9],[6,10,12,1],[7,11,13,14]];
  const abstract=synthetic.map(m=>{
    const n=Math.max(...m).toString(2).length;
    const v=optimize(m,n).cover;
    return {masks:m,gameNumerator:String(v.den),gameDenominator:String(v.num)};
  });
  demand(abstract[0].gameDenominator==="3"&&abstract[0].gameNumerator==="2","fractional triangle");
  return {parents,tests,empty,nonunit,fraction,maxNets,abstract,planted:plantedGame()};
}
console.log(JSON.stringify(run(),null,2));
