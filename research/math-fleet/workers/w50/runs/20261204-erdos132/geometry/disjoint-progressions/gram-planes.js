/* Exact two-dimensional Gram strata and specialization probes for nonparallel
   congruent ladders (all eight pinned distances) and parallel translates (one free colour). */
'use strict';
const {generate}=require('./affine-flats');
function gramNumerator(basis,i,j){
 const piv=basis.map(r=>r.findIndex(x=>x)),d=basis.reduce((s,r,k)=>s*BigInt(r[piv[k]]),1n);
 const x=[0n,0n,0n,0n,0n,d],free=[i,j];let f=0;
 for(let k=0;k<5;k++)if(!piv.includes(k))x[k]=d*BigInt(free[f++]);
 for(let k=0;k<basis.length;k++){
  const row=basis[k],p=piv[k];x[p]=-row.reduce((s,a,l)=>s+(l===p?0n:BigInt(a)*x[l]),0n)/BigInt(row[p]);
 }
 const [t,c,X,Y,H]=x;return H*(t*d-c*c)-t*X*X-Y*Y*d+2n*c*X*Y;
}
function planeRecords(out){
 return out.levels[3].small.filter(z=>{
  for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(gramNumerator(z.b,i,j)!==0n)return false;
  return true;
 });
}
function pins(u,v,x){return [[-u[0],-u[1]],[0,0],u,[x[0]-v[0],x[1]-v[1]],x,[x[0]+v[0],x[1]+v[1]]];}
function palette(P){return [...new Set(P.flatMap(([x,y],i)=>P.slice(0,i).map(([v,w])=>(x-v)**2+(y-w)**2)))].sort((a,b)=>a-b);}
function observers(P,allowed){
 const L=palette(P),k=L.length,fresh=allowed&&k<8?k:-1,range=k+(fresh>=0?1:0),words=range**6;
 const counts={fullRank:0,rankDeficient:0,consistentRankDeficient:0,acceptedWords:0},pts=new Set();
 const n=P.map(([x,y])=>x*x+y*y);
 for(let index=0;index<words;index++){
  let s=index;const w=P.map(_=>{let k=s%range;s=Math.floor(s/range);return k;});
  const g=[-1,-1];let first=null,second=null,impossible=false;
  for(let j=0;j<P.length;j++){
   const group=w[j]===fresh?1:0;
   if(g[group]===-1){g[group]=j;continue;}
   const i=g[group],row=[2*(P[j][0]-P[i][0]),2*(P[j][1]-P[i][1]),n[j]-n[i]-(group?0:L[w[j]]-L[w[i]])];
   if(!first){first=row;continue;}
   const det=first[0]*row[1]-row[0]*first[1];
   if(det&&!second)second=row;
   if(!det&&(first[0]*row[2]!==row[0]*first[2]||first[1]*row[2]!==row[1]*first[2]))impossible=true;
  }
  if(!second){counts.rankDeficient++;if(!impossible)counts.consistentRankDeficient++;continue;}
  if(impossible)continue;counts.fullRank++;
  const [a,b,c]=first,[d,e,f]=second,D=a*e-b*d,X=c*e-b*f,Y=a*f-c*d;
  const val=P.map(([v,t])=>(X-D*v)**2+(Y-D*t)**2);
  if(val.some((z,j)=>w[j]===fresh?(z!==val[g[1]]||z===0):z!==L[w[j]]*D*D))continue;
  counts.acceptedWords++;pts.add(X/D+','+Y/D);
 }
 return {pins:P,palette:L,words,...counts,distinctPositions:pts.size,positions:[...pts].sort()};
}
function main(){
 const flats=generate(),rankTwo=flats.levels[2].small,gplane=planeRecords(flats);
 const examples=[
 ['nonparallel-plus',pins([5,0],[3,4],[16,8]),false],
 ['nonparallel-minus',pins([5,0],[3,4],[9,-18]),false],
 ['parallel-translates',pins([1,0],[1,0],[3,5]),true],
 ['parallel-translates-second',pins([1,0],[1,0],[4,7]),true],
 ];
 return {ranks:flats.levels.map(z=>({rank:z.r,flats:z.flats,atMostEight:z.small.length})),rankTwo,gramPlanes:gplane,examples:examples.map(([tag,p,free])=>({tag,...observers(p,free)}))};
}
module.exports={gramNumerator,planeRecords,pins,palette,observers,main};
if(require.main===module)console.log(JSON.stringify(main(),null,2));
