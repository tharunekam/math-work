'use strict';
const {S,int,plus,neg,minus,times,frac,twice,over,radical}=require('./six-higher-model-nine-real-census.js');
const {ck,intersects,zmul,zbar,square,divide,dist,quadrant}=require('./six-higher-model-one-real-intervals.js');
const uniformFresh=[0n,36n*S],capThree=[-3n*S,3n*S],vecSub=(a,b)=>[minus(a[0],b[0]),minus(a[1],b[1])],dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1])),meet=(a,b)=>[a[0]>b[0]?a[0]:b[0],a[1]<b[1]?a[1]:b[1]];
const valid=a=>a[0]<=a[1],vecConj=zbar,extDiv=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null;
function compatibleCount(points,H){if(points.length<=10)return points.length;let best=0;const events=[...new Set(points.map(p=>p.f[0]))];let adj=null;
 for(const t of events){const ids=[];for(let i=0;i<points.length;i++)if(points[i].f[0]<=t&&t<=points[i].f[1])ids.push(i);
 const off=ids.filter(i=>!points[i].axis).length,coarse=off+Math.min(4,ids.length-off);if(coarse<=best)continue;if(coarse<=10){best=coarse;continue;}if(ids.length>64)return coarse;
 if(!adj)adj=new Map();const neighbour=(i,j)=>{const key=i<j?i+','+j:j+','+i;if(!adj.has(key)){const d=dist(points[i].p,points[j].p),F=meet(points[i].f,points[j].f);adj.set(key,d[1]>0n&&(intersects(H,d)||valid(F)&&over(F,d)));}return adj.get(key);};
 const neighbours=new Map(ids.map(i=>[i,ids.filter(j=>i!==j&&neighbour(i,j))]));ids.sort((i,j)=>neighbours.get(j).length-neighbours.get(i).length);const col=new Map();let count=0;for(const i of ids){const used=new Set(neighbours.get(i).map(j=>col.get(j)));let c=0;while(used.has(c))c++;col.set(i,c);count=Math.max(count,c+1);}best=Math.max(best,Math.min(coarse,count));if(best>10)return best;}
 return best;}
function makeThreeCase(T,words){const ca=frac(T,2n),si=radical(minus(int(1),square(ca))),u=[ca,si],u2=zmul(u,u),hh=minus(int(2),twice(ca)),xr=divide(int(1),twice(hh)),yr=divide(int(1),ck(4,si));
 const ch=z=>minus(int(2),twice(z[0])),base=[zbar(u),[int(1),int(0)],u];const groups=(a,b)=>{const out=[];for(let t=0;t<3;t++)for(let s=0;s<2;s++){if(s===0&&t===a||s===1&&t===b)continue;if(out.some(([j,k])=>j+t===a+b&&s+k===1))continue;out.push([t,s]);}return out;};
 const cfg=new Map();for(const [a,b] of [[0,0],[0,1],[1,0],[0,2],[1,1],[2,0]])cfg.set(a+','+b,groups(a,b));
 return (v,ids,debug=false)=>{const H=[u,u2,v,zmul(zbar(u),v),zmul(zbar(u2),v),zmul(u,v),zmul(u2,v)].map(ch),pins=[...base,...base.map(x=>zmul(x,v))],mirror=p=>zmul(v,zbar(p)),all=[],kept=[];
 const available=(p,fresh,requiredOld)=>{let f=fresh;for(let i=0;i<6;i++){const d=dist(p,pins[i]);if(!intersects(H,d)){if(requiredOld.includes(i))return null;f=meet(f,d);if(!valid(f))return null;}}return f;};
 function candidate(w){if(w[0]==='row'){const [,i,j,k]=w,x=times(xr,minus(plus(H[i],H[k]),twice(H[j]))),y=times(yr,minus(H[i],H[k])),p=[x,y];if(!over(dist(p,pins[0]),H[i])||!over(dist(p,pins[1]),H[j])||!over(dist(p,pins[2]),H[k])||![3,4,5].some(k=>intersects(H,dist(p,pins[k]))))return null;
 const f=available(p,uniformFresh,[0,1,2]);return f?{p,f}:null;}
 const [,a,b,i,j]=w,levels=cfg.get(a+','+b),index=([t,s])=>t+3*s,A=pins[index(levels[0])],B=pins[index(levels[1])],ab=vecSub(pins[a],pins[3+b]),L=[neg(ab[1]),ab[0]],den=twice(dot(L,vecSub(A,B))),nul=extDiv(minus(H[j],H[i]),den);
 const p=nul?[meet(times(nul,L[0]),capThree),meet(times(nul,L[1]),capThree)]:[capThree,capThree];if(p.some(q=>!valid(q))||!over(dist(p,A),H[i])||!over(dist(p,B),H[j]))return null;
 const d1=dist(p,pins[a]),d2=dist(p,pins[3+b]);let f=a+b===2&&H.some(h=>over(h,d1)&&over(h,d2))?uniformFresh:meet(uniformFresh,meet(d1,d2));if(!valid(f))return null;f=available(p,f,[0,1,2,3,4,5].filter(k=>k!==a&&k!==3+b));return f?{p,f}:null;}
 for(const id of ids){const q=candidate(words[id]);if(!q)continue;kept.push(id);all.push(q,{p:mirror(q.p),f:q.f});}
 if(kept.length<=3)return {upper:2*kept.length+4,kept};if(kept.length>21)return {upper:2*kept.length+4,kept};
 // On the symmetry axis a noncentral observer has three doubled projected hues, at most one of them fresh.
 const centerFresh=intersects(H,int(1))?uniformFresh:int(1);all.push({p:[int(0),int(0)],f:centerFresh,axis:true});for(const [a,b] of [[0,2],[1,1],[2,0]])for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(i!==j){const q=candidate(['axis',a,b,i,j]);if(q)all.push({...q,axis:true});}
 return {upper:compatibleCount(all,H),kept,...(debug?{positions:all,H}: {})};};}
function threeIntervals(row,words,maxDepth=18){const slices=[];for(const [r,input] of row.realRoots.entries()){const evaluate=makeThreeCase(input.map(BigInt),words),tails=[];let visited=0,closed=0,largest=0;
 const scan=(k,lo,hi,ids,depth)=>{visited++;const z=evaluate(quadrant(lo,hi,k),ids);if(z.upper<=10){closed++;largest=Math.max(largest,z.upper);return;}if(depth===maxDepth){tails.push({quadrant:k,lo:lo.toString(),hi:hi.toString(),ids:z.kept,upper:z.upper});return;}const mid=(lo+hi)>>1n;scan(k,lo,mid,z.kept,depth+1);scan(k,mid,hi,z.kept,depth+1);};
 for(let k=0;k<4;k++)scan(k,0n,S,row.recordIds,0);slices.push({root:r,visited,closed,largest,tails});}return slices;}

module.exports={makeThreeCase,threeIntervals,compatibleCount};
