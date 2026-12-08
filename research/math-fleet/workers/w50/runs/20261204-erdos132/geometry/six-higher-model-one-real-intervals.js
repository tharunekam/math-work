'use strict';
const {S,loDiv,hiDiv,int,plus,neg,minus,times,frac,twice,over,radical}=require('./six-higher-model-nine-real-census.js');
const ck=(n,c)=>times(int(n),c),hasZero=t=>t[0]<=0n&&t[1]>=0n,intersects=(H,c)=>H.some(h=>over(h,c));
const zadd=(a,b)=>[plus(a[0],b[0]),plus(a[1],b[1])],zmul=(a,b)=>[minus(times(a[0],b[0]),times(a[1],b[1])),plus(times(a[0],b[1]),times(a[1],b[0]))],zbar=a=>[a[0],neg(a[1])];
const square=a=>a[0]>=0n?times(a,a):a[1]<=0n?times(neg(a),neg(a)):[0n,hiDiv(((-a[0])>a[1]?a[0]:a[1])**2n,S)];
function divide(a,b){if(b[0]<=0n)throw Error('positive divisor needed');const ll=[loDiv(a[0]*S,b[0]),loDiv(a[0]*S,b[1])],hh=[hiDiv(a[1]*S,b[0]),hiDiv(a[1]*S,b[1])];return [ll[0]<ll[1]?ll[0]:ll[1],hh[0]>hh[1]?hh[0]:hh[1]];}
const dist=(a,b)=>plus(square(minus(a[0],b[0])),square(minus(a[1],b[1])));
function quadrant(lo,hi,k){const at=t=>{const den=S*S+t*t;return [[loDiv((S*S-t*t)*S,den),hiDiv((S*S-t*t)*S,den)],[loDiv(2n*t*S*S,den),hiDiv(2n*t*S*S,den)]];};
 const l=at(lo),h=at(hi);let x=[h[0][0],l[0][1]],y=[l[1][0],h[1][1]];for(let i=0;i<k;i++)[x,y]=[neg(y),x];return [x,y];}
function cliqueUpper(points,H){const n=points.length;if(n<11)return n;const adjacent=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(intersects(H,dist(points[i],points[j]))){adjacent[i].push(j);adjacent[j].push(i);}
 const order=Array.from({length:n},(_,i)=>i).sort((i,j)=>adjacent[j].length-adjacent[i].length),col=Array(n).fill(-1);let colors=0;for(const i of order){const used=new Set(adjacent[i].map(j=>col[j]));let c=0;while(used.has(c))c++;col[i]=c;colors=Math.max(colors,c+1);}return colors;}
function makeIntervalCase(T){const cos=frac(T,2n),sin=radical(minus(int(1),square(cos))),u=[cos,sin],u2=zmul(u,u),u3=zmul(u,u2);
 const px=radical(frac(plus(int(1),cos),2n)),py=radical(frac(minus(int(1),cos),2n)),p=[px,py],p3=zmul(p,u),H0=minus(int(2),twice(cos)),K=minus(int(3),H0),xf=divide(int(1),ck(4,times(H0,px))),yf=divide(int(1),ck(4,py));
 const chord=z=>minus(int(2),twice(z[0]));return (v,words,withPoints=false)=>{
 const H=[u,u2,u3,zmul(u2,v),zmul(u,v),v,zmul(u,zbar(v)),zmul(u,zmul(v,v))].map(chord);
 const q=zmul(p,v),qs=zbar(q),points=[],retained=[];for(const w of words){const [i,j,k,l]=w,sa=plus(H[i],H[j]),sb=plus(H[k],H[l]),delta=minus(H[i],H[j]);if(!over(minus(H[k],H[l]),times(K,delta)))continue;
 const x=neg(times(xf,minus(sa,sb))),y=neg(times(yf,delta)),pt=[x,y];if(!over(dist(pt,p),H[i])||!over(dist(pt,zbar(p)),H[j])||!over(dist(pt,p3),H[k])||!over(dist(pt,zbar(p3)),H[l]))continue;
 if(!intersects(H,dist(pt,q))||!intersects(H,dist(pt,qs)))continue;retained.push(w);points.push(pt,[x,neg(y)]);}
 if(retained.length<4)return {upper:2*retained.length+4,retained};
 const axis=[];for(const h of H){const rad=radical(minus(h,square(py)));if(!rad)continue;for(const x of [plus(px,rad),minus(px,rad)]){const pt=[x,int(0)];if(intersects(H,dist(pt,p3))&&intersects(H,dist(pt,q)))axis.push(pt);}}
 const coarse=2*retained.length+Math.min(4,axis.length);if(coarse<11)return {upper:coarse,retained};
 const count=points.length+axis.length,colors=count<=44?cliqueUpper(points.concat(axis),H):coarse;return {upper:Math.min(coarse,colors),retained,...(withPoints?{points,axis,H}: {})};};}
function gradeOneStep(row,maxDepth=22){const results=[];for(let r=0;r<row.realRoots.length;r++){const box=makeIntervalCase(row.realRoots[r].map(BigInt));let visited=0,closed=0,max=0;const pending=[];
 function walk(k,lo,hi,words,depth){visited++;const v=box(quadrant(lo,hi,k),words);if(v.upper<=10){max=Math.max(max,v.upper);closed++;return;}if(depth===maxDepth){pending.push({quadrant:k,lo:lo.toString(),hi:hi.toString(),upper:v.upper,words:v.retained});return;}
 const m=(lo+hi)>>1n;walk(k,lo,m,v.retained,depth+1);walk(k,m,hi,v.retained,depth+1);}
 for(let k=0;k<4;k++)walk(k,0n,S,row.words,0);results.push({root:r,visited,closed,closedUpper:max,pending});}return results;}
module.exports={makeIntervalCase,gradeOneStep,quadrant,cliqueUpper,ck,intersects,zadd,zmul,zbar,square,divide,dist};
if(require.main===module){const i=Number(process.argv[2]);console.log(JSON.stringify(gradeOneStep(require('./six-higher-model-one-concurrent-steps.json')[i])));}
