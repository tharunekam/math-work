'use strict';
const {rot,fix,triang,dist}=require('./fixed-circle-observers.cjs');
const meet=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
function run(){const N=30,S=[0,6,12,18,24,5,11,17,23],step=(i,j)=>Math.min(Math.abs(i-j),N-Math.abs(i-j)),P=Array.from({length:N},(_,i)=>rot(i,N)),circle=S.map(i=>P[i]),O=[fix(0),fix(0)],pins=[...circle,O],ranks=[...new Set(S.flatMap((x,i)=>S.slice(0,i).map(y=>step(x,y))).concat([5]))].sort((a,b)=>a-b),labels=ranks.map(j=>dist(P[0],P[j])),used=new Set(S),host=new Set(),stats={seeds:0,nonhost:0};
 function possible(vs){const z=vs.filter(x=>!labels.some(l=>meet(x,l))).sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);let t=null,add=0;for(const v of z)if(t===null||v[0]>t){t=v[1];add++;}return add<=2;}
 for(let i=0;i<7;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)for(let a=0;a<7;a++)for(let b=0;b<7;b++)for(let c=0;c<7;c++){stats.seeds++;const T=[i,j,k],v=[a,b,c],matches=[];for(let h=0;h<N;h++)if(T.every((z,m)=>step(S[z],h)===ranks[v[m]]))matches.push(h);if(matches.length>1)throw Error('duplicate anchor point');if(matches.length&&used.has(matches[0]))continue;if(v.every(l=>ranks[l]===5))continue;
 const X=triang(T.map(z=>circle[z]),v.map(l=>labels[l]));if(!X)throw Error('collinear');if(!v.every((l,m)=>meet(dist(X,circle[T[m]]),labels[l])))continue;if(!possible(pins.map(Y=>dist(X,Y))))continue;
 if(matches.length)host.add(matches[0]);else stats.nonhost++;}
 return {S,ranks,stats,host:[...host].sort((a,b)=>a-b)};}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run()));