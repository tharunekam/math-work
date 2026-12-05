'use strict';
// Exact fraction-free elimination for a physical two-anchor edge/triangle chart.
function certificate(){
const [a,b,c,d,x,y,z,p1,p2,q1,q3]=Array.from({length:11},(_,i)=>i);
const labels=['a','b','c','d','x','y','z','p1','p2','q1','q3'];
const sorted=(...vs)=>vs.sort((i,j)=>i-j);
const key=vs=>vs.join(',');
const rows=new Map,cols=new Map;
function row(...vs){vs=sorted(...vs);rows.set(key(vs),vs)}
function col(...vs){vs=sorted(...vs);cols.set(key(vs),vs)}
row(a,b);row(c,d);row(a,d);row(d,b);row(b,c);
for(const [s,p] of [[x,p1],[y,p2]]){
 for(const k of [[a,s],[a,p],[d,p],[b,p]])row(...k);
 for(const k of [[a,s,p],[a,d,p],[d,b,p],[b,c,p]])col(...k);
}
for(const [s,p] of [[x,q1],[z,q3]]){
 for(const k of [[c,s],[c,p],[b,p],[d,p]])row(...k);
 for(const k of [[c,s,p],[c,b,p],[b,d,p],[d,a,p]])col(...k);
}
for(const k of [[c,y],[b,y],[d,y],[d,z],[a,z]])row(...k);
for(const k of [[c,b,y],[b,d,y],[d,y,z],[d,a,z]])col(...k);
for(const t of [x,y,z])col(a,c,t);
const R=[...rows.values()],C=[...cols.values()];
const M=R.map(r=>C.map(h=>{const v=h.findIndex((_,i)=>key(h.filter((_,j)=>i!==j))===key(r));return v<0?0n:v%2?-1n:1n}));
const gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){[x,y]=[y,x%y]}return x};
const normalize=v=>{let d=v.reduce(gcd,0n);return d?v.map(x=>x/d):v};
const E=M.map(r=>[...r]);const piv=[];let rank=0;
for(let j=0;j<C.length;j++){
 let i=E.findIndex((r,k)=>k>=rank&&r[j]!==0n);if(i<0)continue;
 [E[i],E[rank]]=[E[rank],E[i]];let head=E[rank];
 for(let k=0;k<E.length;k++)if(k!==rank&&E[k][j]){const h=E[k][j],a=head[j];E[k]=normalize(E[k].map((v,l)=>a*v-h*head[l]));}
 piv.push(j);rank++;
}
const free=Array.from({length:C.length},(_,i)=>i).filter(j=>!piv.includes(j));
if(free.length!==1)throw Error('Unexpected nullity');
const jf=free[0],scale=piv.reduce((acc,j,i)=>acc*E[i][j],1n);let relation=Array(C.length).fill(0n);relation[jf]=scale;
piv.forEach((j,i)=>{relation[j]=-scale/E[i][j]*E[i][jf]});relation=normalize(relation);
if(M.some(r=>r.reduce((sum,x,j)=>sum+x*relation[j],0n)!==0n)||relation.reduce(gcd,0n)!==1n||relation.some(x=>x===0n||x===1n||x===-1n))throw Error('Bad certificate');
return {board:labels,rows:R.map(f=>f.map(i=>labels[i])),columns:C.map(f=>f.map(i=>labels[i])),rank,primitiveRelation:relation.map(Number),indices:relation.map(x=>Number(x<0n?-x:x)),nullity:free.length};
}
console.log(JSON.stringify(certificate(),null,2));
