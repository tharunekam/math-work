"use strict";
function pop(x) {
 let count=0; for (;x;x&=x-1) count++; return count;
}
function checkWords(rows) {
 const r=rows.length, count=1<<r, histogram=Array(r+1).fill(0);
 for(let x=0;x<count;x++)for(let y=x+1;y<count;y++){
  let opposed=0;
  for(let i=0;i<r;i++) if(((x^y)&(1<<i)) && rows[i][x]===rows[i][y])opposed++;
  if(!opposed || opposed===2)return null;
  histogram[opposed]++;
 }
 return histogram;
}
function physical(rows) {
 const r=rows.length,n=2*r,N=1<<n,owner=new Int16Array(N).fill(-1);
 const degree=Array(n+1).fill(0), square=Array(5).fill(0),axes=Array(n).fill(0);
 for(let v=0;v<(1<<r);v++){
  let mask=0, bits=0;
  for(let i=0;i<r;i++){const bit=1<<(2*i+rows[i][v]);mask|=bit;if(v&(1<<i))bits|=bit;}
  for(let x=0;x<N;x++)if((x&mask)===bits){if(owner[x]>=0)throw Error('overlap');owner[x]=v;}
 }
 if(owner.includes(-1))throw Error('uncovered');
 for(let x=0;x<N;x++){
  let d=0;
  for(let i=0;i<n;i++){
   const I=1<<i,a=+(owner[x]!==owner[x^I]);d+=a;if(x&I)continue;axes[i]+=a;
   for(let j=i+1;j<n;j++){
    const J=1<<j;if(x&J)continue;
    const b=+(owner[x^J]!==owner[x^I^J]),c=+(owner[x]!==owner[x^J]),f=+(owner[x^I]!==owner[x^I^J]);
    const k=a+b+c+f;
    if(k===1||k===4||(k===2&&a!==b&&c!==f))throw Error('inadmissible square');
    square[k]++;
   }
  }
  degree[d]++;
 }
 return {axes,degree,square};
}
function rawSearch(n){
 const size=1<<n,normalized=1<<(size/2),choices=[];
 for(let i=0;i<n;i++){
  choices[i]=[];
  for(let mask=0;mask<normalized;mask+=2){
   const row=Array.from({length:size},(_,x)=>{const u=(x&((1<<i)-1))|((x>>(i+1))<<i);return (mask>>u)&1;});
   choices[i].push(row);
  }
 }
 let oriented=0,accepted=0;const encodings=new Set();
 function visit(rows){
  const i=rows.length;
  if(i===n){oriented++;if(checkWords(rows)){accepted++;encodings.add(rows.map(x=>x.join('')).join('/'));}return;}
  for(const row of choices[i]){
   let good=true;
   for(let j=0;j<i&&good;j++)for(let x=0;x<size;x++)if(!(x&((1<<i)|(1<<j)))){
    if((row[x]===row[x^(1<<j)])===(rows[j][x]===rows[j][x^(1<<i)])){good=false;break;}
   }
   if(good)visit([...rows,row]);
  }
 }
 visit([]);return {oriented,accepted,encodings};
}
function tournamentRows(n,mask){
 const a=Array.from({length:n},()=>Array(n).fill(0));let bit=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){a[i][j]=(mask>>bit++)&1;a[j][i]=1-a[i][j];}
 return Array.from({length:n},(_,i)=>Array.from({length:1<<n},(_,x)=>{
  const other=x&~(1<<i),m=pop(other);
  let b=(m*(m-1)/2)&1;
  for(let j=0;j<n;j++)if(other&(1<<j))b^=a[i][j];
  return b;
 }));
}
const finite=[];
for(let n=1;n<=5;n++){
 const raw=n<=4?rawSearch(n):null,N=1<<(n*(n-1)/2);let accepted=0,first=null,physicallyChecked=0;
 const histogram=Array(n+1).fill(0);
 for(let t=0;t<N;t++){
  const rows=tournamentRows(n,t),seen=checkWords(rows);
  if(!seen)continue;
  accepted++;for(let k=0;k<seen.length;k++)histogram[k]+=seen[k];
  if(raw&&!raw.encodings.delete(rows.map(x=>x.join('')).join('/')))throw Error('nonexistent raw table');
  const graph=physical(rows);physicallyChecked+=graph.square.reduce((a,b)=>a+b,0);
  if(!first)first={t,rows:rows.map(x=>x.join('')),graph};
 }
 if(raw&&(raw.encodings.size||raw.accepted!==accepted))throw Error('missing candidate');
 if(accepted!==[0,1,2,8,8,0][n])throw Error('incorrect family count');
 finite.push({n,tournaments:N,curlCandidates:raw?.oriented??null,accepted,histogram,physicallyChecked,first});
}
let triangles=0,transitive=0,suffixComparisons=0;
for(let r=1;r<=6;r++){
 const perm=Array.from({length:r},(_,i)=>i);
 function rec(i){
  if(i<r){for(let j=i;j<r;j++){[perm[j],perm[i]]=[perm[i],perm[j]];rec(i+1);[perm[j],perm[i]]=[perm[i],perm[j]];}return;}
  const rows=perm.map((_,i)=>Array.from({length:1<<r},(_,v)=>perm.slice(perm.indexOf(i)+1).reduce((b,j)=>2*b+((v>>j)&1),0)));
  const f=checkWords(rows);if(!f||f[1]!==((1<<r)*((1<<r)-1))/2)throw Error('tree opposition');
  if(rows.reduce((s,row)=>s+new Set(row).size,0)!==(1<<r)-1)throw Error('tree dimension');
  transitive++;suffixComparisons+=f[1];
 }
 rec(0);
}
for(let m=0;m<8;m++){
 const rows=tournamentRows(3,m);for(let x=0;x<8;x++){let s=0;for(let i=0;i<3;i++)s+=rows[i][x]^rows[i][x^7];if(s&1)throw Error('triangle derivative');triangles++;}
}
console.log(JSON.stringify({finite,transitive,suffixComparisons,triangles},null,2));
