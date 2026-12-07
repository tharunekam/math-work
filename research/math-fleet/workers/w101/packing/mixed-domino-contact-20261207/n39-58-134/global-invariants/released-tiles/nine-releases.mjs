import fs from 'node:fs';
import assert from 'node:assert/strict';

function arrange(tiles,side=134){const xs=[...new Set([0,side,...tiles.flatMap(([k,x,y,w,h])=>[x,x+w])])].sort((a,b)=>a-b),ys=[...new Set([0,side,...tiles.flatMap(([k,x,y,w,h])=>[y,y+h])])].sort((a,b)=>a-b);
const X=xs.slice(0,-1).map((x,i)=>({origin:x,length:xs[i+1]-x})),Y=ys.slice(0,-1).map((y,i)=>({origin:y,length:ys[i+1]-y}));
const design=Y.map(y=>X.map(x=>{const hit=tiles.filter(([k,s,t,w,h])=>s<=x.origin&&x.origin<s+w&&t<=y.origin&&y.origin<t+h);if(hit.length>1)throw Error('overlap');return hit[0]?.[0]||0;}));return {X,Y,design};}
function checkReleases(tiles,d,size,missing=21,side=134){
 const n=tiles.length,C=d.X.length,domain=d.design.map(row=>row.reduce((s,k,c)=>s|(k===0?1<<c:0),0));
 const pos=tiles.map(([k,x,y,w,h])=>({cols:d.X.reduce((s,a,j)=>s|((a.origin>=x&&a.origin<x+w)?1<<j:0),0),rows:d.Y.flatMap((a,j)=>a.origin>=y&&a.origin<y+h?[j]:[])}));
 const weight=new Int16Array(1<<C);for(let i=1;i<weight.length;i++)weight[i]=weight[i^(i&-i)]+d.X[31-Math.clz32(i&-i)].length;
 const B=new Int32Array(C);let tested=0,rankPass=0,degreePass=0;const good=[],minDegreeFailureExamples=[];
 function visit(start,count,mask){
  if(count<size){for(let i=start;i<=n-(size-count);i++){const e=pos[i];for(const r of e.rows)domain[r]^=e.cols;visit(i+1,count+1,mask|(1<<i));for(const r of e.rows)domain[r]^=e.cols;}return;}
  tested++;B.fill(0);let rank=0;for(let r=0;r<domain.length;r++){let m=domain[r];while(m){const j=31-Math.clz32(m),p=B[j];if(p)m^=p;else{B[j]=m;rank++;break;}}if(rank>size+1)return;}rankPass++;
  const free=tiles.flatMap((a,i)=>(mask&(1<<i))?[a[0]]:[]).concat(missing), allowed=new Uint8Array(side+1);allowed[0]=1;
  for(const k of free)for(let h=side;h>=k;h--)if(allowed[h-k]||(h>k&&allowed[h-k-1]))allowed[h]=1;
  const failR=[];for(let i=0;i<domain.length;i++)if(!allowed[weight[domain[i]]])failR.push(weight[domain[i]]);
  const failC=[];for(let j=0;j<C;j++){let sum=0;for(let i=0;i<domain.length;i++)if((domain[i]>>j)&1)sum+=d.Y[i].length;if(!allowed[sum])failC.push(sum);}
  if(failR.length||failC.length){if(size<=7)minDegreeFailureExamples.push({mask,free,failR,failC});return;}
  degreePass++;good.push(mask);
 }
 visit(0,0,0);return {size,tested,rankPass,degreePass,good,minDegreeFailureExamples};
}
function analyseRelease(tiles,d,releaseMask,stop=true,missing=21,side=134){
 const free=tiles.flatMap((t,i)=>(releaseMask&(1<<i))?[t[0]]:[]).concat(missing),n=free.length,F=new Set(free);
 const M=d.design.map(row=>row.map(k=>+(k===0||F.has(k))));
 const bySide=(mat,steps)=>mat.map(row=>row.reduce((s,v,i)=>s+v*steps[i].length,0));
 const ry=bySide(M,d.X),cx=bySide(d.X.map((_,j)=>M.map(row=>row[j])),d.Y);
 const rowSet=[...new Set(ry)],colSet=[...new Set(cx)];
 let rank=0;const A=M.map(row=>[...row]);for(let j=0;j<d.X.length&&rank<A.length;j++){let t=rank;while(t<A.length&&!A[t][j])t++;if(t===A.length)continue;[A[rank],A[t]]=[A[t],A[rank]];const q=A[rank][j];for(let i=rank+1;i<A.length;i++)if(A[i][j]){const f=A[i][j];for(let k=j;k<d.X.length;k++)A[i][k]=(A[i][k]*q+10201-f*A[rank][k])%101;}rank++;}
 if(rank>n)return {free,rank,pass:[]};const pass=[];
 const limit=1<<n,widthSum=new Int16Array(limit),heightSum=new Int16Array(limit);
 for(let orient=0;orient<limit;orient++){
  const W=free.map((k,i)=>k+((orient>>i)&1)),H=free.map((k,i)=>2*k+1-W[i]);
  const rows=Array.from({length:side+1},()=>[]),cols=Array.from({length:side+1},()=>[]);rows[0].push(0);cols[0].push(0);
  for(let s=1;s<limit;s++){const bit=s&-s,i=31-Math.clz32(bit),t=s^bit;
   widthSum[s]=widthSum[t]+W[i];heightSum[s]=heightSum[t]+H[i];
   if(widthSum[s]<=side)rows[widthSum[s]].push(s);
   if(heightSum[s]<=side)cols[heightSum[s]].push(s);}
  if(rowSet.some(w=>!rows[w].length)||colSet.some(h=>!cols[h].length))continue;
  let rd=ry.map(w=>rows[w]),cd=cx.map(h=>cols[h]),okay=true,maybe=true;
  while(maybe&&okay){maybe=false;
   for(let a=0;a<2&&okay;a++){let domains=a?cd:rd,other=a?rd:cd;
    for(let i=0;i<domains.length;i++){
     const old=domains[i],filtered=old.filter(s=>s===0||other.every((L,j)=>L.some(m=>{const x=s&m;return (a?M[j][i]:M[i][j])?(x!==0&&!(x&(x-1))):x===0;})));
     if(filtered.length===0){okay=false;break;}if(filtered.length<old.length){domains[i]=filtered;maybe=true;}
    }
   }
   for(let a=0;a<2&&okay;a++){const [domains,dim,demand]=a?[cd,d.X,W]:[rd,d.Y,H];for(let i=0;i<n;i++){
      const bit=1<<i;let lo=0,hi=0;for(let j=0;j<domains.length;j++){if(domains[j].some(s=>s&bit))hi+=dim[j].length;if(domains[j].every(s=>s&bit))lo+=dim[j].length;}
      if(lo>demand[i]||hi<demand[i]){okay=false;break;}
   }}
  }
  if(okay){pass.push(orient);if(stop)break;}
 }
 return {free,rank,pass};
}
function rankTightProducts(tiles,board,mask,missing){
 const labels=tiles.flatMap(([k],i)=>(mask>>i)&1?[k]:[]).concat(missing),free=new Set(labels);
 const rows=board.design.map(r=>r.reduce((m,k,i)=>m|((k===0||free.has(k))?1<<i:0),0));
 const cols=board.X.map((_,j)=>rows.reduce((m,row,i)=>m|(((row>>j)&1)<<i),0));
 function independent(vectors){const B=[],selected=[];for(let v of vectors){const original=v;while(v){const p=31-Math.clz32(v);if(B[p])v^=B[p];else{B[p]=v;selected.push(original);break;}}}return selected;}
 const X=independent(rows),Y=independent(cols);if(X.length!==labels.length)return X.length<labels.length;
 function span(basis,bands){const result=Array.from({length:135},()=>[]),seen=[0];for(const base of basis){const n=seen.length;for(let j=0;j<n;j++){
   const v=seen[j]^base;seen.push(v);let size=0;for(let s=v;s;s&=s-1)size+=bands[31-Math.clz32(s&-s)].length;result[size].push(v);
 }}return result;}
 const xs=span(X,board.X),ys=span(Y,board.Y);return labels.every(k=>[k,k+1].some(w=>xs[w].some(x=>ys[2*k+1-w].some(y=>{
   for(let s=y;s;s&=s-1)if((rows[31-Math.clz32(s&-s)]&x)!==x)return false;return true;
 }))));
}
const fixture=JSON.parse(fs.readFileSync(new URL('./seed-and-controls.json',import.meta.url)));
const {tiles,side,missing}=fixture;
const board=arrange(tiles,side),first=checkReleases(tiles,board,9,missing,side);
const candidates=first.good.filter(m=>rankTightProducts(tiles,board,m,missing));
const survivors=candidates.filter(m=>analyseRelease(tiles,board,m,true,missing,side).pass.length);
const counts={subsets:first.tested,mod2:first.rankPass,lineSpans:first.degreePass,rankTight:candidates.length,coupled:survivors.length};
assert.deepEqual(counts,{subsets:1307504,mod2:44624,lineSpans:6849,rankTight:644,coupled:0});
console.log(JSON.stringify(counts));
