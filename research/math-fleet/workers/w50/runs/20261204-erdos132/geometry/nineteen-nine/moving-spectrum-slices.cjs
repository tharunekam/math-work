'use strict';
const alg=require('./seven-endpoint-distance-algebra.cjs');
const {mixedRows}=require('./ten-core-seven-to-nineteen-nine.cjs');
const {matrix}=require('./seven-core-transversal-index.cjs');
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
function norm(r){let g=0n;for(const v of r){g=gcd(g,v);if(g===1n)break;}if(g>1n)r=r.map(x=>x/g);return r.find(x=>x)<0n?r.map(x=>-x):r;}
function clear(r,b,j){const g=gcd(r[j],b[j]),u=b[j]/g,v=r[j]/g;return norm(r.map((s,i)=>u*s-v*b[i]));}
function echelon(rows,n){const B=Array(n).fill(null);for(let row of rows){let r=norm(row);for(let j=0;j<n;j++)if(B[j]&&r[j])r=clear(r,B[j],j);const p=r.findIndex(v=>v);if(p<0)continue;
 for(let k=0;k<n;k++)if(B[k]?.[p])B[k]=clear(B[k],r,p);B[p]=r;}return B;}
function project(row,B,free){let r=row.map(BigInt);for(let i=0;i<B.length;i++)if(B[i]&&r[i])r=clear(r,B[i],i);return norm(free.map(i=>r[i]));}
function slice(cell,rows){
 const n=cell.source,d=cell.target,SB=echelon(rows,n),rel=SB.filter(Boolean);if(!rel.length)return cell;
 const target=[];for(const r of rel)for(const M of cell.coeff){const v=Array(d).fill(0n);for(let i=0;i<n;i++)if(r[i])for(let j=0;j<d;j++)v[j]+=r[i]*M[i][j];target.push(v);}
 const TB=echelon(target,d),free=SB.map((x,i)=>x?-1:i).filter(i=>i>=0),qfree=TB.map((x,i)=>x?-1:i).filter(i=>i>=0);
 let den=1n;TB.forEach((r,i)=>{if(r)den=den/gcd(den,r[i])*r[i];});const mats=cell.coeff.map(M=>free.map(i=>{
   const s=qfree.map(j=>M[i][j]*den);for(let k=0;k<d;k++)if(TB[k]&&M[i][k]){const v=M[i][k]*(den/TB[k][k]);for(let j=0;j<s.length;j++)s[j]-=v*TB[k][qfree[j]];}return s;
 }));let common=cell.den*den;for(const M of mats)for(const r of M)for(const v of r)common=gcd(common,v);if(!common)common=1n;
 return {source:free.length,target:qfree.length,coeff:mats.map(M=>M.map(r=>r.map(v=>v/common))),den:cell.den*den/common,Ufree:free.map(i=>cell.Ufree[i]),total:cell.total,sourceBasis:SB,sourceFree:free};
}
function saturate(cell){const rounds=[];for(let i=0;i<30;i++){if(!cell.source||!cell.target)break;const next=alg.extraColon(cell);rounds.push([cell.source,cell.target,next.length]);if(!next.length)break;
 cell=slice(cell,next.map(r=>cell.Ufree.map(j=>r[j])));}return {cell,rounds};}
function anchor(word,ambient=null){const W=Array.from(word,Number),n=(1+Math.sqrt(1+8*W.length))/2,q=ambient??(1+Math.max(...W)),order=Array.from({length:q},(_,j)=>j),raw=mixedRows(W,n,true,q),extra=[];let cell;
 for(let h=0;h<12;h++){cell=alg.algebraMatrices(W,order,extra,raw,true);if(!cell.source||!cell.target)break;const next=alg.extraColon(cell);if(!next.length)break;extra.push(...next);}return {cell,A:matrix(W,n),q};
}
function observerRows(state,pins,spokes){
 const w=[];for(let i=0;i<pins.length;i++){for(let j=i+1;j<pins.length;j++)w.push(state.A[pins[i]][pins[j]]);w.push(spokes[i]);}
 return mixedRows(w,pins.length+1,true,state.q).map(r=>project(r,state.cell.basis,state.cell.Ufree)).filter(r=>r.some(v=>v));
}
module.exports={anchor,observerRows,echelon,project,slice,saturate};
