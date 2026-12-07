import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const rows=fs.readFileSync(fileURLToPath(new URL('../models.tsv',import.meta.url)),'utf8').trim().split(/\r?\n/).map(s=>s.split(/\s+/));
function relations(word){
const n=(1+Math.sqrt(1+8*word.length))/2;const ids=Array.from({length:n},(_,i)=>i);const M=ids.map(()=>ids.map(()=>-1));let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)M[i][j]=M[j][i]=+word[k++];const out=[];const c=Math.max(...M.flat())+1;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){if(a>=u||new Set([a,b,u,v]).size<4)continue;if(![M[a][v],M[b][u],M[b][v]].every(x=>x===M[a][u]))continue;for(let p=0;p<n;p++){let z=Array(c).fill(0);for(const [sign,i,j] of [[1,a,p],[1,b,p],[-1,u,p],[-1,v,p],[-1,a,a],[-1,b,a],[1,u,a],[1,v,a]])if(i!==j)z[M[i][j]]+=sign;if(z.some(Boolean))out.push({sites:[a,b,u,v,p],coeff:z});}}
return {relations:out,M};
}
function projectiveRanks(rows, data){
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r;}return a;};
function prim(a){let g=0n;for(let x of a){g=gcd(g,x);if(g===1n)break;}if(!g)return a;const first=a.find(x=>x!==0n);if(first<0n)g=-g;return g===1n?a:a.map(x=>x/g);}
const ids=n=>Array.from({length:n},(_,i)=>i);
const comb=(a,k)=>!k?[[]]:a.flatMap((v,i)=>comb(a.slice(i+1),k-1).map(s=>[v,...s]));
const mono=(k,d,lo=0)=>d===0?[0]:ids(k-lo).flatMap(t=>mono(k,d-1,lo+t).map(m=>m+8**(lo+t)));
function solve(row){
const w=rows[row.id][3],k=row.k,n=row.n,vs=ids(n),cs=ids(k),mons=[0,1,2,3].map(d=>mono(k,d)),idx=mons.map(ms=>new Map(ms.map((x,i)=>[x,i]))),S=mons.map(ms=>Array(ms.length).fill(null));
const spaces=mons.map(ms=>Array(ms.length).fill(0));
function eliminate(a,v,r,piv){return prim(a.map((x,j)=>piv*x-v*r[j]));}
function reduce(a,B){for(let i=0;i<a.length;i++)if(a[i]&&B[i])a=eliminate(a,a[i],B[i],B[i][i]);return a;}
function insert(a,B){a=reduce(a.map(BigInt),B);const j=a.findIndex(x=>x!==0n);if(j<0)return false;B[j]=prim(a);return true;}
function product(u,v,d){let z=spaces[d+1].map(BigInt);for(let i=0;i<k;i++)if(u[i])for(let j=0;j<v.length;j++)if(v[j])z[idx[d+1].get(8**i+mons[d][j])]+=BigInt(u[i])*BigInt(v[j]);return z;}
const M=vs.map(()=>vs.map(()=>spaces[1].slice()));let count=0;for(const [a,b] of comb(vs,2)){let v=spaces[1].slice();v[+w[count++]]=1;M[a][b]=M[b][a]=v;}
const dots=vs.map(i=>vs.map(j=>cs.map(c=>M[0][i][c]+M[0][j][c]-M[i][j][c])));
const triples=comb(vs.slice(1),3);for(let ai=0;ai<triples.length;ai++)for(let bi=ai;bi<triples.length;bi++){
const a=triples[ai],b=triples[bi],d=spaces[3].slice();
for(const [q,r,s,sign] of [[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[1,0,2,-1],[2,1,0,-1]]){
const L=dots[a[0]][b[q]],V=dots[a[1]][b[r]],W=dots[a[2]][b[s]];
for(let i=0;i<k;i++)if(L[i])for(let j=0;j<k;j++)if(V[j])for(let h=0;h<k;h++)if(W[h])d[idx[3].get(8**i+8**j+8**h)]+=sign*L[i]*V[j]*W[h];}
insert(d,S[3]);}
const rr=relations(w).relations;for(const r of rr)insert(r.coeff,S[1]);
const vars=cs.map(i=>cs.map(j=>+(i===j))); const cuts=[...vars,...comb(vars,2).map(([a,b])=>a.map((v,j)=>v-b[j]))];
let changed=true,rounds=0;while(changed){changed=false;rounds++;
for(const d of [1,2])for(const v of vars)for(const r of S[d].filter(Boolean))if(insert(product(v,r,d),S[d+1]))changed=true;
for(const d of [3,2])for(const factor of cuts){
const B=Array(mons[d].length).fill(null),tails=Array(mons[d].length).fill(null);
for(let j=0;j<mons[d-1].length;j++){let a=product(factor,ids(mons[d-1].length).map(i=>+(i===j)),d-1),coef=ids(mons[d-1].length).map(i=>+(i===j));
coef=coef.map(BigInt);
for(let k=0;k<a.length;k++)if(a[k]&&S[d][k]){let old=S[d][k],u=old[k],v=a[k];let joined=prim([...a.map((x,i)=>x*u-v*old[i]),...coef.map(x=>x*u)]);coef=joined.slice(a.length);a=joined.slice(0,a.length);}
for(let i=0;i<a.length;i++)if(a[i]&&B[i]){const x=a[i],p=B[i][i];let joined=prim([...a.map((v,j)=>p*v-x*B[i][j]),...coef.map((v,j)=>p*v-x*tails[i][j])]);coef=joined.slice(a.length);a=joined.slice(0,a.length);}
let k=a.findIndex(x=>x!==0n);
if(k<0){if(insert(coef,S[d-1]))changed=true;}else {B[k]=a;tails[k]=coef;}}

}}
for(const B of S)for(let j=B.length-1;j>=0;j--)if(B[j])for(let i=0;i<j;i++)if(B[i]&&B[i][j])B[i]=eliminate(B[i],B[i][j],B[j],B[j][j]);
return {id:row.id,n,k,rounds,quotient:[1,2,3].map(d=>S[d].filter(v=>v===null).length),linear:S[1].filter(Boolean),quadratic:S[2].filter(Boolean),cubic:S[3].filter(Boolean)};}
return JSON.parse(JSON.stringify(data.map(solve),(k,v)=>typeof v==="bigint"?v.toString():v));}
const roots=rows.filter(([i,tag,n])=>tag==='K'&&Number(n)>=6).map(([id,_,n,w])=>({id:Number(id),n:Number(n),k:Math.max(...[...w].map(Number))+1}));
console.log(JSON.stringify(projectiveRanks(rows,roots)));
