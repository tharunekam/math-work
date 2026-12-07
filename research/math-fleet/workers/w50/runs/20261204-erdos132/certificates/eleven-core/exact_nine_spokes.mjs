import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const rows=fs.readFileSync(fileURLToPath(new URL('../models.tsv',import.meta.url)),'utf8').trim().split(/\r?\n/).map(s=>s.split(/\s+/));
function scanRoots(rows){
const range=n=>Array.from({length:n},(_,i)=>i);
function choose(xs,n){return !n?[[]]:xs.flatMap((v,i)=>choose(xs.slice(i+1),n-1).map(t=>[v,...t]));}
const root9=rows[5522][3];
function table(word){let n=(1+Math.sqrt(1+8*word.length))/2,i=0;const M=range(n).map(()=>range(n).map(()=>-1));for(const [a,b] of choose(range(n),2))M[a][b]=M[b][a]=Number(word[i++]);return M;}
function solve(id,input,modulus){
const M=table(rows[id][3]),sites=range(M.length),d=modulus.length;
const zero=Array(d).fill(0),c=n=>[n,...zero.slice(1)],add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(n,a)=>a.map(x=>n*x);
function mul(a,b){let u=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)u[i+j]+=a[i]*b[j];for(let h=u.length-1;h>=d;h--)for(let i=0;i<d;i++)u[h-d+i]-=u[h]*modulus[i];if(!u.every(Number.isSafeInteger))throw Error("exact integer limit");return u.slice(0,d);}
const eq=(a,b)=>a.every((x,i)=>x===b[i]);const sq=a=>mul(a,a);const sign=a=>a.join(',');
let palette=input;if(id===5522){const q=[0,1,0];const step=[zero,q];for(let j=2;j<=4;j++){step.push(sub(add(scale(2,q),mul(sub(c(2),q),step.at(-1))),step.at(-2)));}const cycle=[0];let prev=-1;for(let ii=1;ii<9;ii++){let u=cycle.at(-1),v=sites.find(v=>v!==prev&&M[u][v]===1);cycle.push(v);prev=u;}palette=range(4).map(k=>step[[1,2,3,4].find(j=>M[cycle[0]][cycle[j]]===k)]);}
const dist=(i,j)=>i===j?zero:palette[M[i][j]];
let accepted=new Map(),stats={noncollinear:0,collinear:0,old_triples:0,old_consistent:0,new_circumcenters:0,coincident:0,multiple_new:0},witnesses=[];
for(const [a,b,h] of choose(sites,3)){
const A=dist(a,b),C=dist(a,h),T=sub(add(A,C),dist(b,h)),G=sub(scale(4,mul(A,C)),sq(T));
if(eq(G,zero)){stats.collinear++;continue;}stats.noncollinear++;
const basis=sites.map(p=>{const Y=dist(a,p);return [mul(G,Y),sub(add(A,Y),dist(b,p)),sub(add(C,Y),dist(h,p))];});
const old=palette.map(p=>mul(G,p));
function realize(U,V,r0,which){
const S=add(sub(mul(C,sq(U)),mul(T,mul(U,V))),mul(A,sq(V)));
if(which==='old'&&!eq(S,old[r0]))return;
if(which==='old')stats.old_consistent++;else stats.new_circumcenters++;
const alpha=sub(scale(2,mul(C,U)),mul(T,V)),beta=sub(scale(2,mul(A,V)),mul(T,U));
const numer=basis.map(([Y,W,Z])=>sub(sub(add(S,Y),mul(alpha,W)),mul(beta,Z)));
if(numer.some(n=>eq(n,zero))){stats.coincident++;return;}
const colours=numer.map(n=>old.findIndex(p=>eq(n,p)));const fresh=Array.from(new Set(numer.filter((x,i)=>colours[i]<0).map(sign)));
if(fresh.length>1){stats.multiple_new++;return;}const word=colours.map(n=>n<0?4:n).join('');if(!accepted.has(word))accepted.set(word,{word,anchor:[a,b,h],type:which,numer,denominator:G});}
realize(A,C,-1,'circumcenter');
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++){stats.old_triples++;realize(add(A,sub(palette[i],palette[j])),add(C,sub(palette[i],palette[k])),i,'old');}
}return {id,root:rows[id][3],palette,modulus,stats,accepted:[...accepted.values()].sort((a,b)=>a.word.localeCompare(b.word))};}
return [solve(5521,[[7],[3],[1],[4]],[0]),solve(5522,null,[-3,9,-6]),solve(5523,[[4,-1],[2,0],[1,0],[0,1]],[1,-4]),solve(5524,[[3],[7],[4],[1]],[0])];}
console.log(JSON.stringify(scanRoots(rows),null,2));
