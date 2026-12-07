import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const read=name=>fs.readFileSync(fileURLToPath(new URL(name,import.meta.url)),'utf8');
const rows=read('../models.tsv').trim().split(/\r?\n/).map(line=>line.split(/\s+/));
const configurations=JSON.parse(read('rational-root-rhombus-certificates.json'));
function rationalExtensions(rows, configurations){
const range=n=>Array.from({length:n},(_,i)=>i);
function choose(xs,n){return !n?[[]]:xs.flatMap((v,i)=>choose(xs.slice(i+1),n-1).map(t=>[v,...t]));}

function table(word){let n=(1+Math.sqrt(1+8*word.length))/2,i=0;const M=range(n).map(()=>range(n).map(()=>-1));for(const [a,b] of choose(range(n),2))M[a][b]=M[b][a]=Number(word[i++]);return M;}
function solve(id,input,modulus){
const M=table(rows[id][3]),sites=range(M.length),d=modulus.length;
const zero=Array(d).fill(0),c=n=>[n,...zero.slice(1)],add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(n,a)=>a.map(x=>n*x);
function mul(a,b){let u=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)u[i+j]+=a[i]*b[j];for(let h=u.length-1;h>=d;h--)for(let i=0;i<d;i++)u[h-d+i]-=u[h]*modulus[i];if(!u.every(Number.isSafeInteger))throw Error("exact integer limit");return u.slice(0,d);}
const eq=(a,b)=>a.every((x,i)=>x===b[i]);const sq=a=>mul(a,a);const sign=a=>a.join(',');
const palette=input;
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
return configurations.map(r=>solve(r.id,r.ratios.map(x=>[x]),[0]));}
function complete(rows, scans){
const list=n=>Array.from({length:n},(_,i)=>i);
const cuts=(xs,n)=>n===0?[[]]:xs.flatMap((x,i)=>cuts(xs.slice(i+1),n-1).map(v=>[x,...v]));
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function frac(n,d){if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||!d)throw Error("unsafe rational");const g=gcd(n,d);return [n/g,d/g];}
const eq=(a,b)=>a[0]*b[1]===a[1]*b[0];
return scans.map(scan=>{
const w=scan.root,pal=scan.palette.map(x=>x[0]),n=(1+Math.sqrt(1+8*w.length))/2,N=list(n),m=N.map(()=>N.map(()=>0));let k=0;for(const [a,b] of cuts(N,2))m[a][b]=m[b][a]=pal[+w[k++]];
const determinant=([a,b,c])=>4*m[a][b]*m[a][c]-(m[a][b]+m[a][c]-m[b][c])**2;
let maxLine=0;for(const [a,b] of cuts(N,2))maxLine=Math.max(maxLine,2+N.filter(c=>c!==a&&c!==b&&determinant([a,b,c])===0).length);
const anchors=cuts(N,3).find(t=>determinant(t)>0),[a,b,c]=anchors,A=m[a][b],C=m[a][c],T=A+C-m[b][c],G=determinant(anchors);
const groups=new Map();for(const row of scan.accepted){
let s=row.word.indexOf('4');if(s<0)continue;
const d=row.denominator[0],nu=row.numer.map(v=>v[0]);const D=frac(nu[s],d);if(D[0]<=D[1]*Math.max(...pal))continue;
const key=D.join('/');if(!groups.has(key))groups.set(key,{D,points:[]});
groups.get(key).points.push({word:row.word,den:d,U:A*d+nu[a]-nu[b],V:C*d+nu[a]-nu[c]});
}
const results=[],distributions={};let attempted=0,compatible=0,rareExceptions=0;
for(const group of groups.values()){
const pts=group.points;
const colour=(r)=>{let i=pal.findIndex(x=>x*r[1]===r[0]);return i>=0?i:eq(r,group.D)?4:-1};
const edges=pts.map((x,i)=>pts.map((y,j)=>{let den=x.den*y.den,du=x.U*y.den-y.U*x.den,dv=x.V*y.den-y.V*x.den;return colour(frac(C*du*du-T*du*dv+A*dv*dv,G*den*den));}));
for(const chosen of cuts(list(pts.length),11-n)){
attempted++;const extra=cuts(chosen,2).map(([i,j])=>edges[i][j]);if(extra.includes(-1))continue;compatible++;
const all=w+chosen.map(i=>pts[i].word).join('')+extra.join('');
if(all.length!==55)throw Error("wrong number of pairs");const hist=list(5).map(x=>Array.from(all).filter(y=>+y===x).length);const rare=hist.filter(v=>v>0&&v<=11).length;if(rare<=1)rareExceptions++;
const key=hist.join(',');distributions[key]=(distributions[key]||0)+1;results.push({spokes:chosen.map(i=>pts[i].word),D:group.D,extra,hist,rare});}
}
return {id:scan.id,n,max_collinear:maxLine,complete_old_anchor_coverage:maxLine<n-2,ratios:pal,all_spokes:scan.accepted.length,eligible: [...groups.values()].map(g=>({D:g.D,points:g.points.length})),attempted,compatible,rareExceptions,distributions,results};
});}
const scans=rationalExtensions(rows,configurations);
console.log(JSON.stringify(complete(rows,scans),null,2));
