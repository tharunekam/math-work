import assert from "node:assert/strict";import fs from "node:fs";import path from "node:path";import {fileURLToPath} from "node:url";
function markedDistanceGraph(n){
 const m=x=>(x%n+n)%n,key=(a,b,c,d)=>((a*n+b)*n+c)*n+d,root=key(1,0,0,1),words=[root],where=new Map([[root,0]]),d=[0],N=[],H=[1];
 for(let i=0;i<words.length;i++){
  let z=words[i];const s=z%n;z=(z-s)/n;const r=z%n;z=(z-r)/n;const q=z%n,p=(z-q)/n;
  const next=[key(p,m(p+q),r,m(r+s)),key(p,m(q-p),r,m(s-r)),key(q,m(-p),s,m(-r)),key(m(-q),p,m(-s),r)];
  let a=[i];for(const t of next){if(!where.has(t)){const h=d[i]+1;where.set(t,words.length);words.push(t);d.push(h);H[h]=(H[h]??0)+1;}a.push(where.get(t));}N.push(a);
 }for(let i=0;i<words.length;i++){let z=words[i];const s=z%n;z=(z-s)/n;const r=z%n;z=(z-r)/n;const q=z%n,p=(z-q)/n;
 for(const t of [key(m(p+r),m(q+s),r,s),key(m(p-r),m(q-s),r,s),key(m(-r),m(-s),p,q),key(r,s,m(-p),m(-q))])N[i].push(where.get(t));}return {n,d,H,N,words};
}
function gradeRouting(g,j,witness=false){
 const {d,N}=g,first=d.indexOf(j),src=[];for(let i=first;i<d.length;i++){src.push(i);if(d[i]===j)src.push(i);}
 const left=new Int32Array(src.length).fill(-1),right=new Int32Array(d.length).fill(-1),dist=new Int32Array(src.length),queue=new Int32Array(src.length);
 let matched=0;
 for(;;){dist.fill(-1);let a=0,b=0,free=false;for(let i=0;i<left.length;i++)if(left[i]<0){queue[b++]=i;dist[i]=0;}
  while(a<b){const i=queue[a++];for(const z of N[src[i]]){const old=right[z];if(old<0)free=true;else if(dist[old]<0){dist[old]=dist[i]+1;queue[b++]=old;}}}
  if(!free)break;
  function extend(i){for(const z of N[src[i]]){const old=right[z];if(old<0||dist[old]===dist[i]+1&&extend(old)){right[z]=i;left[i]=z;return true;}}
    dist[i]=-1;return false;}
  for(let i=0;i<left.length;i++)if(left[i]<0&&extend(i))matched++;
 }
 const deficiency=src.length-matched;
 if(!deficiency)return {pass:true};
 const X=new Set;for(let i=0;i<src.length;i++)if(dist[i]>=0)X.add(src[i]);
 const nb=new Set;let shell=0;for(const v of X){if(d[v]===j)shell++;for(const z of N[v])nb.add(z);}
 if(X.size+shell<=nb.size)throw Error("not a graded Hall witness");
 return {pass:false,deficiency,subset:X.size,shell,closed:nb.size,words:witness?[...X].map(i=>g.words[i]):undefined};
}
const here=path.dirname(fileURLToPath(import.meta.url));
const reference=JSON.parse(fs.readFileSync(path.join(here,"one-step-exterior-census.json"),"utf8"));
let rightFail=0,bilateralFail=0,gradedRightFail=0,gradedBiFail=0;
for(let n=2;n<=70;n++){const g=markedDistanceGraph(n),{d,H,N}=g,k=H.indexOf(Math.max(...H)),ri=H.map(()=>0),bi=H.map(()=>0);
 for(let i=0;i<d.length;i++){const h=d[i];if(N[i].slice(1,5).some(v=>d[v]===h+1))ri[h]++;if(N[i].slice(1).some(v=>d[v]===h+1))bi[h]++;}
 const cases=H.slice(k+1).map((v,i)=>[k+1+i,v,ri[k+i],bi[k+i]]);assert.deepEqual([n,H,cases],reference.boundaries[n-2]);
 for(const [j,h,r,b]of cases){rightFail+=r<h;bilateralFail+=b<h;}
 if(n<=48){const expected=reference.bilateral[n-2];for(const [j,def,x,s,t] of expected[2]){const a=gradeRouting(g,j);assert.deepEqual([a.deficiency??0,a.subset??0,a.shell??0,a.closed??0],[def,x,s,t]);gradedBiFail+=!a.pass;}}
 if(n<=32){g.N=g.N.map(v=>v.slice(0,5));for(const [j,def,x,s,t]of reference.right[n-2][2]){
  const a=gradeRouting(g,j,n===16&&j===12);assert.deepEqual([a.deficiency??0,a.subset??0,a.shell??0,a.closed??0],[def,x,s,t]);gradedRightFail+=!a.pass;
  if(n===16&&j===12)assert.deepEqual(a,reference.n16_witness);
 }}
}
assert.deepEqual([rightFail,bilateralFail,gradedRightFail,gradedBiFail],[29,8,13,11]);console.log(JSON.stringify({rightFail,bilateralFail,gradedRightFail,gradedBiFail}));
