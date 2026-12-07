import {published,skeleton,binarySpace} from '../catalogue-extremal-projections/edge-fibres/skeleton.mjs';
import {dot,solve,graphAction,orderOf,compose,liftBlocks,connectedLifts} from '../catalogue-extremal-projections/edge-fibres/binary-lifts.mjs';
import assert from 'node:assert/strict';
import fs from 'node:fs';

function c3ColourProblem(s,group){
 const T=graphAction(s,group),I=T.map((_,i)=>1n<<BigInt(i)),S=compose(T,T),ker=solve(I.map((v,i)=>v^T[i]^S[i]),s.d).basis;
 const apply=x=>T.reduce((a,w,i)=>a|BigInt(dot(w,x))<<BigInt(i),0n),piv=new Map,basis=[],twice=[];
 function add(x){for(let j=s.d-1;j>=0;j--)if(x>>BigInt(j)&1n){if(piv.has(j))x^=piv.get(j);else{piv.set(j,x);return true;}}return false;}
 for(const x of ker)if(add(x)){const y=apply(x);if(!add(y))throw Error('failed F4 basis');basis.push(x);twice.push(y);}
 const mul=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],inv=[0,1,3,2],n=basis.length,canon=v=>{const b=v.find(x=>x);return b?v.map(x=>mul[x][inv[b]]).join(''):'zero';};
 const linear=h=>basis.map((v,i)=>dot(h,v)+2*dot(h,twice[i])),planes=new Map,cond=new Map;for(const [a,b] of s.forms){const A=linear(a),B=linear(b),C=A.map((x,i)=>x^B[i]),Q=[A,B,C],tags=Q.map(canon);if(tags.includes('zero'))return{impossible:true};Q.forEach((q,i)=>planes.set(tags[i],q));cond.set(tags.sort().join('/'),[A,B]);}
 const piv4=new Map,coordinate=[];const mulAdd=(u,v,k)=>{for(let j=0;j<u.length;j++)u[j]^=mul[k][v[j]];};
 function reduce(q){const v=q.slice(),rep=Array(n).fill(0);for(let i=0;i<n;i++)if(v[i]&&piv4.has(i)){const t=v[i],[el,w]=piv4.get(i);mulAdd(v,el,t);mulAdd(rep,w,t);}return[v,rep];}
 function insert(q){const [v,r]=reduce(q),p=v.findIndex(x=>x);if(p<0)return false;r[coordinate.length]^=1;const f=inv[v[p]];piv4.set(p,[v.map(x=>mul[f][x]),r.map(x=>mul[f][x])]);coordinate.push(q);return true;}
 let pairs=0;for(const [A,B] of cond.values()){const u=reduce(A)[0],v=reduce(B)[0];if(canon(u)==='zero'||canon(v)==='zero'||canon(u)===canon(v))continue;
 if(!insert(A)||!insert(B))throw Error('coordinate dependence');pairs++;}
 const supportCount=pairs*2;for(const q of planes.values())insert(q);let used=coordinate.length;
 const unit=j=>Array.from({length:n},(_,i)=>Number(i===j));for(let j=0;j<n;j++)insert(unit(j));
 const lookup=Array.from({length:n},(_,i)=>reduce(unit(i))[1]),rest=[...planes.values()].map(q=>reduce(q)[1]).filter(c=>{const z=c.flatMap((v,j)=>v?[j]:[]);if(z.length===1&&z[0]<used)return false;if(z.length===2&&z[0]<supportCount&&z[0]%2===0&&z[1]===z[0]+1&&c[z[0]]===c[z[1]])return false;return true;});
 return {T,basis,twice,linearDimension:n,pairConstraints:cond.size,hyperplanes:planes.size,pairs,used,lookup,rest,mul};
}

function solveC3Colour(s,m){
 const n=m.linearDimension,cut=2*Math.floor(m.pairs/2),tab=new Uint8Array(65536);for(let i=1;i<65536;i++)tab[i]=tab[i>>>1]^(i&1);
 const par=v=>tab[v&65535]^tab[v>>>16];
 function assignments(start,end){
  let result=[0];for(let k=start;k<end;){let vals=[];
  if(k<2*m.pairs){for(let a=1;a<=3;a++)for(let b=1;b<=3;b++)if(a!==b&&(k!==0||a===1))vals.push(a+4*b);}
  else vals=k<m.used?[1,2,3]:[0,1,2,3];
  const q=[];for(const x of result)for(const v of vals)q.push(x+v*4**(k-start));result=q;k+=k<2*m.pairs?2:1;}return result;}
 const left=assignments(0,cut),right=assignments(cut,n),words=Math.ceil(right.length/32),filter=[];
 function masks(c){let a=0,b=0;for(let i=0;i<c.length;i++)for(let j=0;j<2;j++){const v=m.mul[c[i]][1<<j];if(v&1)a|=1<<(2*i+j);if(v&2)b|=1<<(2*i+j);}return[a,b];}
 function value(z,mask){return par(mask[0]&z)+2*par(mask[1]&z);}
 for(const c of m.rest){const l=masks(c.slice(0,cut)),r=masks(c.slice(cut)),bad=Array.from({length:4},()=>new Uint32Array(words));right.forEach((z,i)=>bad[value(z,r)][i>>>5]|=1<<(i&31));filter.push([l,bad]);}
 const avail=new Uint32Array(words),results=[];
 for(const l of left){avail.fill(0xffffffff);if(right.length%32)avail[words-1]=2**(right.length%32)-1;
 for(const [a,b] of filter){const reject=b[value(l,a)];for(let i=0;i<words;i++)avail[i]&=~reject[i];}
 for(let j=0;j<words;j++){let v=avail[j];while(v){const bit=v&-v;v^=bit;const r=right[32*j+31-Math.clz32(bit)];
 const params=m.lookup.map(c=>value(l,masks(c.slice(0,cut)))^value(r,masks(c.slice(cut))));let X=0n;params.forEach((v,i)=>{if(v&1)X^=m.basis[i];if(v&2)X^=m.twice[i];});
 const Y=m.T.reduce((w,q,i)=>w|BigInt(dot(q,X))<<BigInt(i),0n);
 if(!s.forms.every(([a,b])=>((dot(a,X)&dot(b,Y))^(dot(b,X)&dot(a,Y)))===1))throw Error('false spread');
 liftBlocks(s,X,Y);results.push([X.toString(16),Y.toString(16)]);}}}
 return {left:left.length,right:right.length,comparisons:left.length*right.length,solutions:results};}

function liftActions(s,X,Y,g){
 const D=liftBlocks(s,X,Y),word=(r,e)=>dot(s.coeff[r][e],X)+2*dot(s.coeff[r][e],Y);
 const auts=[];for(const a of [1,2,3])for(const b of [1,2,3])if(a!==b){
  const L=[0,a,b,a^b],R=Array(32).fill(-1),E=Array(15).fill(-1);R[0]=0;
  for(let pass=0;pass<47;pass++)for(const [r,e] of s.V){const h=L[word(r,e)]^word(g.r[r],g.e[e]);if(R[r]>=0&&E[e]<0)E[e]=R[r]^h;if(E[e]>=0&&R[r]<0)R[r]=E[e]^h;}
  if(!s.V.every(([r,e])=>(E[e]^R[r]^L[word(r,e)])===word(g.r[r],g.e[e])))continue;
  const p=Array.from({length:66},(_,x)=>x>=60?60+g.v[x-60]:4*g.e[x>>>2]+(L[x&3]^E[x>>>2]));auts.push(p);
 }
 if(!auts.length)throw Error('missing lifted action');let q=auts[0];while(orderOf(q)!==3){if(orderOf(q)%3)throw Error('wrong lifted order');q=q.map(i=>q[i]);}
 const generators=[1,2].map(g=>Array.from({length:66},(_,x)=>x>=60?x:(x^g))).concat([q]);const tag=b=>b.slice().sort((a,b)=>a-b).join(','),keys=new Set(D.map(tag));
 if(!generators.every(h=>new Set(h).size===66&&D.every(row=>keys.has(tag(row.map(x=>h[x]))))))throw Error('generator invalid');
 const group=[Array.from({length:66},(_,i)=>i)],seen=new Set([group[0].join(',')]);for(let i=0;i<group.length;i++)for(const h of generators){const z=group[i].map(v=>h[v]),k=z.join(',');if(!seen.has(k)){seen.add(k);group.push(z);}}
 return {blocks:D,generators,group:group.length,orders:generators.map(orderOf),groupPerms:group};
}

const model=binarySpace(skeleton(published().blocks));
const g=model.perms.find(h=>orderOf(h.v)===3),problem=c3ColourProblem(model,g),result=solveC3Colour(model,problem);
assert.deepEqual([problem.linearDimension,problem.pairConstraints,problem.hyperplanes,problem.pairs,problem.used,problem.rest.length,result.comparisons,result.solutions.length],[22,35,105,11,22,72,120932352,4]);
const all=new Map();
for(const [j,c] of result.solutions.entries()){
 const [x,y]=c.map(v=>BigInt('0x'+v)),built=liftActions(model,x,y,g),stored=JSON.parse(fs.readFileSync(new URL('direction-design-'+(j+1)+'.json',import.meta.url)));
 assert.deepEqual(built.blocks,stored.blocks);assert.deepEqual(built.generators,stored.generators);assert.equal(built.group,12);
 for(const line of connectedLifts(model,x,y).lines)all.set(line.join('/'),line);
}
assert.equal(all.size,160);const sixth=JSON.parse(fs.readFileSync(new URL('klein-four-design.json',import.meta.url)));
assert([...all.values()].some(line=>line[0]===BigInt('0x'+sixth.coordinates[0])&&line[1]===BigInt('0x'+sixth.coordinates[1])));
assert.deepEqual(liftBlocks(model,...sixth.coordinates.map(v=>BigInt('0x'+v))),sixth.blocks);
console.log(JSON.stringify({GF4Dimension:problem.linearDimension,projectiveHyperplanes:problem.hyperplanes,acceptedC3Planes:result.solutions.length,coordinatePlanes:all.size}));
