#!/usr/bin/env node
'use strict';
function signedMaskTable(limit){
 const N=256,INF=10000,enc=(a,b,u,v)=>((a*4+b)*4+u)*4+v,pop=[0,1,1,2];
 function charge(a,b,u,v){let q=0;for(const bit of [1,2]){if(a&bit)q-=+(b!==3||!(u&bit)||!(v&bit));else q+=+(b!==0||!!(u&bit)||!!(v&bit));}return q;}
 const R=Array.from({length:N},()=>[]);for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<4;u++)for(let v=0;v<4;v++){
 const z=enc(a,b,u,v);for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 const lo=charge(a,b,u,f)+charge(b,a,v,c);R[z].push([enc(c,d,b,e),enc(e,f,d,a),lo]);}}
 const alloc=()=>Array.from({length:N},()=>new Int16Array(limit+1).fill(INF));let tab=alloc();
 // Zero high support on base half-tree: outside translation inputs may create exterior vertices on its root edge.
 for(let u=0;u<4;u++)for(let v=0;v<4;v++)tab[enc(0,0,u,v)][0]=pop[u]+pop[v];
 let it=0;for(;it<limit+10;it++){const E=alloc();let ch=0;
 for(let z=0;z<N;z++){const p=z>>4,h=pop[p>>2]+pop[p%4],row=E[z];for(const [i,j,c]of R[z]){
 for(let x=0;x+h<=limit;x++){const l=tab[i][x];if(l===INF)continue;for(let y=0;y+x+h<=limit;y++){const r=tab[j][y];if(r===INF)continue;const s=l+r+c;if(s<row[h+x+y])row[h+x+y]=s;}}}
 for(let i=0;i<=limit;i++)if(row[i]!==tab[z][i])ch++;}
 tab=E;if(!ch)break;}if(it===limit+10)throw Error('mask closure');
 return {tab,R,charge,enc,pop,it};
}
const I=[1,0,0,1],S=[0,1,-1,0],T=e=>[1,e,0,1],m=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]],iv=a=>[a[3],-a[1],-a[2],a[0]],neg=a=>a.map(x=>-x),rho=a=>[a[0],-a[1],-a[2],a[3]],flip=(v,s)=>s?((v&1)<<1)|((v&2)>>1):v;
const signed=(a,x)=>[(a&1)?x:null,(a&2)?neg(x):null].filter(Boolean),key=A=>A.map(String).sort().join(';');
function child(sign,t){const X=m(sign<0?neg(S):S,T(t)),Y=m(X,S),Z=m(Y,T(t)),Q=T(-t);return [X,Z,String(m(Z,S))===String(Q)?1:-1];}
function visit(data,target,process,exclusive=0){
 const {tab,R,charge,enc,pop}=data,memo=new Map;
 function rec(z,k,cost,t,sign){const mk=[z,k,cost,t,sign].join('/');if(memo.has(mk))return memo.get(mk);
 const a=z>>6,b=(z>>4)%4,u=(z>>2)%4,v=z%4,h=pop[a]+pop[b],W=new Map;
 if(tab[z][k]>cost)return [];if(k===0)return cost===tab[z][k]?[[]]:[];
 if(a===0&&b===0&&u===0&&v===0)return [];
 const [X,Z,sg]=child(sign,t);
 for(const [i,j,q]of R[z])for(let x=0;x+h<=k;x++){const y=k-h-x;for(let p=tab[i][x];p<=cost-q-tab[j][y];p++)
 for(const L of rec(i,x,p,-t,1))for(const H of rec(j,y,cost-q-p,-t,sg)){
 const A=[...signed(a,I),...signed(b,sign<0?neg(S):S),...L.map(v=>m(X,v)),...H.map(v=>m(Z,v))];W.set(key(A),A);}}
 const out=[...W.values()];memo.set(mk,out);return out;}
 const all=new Set;for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 const half=(target-pop[a]-pop[b])/2;if(!Number.isInteger(half)||half<0)continue;
 for(let kind=0;kind<2;kind++)for(let eps=0;eps<2;eps++){
 if(kind===0?(flip(a,eps)!==a||flip(b,1-eps)!==b):flip(a,eps)!==b)continue;
 const q=kind?2*charge(b,a,c,e):charge(a,b,flip(f,eps),f)+charge(b,a,flip(c,1-eps),c);
 const i=kind?enc(c,d,b,flip(d,eps)):enc(c,d,b,e),j=kind?enc(e,f,b,flip(f,1-eps)):enc(e,f,d,a);
 const [X,Z,sg]=child(1,1);for(let l=0;l<=half;l++)for(let p=tab[i][l];2*(p+tab[j][half-l])+q<exclusive;p++)for(let v=tab[j][half-l];2*(p+v)+q<exclusive;v++){
 for(const L of rec(i,l,p,-1,1))for(const H of rec(j,half-l,v,kind?1:-1,kind?1:sg)){
 const F=[...L.map(g=>m(X,g)),...H.map(g=>m(kind?child(1,-1)[0]:Z,g))],mirror=g=>{let z=rho(g);if(kind)z=m(S,z);return eps?neg(z):z;};
 const A=[...signed(a,I),...signed(b,S),...F,...F.map(mirror)];if(new Set(A.map(String)).size!==target)throw Error('wrong signed reconstruction');const id=key(A);if(!all.has(id)){all.add(id);process(A);}
 }}}}return all.size;}
const neighbors=x=>[S,neg(S),T(1),T(-1)].map(y=>m(x,y)),maxAbs=A=>A.reduce((z,x)=>Math.max(z,...x.map(Math.abs)),0);
function inspect(F){
 const W=new Set(F.map(String)),O=new Map(F.flatMap(neighbors).filter(a=>!W.has(String(a))).map(a=>[String(a),a])),P=new Set([...W,...O.keys()]);
 const charge=O.size-F.filter(x=>neighbors(x).some(y=>!W.has(String(y)))).length;
 const split=F.filter(x=>!W.has(String(neg(x)))),ans={charge,fibers:split.length,bound:2*maxAbs(F),admissible:false,whole:false};
 if(charge>=0||[...O.values()].some(v=>neighbors(v).every(w=>P.has(String(w)))))return ans;
 if(split.length>4)return ans;
 if(split.length&&split.some(x=>x[0]!==split[0][0]||x[2]!==split[0][2]))return ans;
 ans.admissible=true;if(!split.length){ans.whole=true;return ans;}
 const base=iv(split[0]),A=F.map(x=>m(base,x)),invA=A.map(b=>iv(b).map(t=>4*t)),need=new Set(invA.map(String));
 for(const b of split){const k=m(base,b)[1],H=[2,-k,0,2],Z=A.map(g=>m(m(H,g),H));
 ans.bound=Math.max(ans.bound,maxAbs(Z)+maxAbs(invA));if(Z.every(x=>need.has(String(x))))ans.whole=true;}
 return ans;
}
function verifyOne(data,n){
 let bound=0,small=10000;const whole={},counts={};
 const total=visit(data,n,F=>{const z=inspect(F);bound=Math.max(bound,z.bound);if(!z.admissible)return;small=Math.min(small,z.charge);const k=[z.fibers,z.charge].join('/');counts[k]=(counts[k]||0)+1;if(z.whole)whole[k]=(whole[k]||0)+1;});
 return {n,total,worst:small===10000?0:small,counts,whole,bound};}
module.exports={signedMaskTable,verifyOne};
if(require.main===module){const assert=require('node:assert/strict'),fs=require('node:fs'),D=signedMaskTable(18),res=[];
 for(const n of [32,33,34,35])res.push(verifyOne(D,n));
 assert.equal(visit(D,11,()=>{},2),0);
 const expect=[[32,9184,-4,60],[33,8828,-1,44],[34,42606,-4,87],[35,28788,-4,44]];assert.deepEqual(res.map(x=>[x.n,x.total,x.worst,x.bound]),expect);
 assert.deepEqual(res.map(x=>x.whole),[{'0/-2':12,'0/-4':4},{},{'0/-4':4},{}]);
 const csv=fs.readFileSync('../enumeration/signed-sphere-polynomials-2-1024.csv','utf8').trim().split('\n').slice(1).map(x=>x.split(',').map(Number)),bad=[];
 for(const [n,...g]of csv){if(n>=292)continue;let u=0;for(let d=g.length-1;d>0;d--){u+=g[d];if(u>35)break;if(g[d]>g[d-1])bad.push([n,d,u,g[d-1],g[d]]);}}
 assert.deepEqual(bad,[[2,1,5,1,2],[3,3,10,9,10],[3,2,19,4,9],[3,1,23,1,4],[4,3,33,10,14]]);
 console.log(JSON.stringify({res,bad}));}