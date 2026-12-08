'use strict';
function replay(){
const q=27,N=729,D=Array.from({length:q},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)%3]),mod=x=>(x%3+3)%3,enc=(x,y,z)=>mod(x)+3*mod(y)+9*mod(z);
const mul=(a,b)=>{let [x,y,z]=D[a],[u,v,w]=D[b],c3=y*w+z*v,c4=z*w;return enc(x*u+c3,x*v+y*u+c3+c4,x*w+y*v+z*u+c4)};
const M=D.map((_,a)=>D.map((_,b)=>mul(a,b))),S=D.map(u=>D.map(v=>enc(u[0]-v[0],u[1]-v[1],u[2]-v[2]))),inv=M.map(row=>row.indexOf(1)),cube=x=>M[M[x][x]][x];
const k=p=>p.slice().sort((a,b)=>a-b).map(x=>x.toString().padStart(2,"0")).join(","),reps=new Map();let normalized=0;
function gen(p,s){if(p.length===6){normalized++;let v=p.slice(),best=null;for(let f=0;f<3;f++){for(const a of v){let w=v.map(x=>M[inv[a]][x]),z=k(w);if(best===null||z<best)best=z}v=v.map(cube)}reps.set(best,best.split(",").map(Number));return}for(let i=s;i<q;i++)gen(p.concat(i),i+1)}gen([1],2);
const expected=k([1,3,4,13,20,25]),out={normalized,orbits:reps.size,exception:expected,forms:{}};
for(const name of ["split","anisotropic"]){
const Q=(x,y)=>name==="split"?M[x][y]:S[M[x][x]][M[2][M[y][y]]],norm=Array.from({length:N},(_,i)=>Q(Math.floor(i/q),i%q)),dist=(a,b)=>norm[q*S[Math.floor(a/q)][Math.floor(b/q)]+S[a%q][b%q]];
let nodes=0,checked=0,exceptions=[];
for(const [key,p] of reps){const P=new Set(p),V=Array.from({length:N},(_,i)=>i).filter(i=>P.has(norm[i])),adj=V.map(a=>V.map(b=>P.has(dist(a,b))));
function has(n,C){nodes++;if(n===0)return true;if(C.length<n)return false;for(let i=0;i<=C.length-n;i++){const a=C[i],next=C.slice(i+1).filter(b=>adj[a][b]);if(has(n-1,next))return true}return false}
const all=V.map((_,i)=>i);if(has(9,all)){if(name!=="split"||key!==expected)throw Error("unexpected large clique "+key);if(!has(12,all)||has(13,all))throw Error("exception maximum");exceptions.push(p)}checked++;
}
out.forms[name]={checked,nodes,exceptions};
}
if(reps.size!==2966||out.forms.split.exceptions.length!==1||out.forms.anisotropic.exceptions.length)throw Error("coverage");
const p=[1,3,4,13,20,25],P=new Set(p),norm=Array.from({length:N},(_,i)=>M[Math.floor(i/q)][i%q]),dist=(a,b)=>norm[q*S[Math.floor(a/q)][Math.floor(b/q)]+S[a%q][b%q]];
let triples=0,triangles=0,degreeHist={};
for(const d of p){let L=Array.from({length:N},(_,i)=>i).filter(i=>norm[i]===d);for(let i=0;i<L.length;i++){let degree=0;for(let j=0;j<L.length;j++)if(P.has(dist(L[i],L[j])))degree++;degreeHist[degree]=(degreeHist[degree]||0)+1;for(let j=i+1;j<L.length;j++)for(let l=j+1;l<L.length;l++){triples++;if([dist(L[i],L[j]),dist(L[i],L[l]),dist(L[j],L[l])].every(x=>P.has(x)))triangles++;}}}
if(triangles)throw Error("exception star");out.star={triples,triangles,degreeHist};return out
}
console.log(JSON.stringify(replay()));
