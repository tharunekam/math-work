'use strict';
function replay(){
const q=27,N=729,D=Array.from({length:q},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)%3]),mod=x=>(x%3+3)%3,enc=(x,y,z)=>mod(x)+3*mod(y)+9*mod(z);
const mul=(a,b)=>{let [x,y,z]=D[a],[u,v,w]=D[b],c3=y*w+z*v,c4=z*w;return enc(x*u+c3,x*v+y*u+c3+c4,x*w+y*v+z*u+c4)};
const M=D.map((_,a)=>D.map((_,b)=>mul(a,b))),S=D.map(u=>D.map(v=>enc(u[0]-v[0],u[1]-v[1],u[2]-v[2]))),palette=[1,3,4,13,20,25],P=new Set(palette);
const norm=Array.from({length:N},(_,i)=>M[Math.floor(i/q)][i%q]);
const dist=(a,b)=>norm[q*S[Math.floor(a/q)][Math.floor(b/q)]+S[a%q][b%q]];
const V=Array.from({length:N},(_,i)=>i).filter(i=>P.has(norm[i]));let nodes=0,hist={},bad=[],examples={};
function go(C,A){nodes++;if(A.length>=11){const cnt=palette.map(()=>0);for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){let k=palette.indexOf(dist(A[i],A[j]));if(k<0)throw Error("invalid");cnt[k]++;}let rare=cnt.filter(x=>x>0&&x<=A.length).length,key=cnt.slice().sort((x,y)=>x-y).join(",");let o=hist[A.length]??={total:0,minRare:6,profiles:{}};o.total++;o.minRare=Math.min(o.minRare,rare);o.profiles[key]=(o.profiles[key]||0)+1;if(rare<2){bad.push({A,cnt});}else if(!examples[A.length])examples[A.length]={A,cnt};}
if(A.length+C.length<11)return;
for(let i=0;i<C.length;i++){if(A.length+C.length-i<11)break;let a=C[i];go(C.slice(i+1).filter(b=>P.has(dist(a,b))),A.concat(a))}
}go(V,[0]);return {palette,nodes,hist,bad,examples}
}
console.log(JSON.stringify(replay()));
