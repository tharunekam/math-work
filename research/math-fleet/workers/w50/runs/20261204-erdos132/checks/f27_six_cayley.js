'use strict';
function replay(){
const q=27,D=Array.from({length:q},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)%3]),mod=x=>(x%3+3)%3,enc=(x,y,z)=>mod(x)+3*mod(y)+9*mod(z);
const mul=(a,b)=>{let [x,y,z]=D[a],[u,v,w]=D[b],c3=y*w+z*v,c4=z*w;return enc(x*u+c3,x*v+y*u+c3+c4,x*w+y*v+z*u+c4)};
const M=D.map((_,a)=>D.map((_,b)=>mul(a,b))),S=D.map(u=>D.map(v=>enc(u[0]-v[0],u[1]-v[1],u[2]-v[2]))),inv=M.map(r=>r.indexOf(1)),pal=[1,3,4,13,20,25],P=new Set(pal);
let gen=0,powers=[];for(let g=2;g<q;g++){let a=1,p=[];do{p.push(a);a=M[a][g]}while(a!==1&&p.length<26);if(p.length===26&&a===1){gen=g;powers=p;break}}
if(!gen)throw Error("generator");
let records=[],checks=0;for(const d of pal){let steps=[];for(let k=1;k<26;k++){let r=powers[k];if(P.has(M[d][S[S[2][r]][inv[r]]]))steps.push(k)}
let T=new Set(steps);for(const k of steps)for(const l of steps){checks++;if(T.has((k-l+26)%26))throw Error("triangle")}
records.push({d,steps})}
return {generator:gen,powers,palette:pal,records,orderedDifferenceChecks:checks,triangles:0}
}
console.log(JSON.stringify(replay()));
