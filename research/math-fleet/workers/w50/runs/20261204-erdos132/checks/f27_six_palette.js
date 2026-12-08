'use strict';
function replay(m){
 const q=27,N=q*q,D=Array.from({length:q},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)%3]),mod=x=>(x%3+3)%3,enc=(x,y,z)=>mod(x)+3*mod(y)+9*mod(z);
 const mul=(a,b)=>{let u=D[a],v=D[b],w=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)w[i+j]+=u[i]*v[j];for(let i=4;i>=3;i--){w[i-3]+=w[i];w[i-2]+=w[i]}return enc(...w)};
 const M=D.map((_,a)=>D.map((_,b)=>mul(a,b))),S=D.map(u=>D.map(v=>enc(u[0]-v[0],u[1]-v[1],u[2]-v[2])));
 const key=p=>p.slice().sort((a,b)=>a-b).join(","),frob=x=>M[M[x][x]][x],unseen=new Set();
 function generate(p,s){if(p.length===m){unseen.add(key(p));return}for(let i=s;i<q;i++)generate(p.concat(i),i+1)}generate([],1);
 const palettes=unseen.size,reps=[];
 while(unseen.size){let k=unseen.values().next().value,p=k.split(",").map(Number),o=new Set();for(let f=0;f<3;f++){for(let s=1;s<q;s++)o.add(key(p.map(x=>M[s][x])));p=p.map(frob)}for(let k of o)if(!unseen.delete(k))throw Error("orbit overlap");reps.push({p:k.split(",").map(Number),weight:o.size})}
 let result={field:"F3[t]/(t^3-t-1)",m,palettes,orbits:reps.length,forms:{}};
 for(const name of ["split","anisotropic"]){
 const Q=(x,y)=>name==="split"?M[x][y]:S[M[x][x]][M[2][M[y][y]]];
 const norm=Array.from({length:N},(_,i)=>Q(Math.floor(i/q),i%q)),diff=Array.from({length:N},(_,a)=>Uint8Array.from({length:N},(_,b)=>norm[q*S[Math.floor(a/q)][Math.floor(b/q)]+S[a%q][b%q]]));
 let hist={},records=[],nodes=0;
 for(const {p,weight} of reps){const P=new Set(p),V=Array.from({length:N},(_,i)=>i).filter(i=>P.has(norm[i])),L=V.length,bits=V.map((_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((b,i)=>[b,i])),adj=V.map(a=>V.reduce((m,b,j)=>P.has(diff[a][b])?m|bits[j]:m,0n));let best=[],count=0;
 function search(U,C){count++;if(C.length>best.length)best=C.slice();if(!U)return;let rem=U,order=[],bounds=[],color=0;while(rem){color++;let a=rem;while(a){let b=a&-a,i=idx.get(b);order.push(i);bounds.push(color);rem^=b;a&=~(b|adj[i])}}for(let k=order.length-1;k>=0;k--){if(C.length+bounds[k]<=best.length)return;let i=order[k];search(U&adj[i],C.concat(i));U&=~bits[i]}}
 search((1n<<BigInt(L))-1n,[]);let n=best.length+1,w=[0,...best.map(i=>V[i])];for(let i=0;i<w.length;i++)for(let j=0;j<i;j++)if(!P.has(diff[w[i]][w[j]]))throw Error("witness");hist[n]=(hist[n]||0)+weight;nodes+=count;records.push({palette:p,weight,maximum:n,witness:w,searchNodes:count})
 }
 result.forms[name]={hist,max:Math.max(...Object.keys(hist).map(Number)),nodes,records}
 }return result
}
console.log(JSON.stringify(replay(6)));
