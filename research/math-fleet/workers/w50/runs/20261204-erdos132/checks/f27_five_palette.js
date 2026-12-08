'use strict';
function replay(){
 const q=27,N=q*q,D=Array.from({length:q},(_,i)=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)%3]);
 const mod=x=>(x%3+3)%3, enc=(x,y,z)=>mod(x)+3*mod(y)+9*mod(z);
 const mul=(a,b)=>{let [x,y,z]=D[a],[u,v,w]=D[b],c3=y*w+z*v,c4=z*w;return enc(x*u+c3,x*v+y*u+c3+c4,x*w+y*v+z*u+c4)};
 const M=D.map((_,a)=>D.map((_,b)=>mul(a,b))),S=D.map((u)=>D.map(v=>enc(u[0]-v[0],u[1]-v[1],u[2]-v[2])));
 const key=p=>p.slice().sort((a,b)=>a-b).join(","),frob=x=>M[M[x][x]][x];
 const unseen=new Set();function generate(p,s){if(p.length===5){unseen.add(key(p));return}for(let i=s;i<q;i++)generate(p.concat(i),i+1)}generate([],1);
 const palettes=unseen.size,reps=[];
 while(unseen.size){let k=unseen.values().next().value,p=k.split(",").map(Number),o=new Set();for(let f=0;f<3;f++){for(let s=1;s<q;s++)o.add(key(p.map(x=>M[s][x])));p=p.map(frob)}for(let k of o)if(!unseen.delete(k))throw Error("orbit overlap");reps.push({p:k.split(",").map(Number),weight:o.size});}
 let result={field:"F3[t]/(t^3-t-1)",palettes,orbits:reps.length,forms:{}};
 for(const name of ["split","anisotropic"]){
  const Q=(x,y)=>name==="split"?M[x][y]:S[M[x][x]][M[2][M[y][y]]];
  const norm=Array.from({length:N},(_,i)=>Q(Math.floor(i/q),i%q));
  const diff=Array.from({length:N},(_,a)=>Uint8Array.from({length:N},(_,b)=>norm[q*S[Math.floor(a/q)][Math.floor(b/q)]+S[a%q][b%q]]));
  let hist={},records=[],nodes=0,indNodes=0,checks=0;
  for(const {p,weight} of reps){const P=new Set(p),V=Array.from({length:N},(_,i)=>i).filter(i=>P.has(norm[i])),L=V.length,bits=V.map((_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((b,i)=>[b,i]));
   const adj=V.map(a=>V.reduce((m,b,j)=>P.has(diff[a][b])?m|bits[j]:m,0n));let best=[],count=0,icount=0;
   function search(U,C){count++;if(C.length>best.length)best=C.slice();if(!U)return;let rem=U,order=[],bounds=[],color=0;while(rem){color++;let a=rem;while(a){let b=a&-a,i=idx.get(b);order.push(i);bounds.push(color);rem^=b;a&=~(b|adj[i])}}for(let k=order.length-1;k>=0;k--){if(C.length+bounds[k]<=best.length)return;let i=order[k];search(U&adj[i],C.concat(i));U&=~bits[i]}}
   search((1n<<BigInt(L))-1n,[]);
   // Independent simple increasing-index recurrence (no color bound).
   function has(k,C){icount++;if(k===0)return true;if(C.length<k)return false;for(let i=0;i<=C.length-k;i++){let v=C[i],next=[];for(let j=i+1;j<C.length;j++){checks++;if(P.has(diff[V[v]][V[C[j]]]))next.push(C[j]);}if(has(k-1,next))return true}return false}
   let all=V.map((_,i)=>i),n=best.length+1;if(has(n,all)||!has(n-1,all))throw Error("recurrence discrepancy");
   const w=[0,...best.map(i=>V[i])];for(let i=0;i<w.length;i++)for(let j=0;j<i;j++)if(!P.has(diff[w[i]][w[j]]))throw Error("witness");
   hist[n]=(hist[n]||0)+weight;nodes+=count;indNodes+=icount;records.push({palette:p,weight,maximum:n,witness:w,searchNodes:count,recurrenceNodes:icount});
  }
  result.forms[name]={hist,max:Math.max(...Object.keys(hist).map(Number)),nodes,indNodes,checks,records};
 }
 return result;
}
console.log(JSON.stringify(replay(),null,2));
