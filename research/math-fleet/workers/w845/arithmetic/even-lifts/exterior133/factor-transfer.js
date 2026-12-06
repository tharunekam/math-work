'use strict';
// Exact integer-factor fiber of a fixed prefix via logarithmic derivatives.
function fiber(words,N,weights,opts={}){
 const budget=opts.budget||1000000,stop=opts.stop||1000,leave=opts.leave||68,hold=opts.hold||0;
 const r=weights.length, ref=weights.map(k=>[1,...Array.from(words[k-1].slice(0,Math.floor(N/k)),x=>x==='+'?1:-1)]);
 if(ref.some((v,i)=>v.length!==Math.floor(N/weights[i])+1))throw Error('short input');
 const target=Array(N+1).fill(0n),active=Array.from({length:N+1},()=>[]);
 for(let i=0;i<r;i++){
   const a=ref[i],k=weights[i],L=[0n];
   for(let j=1;j<a.length;j++){
     let t=BigInt(j*a[j]);for(let d=1;d<j;d++)t+=a[d]===1?-L[j-d]:L[j-d];
     L[j]=t;target[j*k]+=BigInt(k)*t;active[j*k].push([i,j]);
   }
 }
 const a=ref.map(v=>Array(v.length).fill(1)),log=ref.map(v=>Array(v.length).fill(0n));
 const masks=Array.from({length:r+1},(_,k)=>{let o=Array.from({length:2*k+1},()=>[]);
   for(let m=0;m<2**k;m++){let b=0;for(let i=0;i<k;i++)b+=1-2*((m>>i)&1);o[b+k].push(m);}return o;});
 const witness=()=>a.map((v,i)=>v.slice(1).map(x=>x===1?'+':'-').join(''));
 let nodes=0,count=0,best=0,top=null,closed=true;const found=[];
 function go(n,first){
   while(n<=N&&active[n].length===0)n++;
   if(n>N){if(first<=leave){count++;if(found.length<stop)found.push({first,words:witness()});}return;}
   if(nodes>=budget||count>=stop){closed=false;return;}nodes++;
   const list=active[n],k=list.length,off=[];let desired=target[n];
   for(const [i,j]of list){
     let v=0n;for(let h=1;h<j;h++)v+=a[i][h]===1?-log[i][j-h]:log[i][j-h];
     off.push(v);desired-=BigInt(weights[i])*v;
   }
   if(desired%BigInt(n))return;const total=Number(desired/BigInt(n));
   if(Math.abs(total)>k)return;
   for(const mask of masks[k][total+k]){
     let at=first;
     for(const [z,[i,j]]of list.entries()){
       const s=1-2*((mask>>z)&1);a[i][j]=s;log[i][j]=off[z]+BigInt(j*s);
       if(s!==ref[i][j])at=Math.min(at,n);
     }
     if(at<=hold || n>=leave&&at>leave)continue;
     let next=n+1;while(next<=N && active[next].length===0)next++;
     const through=next-1;
     if(at<=leave && through>best){
       best=through;top={first:at,words:a.map((v,i)=>v.slice(1,1+Math.floor(through/weights[i])).map(x=>x===1?'+':'-').join(''))};
     }
     go(next,at);if(!closed)return;
   }
 }
 go(1,N+1);
 return {weights,N,budget,stop,leave,hold,nodes,count,best,top,complete:closed,found};
}
module.exports={fiber};
