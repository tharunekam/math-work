'use strict';
function highChecker(n=15){
 const N=1<<n,pop=new Uint8Array(N),idx=b=>31-Math.clz32(b),all=N-1;
 for(let i=1;i<N;i++)pop[i]=1+pop[i&(i-1)];
 const link=Array.from({length:n},()=>new Int32Array(n));
 function domains(word,B){
   link.forEach(a=>a.fill(0));let pos=0;
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
     if(word.charCodeAt(pos++)===49){link[i][j]|=1<<k;link[i][k]|=1<<j;link[j][i]|=1<<k;link[j][k]|=1<<i;link[k][i]|=1<<j;link[k][j]|=1<<i;}
   }
   const groups=Array.from({length:B+1},()=>[]);
   for(let v=0;v<n;v++){
     const adj=link[v];
     function row(mask,avail,need,c){
       if(!need){groups[c].push((v<<15)|mask);return;}
       while(pop[avail]>=need){
         const b=avail&-avail;avail-=b;const next=c+pop[mask&adj[idx(b)]];
         if(next<=B)row(mask|b,avail,need-1,next);
       }
     }
     row(0,all^(1<<v),6,0);
   }return groups;
 }
 function choice(groups,B){
   const flags=groups.flat(),C=new Uint8Array(flags.length),hi=new Uint32Array(B+1);
   let t=0;groups.forEach((g,c)=>{C.fill(c,t,t+g.length);t+=g.length;hi[c]=t;});
   const vs=new Uint8Array(flags.length),ms=new Uint16Array(flags.length),chosen=new Uint32Array(4);
   flags.forEach((f,i)=>{vs[i]=f>>15;ms[i]=f&32767;});
   let nodes=0;
   function visit(i,left,b,centres){
     const limit=hi[Math.floor(b/left)];
     outer:for(let j=i;j<limit;j++){const v=vs[j],m=ms[j];if(centres>>v&1)continue;
       for(let k=0;k<4-left;k++){const q=chosen[k];if((ms[q]>>v&1)&&(m>>vs[q]&1))continue outer;}
       chosen[4-left]=j;nodes++;if(left===1||visit(j+1,left-1,b-C[j],centres|1<<v))return true;
     }return false;
   }
   const ok=visit(0,4,B,0);return {nodes,rows:ok?Array.from(chosen,i=>[vs[i],ms[i],C[i]]):null};
 }
 return {domains,choice};
}module.exports=highChecker;
