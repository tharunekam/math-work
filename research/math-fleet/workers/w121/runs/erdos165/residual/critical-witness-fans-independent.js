function independentAudit(){
 let patterns=0, fullRanks=0, ambientWitnesses=0, doublePairs=0, independentLifts=0;
 function alpha(adj){
   const n=adj.length;let best=0;
   function go(i,chosen,size){if(size+n-i<=best)return;if(i===n){best=Math.max(best,size);return;}if(!(adj[i]&chosen))go(i+1,chosen|(1<<i),size+1);go(i+1,chosen,size);}
   go(0,0,0);return best;
 }
 function edge(g,x,y){g[x]|=1<<y;g[y]|=1<<x;}
 function check(x,m){if(!x)throw Error(m);}
 for(let r=0;r<=4;r++){
   let pairs=[];for(let i=0;i<r;i++)for(let j=i+1;j<r;j++)pairs.push([i,j]);
   for(let mask=0;mask<4**pairs.length;mask++){
     let F=Array(2+3*r).fill(0),B=Array(r).fill(0);
     const t=i=>2+i,x=i=>2+r+i,y=i=>2+2*r+i;
     edge(F,0,1);for(let i=0;i<r;i++){edge(F,0,x(i));edge(F,1,y(i));edge(F,t(i),x(i));edge(F,t(i),y(i));}
     for(let k=0;k<pairs.length;k++){const [i,j]=pairs[k],a=(mask>>(2*k))&3;if(a&1)edge(F,x(i),y(j));if(a&2)edge(F,x(j),y(i));if(a)edge(B,i,j);}
     patterns++;const b=alpha(B),f=alpha(F);fullRanks++;
     check(f===r+Math.max(1,b),"full rank formula");
     for(let D=0;D<1<<r;D++){
       if(B.some((m,i)=>(D>>i&1)&&(m&D)))continue;
       let lift=0,size=0;
       for(let i=0;i<r;i++){if(D>>i&1){lift|=1<<x(i)|1<<y(i);size+=2;}else{lift|=1<<t(i);size++;}}
       check(F.every((m,i)=>!(lift>>i&1)||!(m&lift)),"explicit lift");
       check(size<=f,"lift rank");independentLifts++;
     }
     if(b<=1){
       // Add one exterior vertex with arbitrary neighborhood, keeping the
       // prescribed witness T and checking actual rank and triangle-freeness.
       for(let N=0;N<1<<F.length;N++){
         if(N&3)continue; // preserve exterior endpoint witness relation
         if(F.some((m,i)=>(N>>i&1)&&(m&N)))continue;
         const G=F.map((m,i)=>m|((N>>i&1)<<F.length)).concat([N]);
         if(alpha(G)!==r+1)continue;
         ambientWitnesses++;
         const T=((1<<r)-1)<<2,slots=[];
         for(let i=0;i<r;i++){
           let P=[];for(let z=2+r;z<G.length;z++)if((G[z]&T)===(1<<t(i)))P.push(z);
           check(P.length===2,"actual double slot");
           slots.push(P);
         }
         for(let i=0;i<r;i++)for(let j=i+1;j<r;j++){
           check((G[x(i)]>>y(j)&1)||(G[x(j)]>>y(i)&1),"ambient cross edge");doublePairs++;
         }
       }
     }
   }
 }
 return {patterns,fullRanks,independentLifts,ambientWitnesses,doublePairs,passed:true};
}
console.log(JSON.stringify(independentAudit(), null, 2));
