/** Independent integer-coordinate replay for soft seed relations.
 * Scores one broken pair if its original directed relations fail (all mode),
 * or if none survives (any mode). No constraint on displacement is imposed.
 */
export function verifySeedOrders(pack,library){
 let random=0x59e124,positive=0,negative=0,changed=0,searchNodes=0;
 const rnd=n=>{random=(Math.imul(random,1664525)+1013904223)>>>0;return (random>>>7)%n;};
 const sep=(a,b)=>[a[1]+a[3]<=b[1],b[1]+b[3]<=a[1],a[2]+a[4]<=b[2],b[2]+b[4]<=a[2]];
 function compare(pose,base,mode){
   const before=sep(...base),now=sep(...pose);
   if(!before.some(Boolean))return 0;
   return Number(mode==='all'?before.some((b,i)=>b&&!now[i]):!before.some((b,i)=>b&&now[i]));
 }
 function brute(S,dims,seed,mode,K){
   const poses=[];let calls=0;
   if(dims.reduce((s,p)=>s+p[1]*p[2],0)>S*S)return false;
   function go(i,score){
     calls++;if(i===dims.length)return true;const [,a,b]=dims[i];
     for(const [w,h] of a===b?[[a,b]]:[[a,b],[b,a]])for(let y=0;y<=S-h;y++)for(let x=0;x<=S-w;x++){
       const p=[i,x,y,w,h];let next=score,fit=true;
       for(const q of poses){
         if(!sep(p,q).some(Boolean)){fit=false;break;}
         next+=compare([p,q],[seed[i],seed[q[0]]],mode);if(next>K){fit=false;break;}
       }
       if(fit){poses.push(p);if(go(i+1,next))return true;poses.pop();}
     }
     return false;
   }
   const ok=go(0,0);searchNodes+=calls;return ok;
 }
 for(let sample=0;sample<100;sample++){
   const S=3+rnd(4),parts=[[S,S]],steps=2+rnd(4);
   for(let q=0;q<steps;q++){
     const i=rnd(parts.length),[a,b]=parts[i],axes=[[a,b,false],[b,a,true]].filter(([s])=>s>1);
     if(!axes.length)continue;const [u,v,swap]=axes[rnd(axes.length)],k=1+rnd(u-1);
     parts.splice(i,1,...[k,u-k].map(t=>swap?[v,t]:[t,v]));
   }
   const dims=parts.map(([a,b],i)=>[i,Math.min(a,b),Math.max(a,b)]),seed=dims.map(([i,a,b])=>{
     const [w,h]=rnd(2)?[a,b]:[b,a];return [i,rnd(S-w+1),rnd(S-h+1),w,h];
   });
   if(sample%4===0&&dims[0][1]<dims[0][2]&&dims[0][1]+1<=S){
     // Vary the seed without changing the independent placement model.
     seed[0][1]=S-seed[0][3];seed[0][2]=S-seed[0][4];
   }
   for(const mode of ['all','any']){
     let previously=null;
     for(const K of [0,1,2]){
       const expected=brute(S,dims,seed,mode,K),r=pack(S,dims,library,{seedOrder:{tiles:seed,mode,maxBroken:K},limitMs:6000,maxModels:10000});
       if(r.status!==(expected?'SAT':'UNSAT'))throw Error('seed relation test disagrees '+JSON.stringify({S,dims,seed,mode,K,r,expected}));
       if(expected){
         positive++;if(previously===false)changed++;
         let score=0;for(let i=0;i<dims.length;i++)for(let j=0;j<i;j++)score+=compare([r.tiles[i],r.tiles[j]],[seed[i],seed[j]],mode);
         if(score>K)throw Error('returned placement violates seed budget');
       }else negative++;
       previously=expected;
     }
   }
 }
 return {tests:positive+negative,positive,negative,transitionsToSAT:changed,bruteNodes:searchNodes};
}
