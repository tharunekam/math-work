// The two allowed orientation tables for each finite-field norm (see the exhaustive audit).
export const tables = [{"digits":[1,4,7,8,22,23],"models":[[[1,11,1,19,1,7],[11,2,7,2,19,2],[0,0,1,0,0,2],[1,2,0,0,0,0],[0,0,0,2,1,0]],[[1,15,1,23,1,27],[15,2,27,2,23,2],[1,2,0,2,1,0],[1,2,1,0,0,2],[0,0,1,2,1,2]]]},{"digits":[5,12,13,17,18,20],"models":[[[1,1,1,11,19,7],[7,19,11,2,2,2],[1,0,0,0,0,2],[0,0,1,2,0,0],[0,1,0,0,2,0]],[[1,1,1,15,23,27],[27,23,15,2,2,2],[0,1,1,2,2,0],[1,0,1,2,0,2],[1,1,0,0,2,2]]]},{"digits":[6,9,10,15,21,24],"models":[[[1,1,11,1,19,7],[7,19,2,11,2,2],[1,0,0,0,0,2],[0,0,2,1,0,0],[0,1,0,0,2,0]],[[1,1,15,1,23,27],[27,23,2,15,2,2],[0,1,2,1,2,0],[1,0,2,1,0,2],[1,1,0,0,2,2]]]},{"digits":[2,3,11,14,16,19],"models":[[[1,11,19,1,7,1],[11,2,2,7,2,19],[0,0,0,1,2,0],[1,2,0,0,0,0],[0,0,2,0,0,1]],[[1,15,23,1,27,1],[15,2,2,27,2,23],[1,2,2,0,0,1],[1,2,0,1,2,0],[0,0,2,1,2,1]]]}];
const mod=x=>(x%5+5)%5;
function feasible(component,edges,R,model){
 const nodes=[];for(let b=component;b;b&=b-1)nodes.push(31-Math.clz32(b&-b));
 const initial=new Uint8Array(25);for(const u of nodes)initial[u]=(R>>u&1)?28:3;
 function search(dom){
  let changed=true;
  while(changed){changed=false;
   for(const [u,v,d] of edges){let next=0;
    for(let j=0;j<5;j++)if((dom[u]>>j&1)&&(model[j][d]&dom[v]))next|=1<<j;
    if(!next)return false;
    if(next!==dom[u]){dom[u]=next;changed=true;}
   }
  }
  let chosen=-1;
  for(const u of nodes)if((dom[u]&(dom[u]-1))&&((R>>u&1)||chosen<0))chosen=u;
  if(chosen<0)return true;
  for(let m=dom[chosen];m;m&=m-1){const next=dom.slice();next[chosen]=m&-m;if(search(next))return true;}
  return false;
 }
 return search(initial);
}
export function compatibleOrdinaryComponents(U,h,R,marked,near){
 const active=R|marked,{digits,models}=tables[h-1];let left=active;
 while(left){let component=left&-left,previous=0;
  while(component!==previous){previous=component;for(let b=component;b;b&=b-1)component|=near[31-Math.clz32(b&-b)][h]&active;}
  left&=~component;if(!(component&R)||!(component&marked))continue;
  const edges=[];
  for(let b=component;b;b&=b-1){const i=31-Math.clz32(b&-b);
   for(let z=near[i][h]&component;z;z&=z-1){const j=31-Math.clz32(z&-z),d=mod(U[j]%5-U[i]%5)+5*mod((U[j]/5|0)-(U[i]/5|0));
    const k=digits.indexOf(d);if(k<0)throw Error("invalid norm");edges.push([i,j,k]);
   }
  }
  if(!models.some(m=>feasible(component,edges,R,m)))return false;
 }
 return true;
}
