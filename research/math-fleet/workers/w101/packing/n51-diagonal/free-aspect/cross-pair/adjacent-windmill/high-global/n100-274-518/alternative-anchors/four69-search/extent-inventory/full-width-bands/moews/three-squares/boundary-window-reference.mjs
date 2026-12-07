export function referenceBoundaryWindow(W,H,labels,lowCount){
 const n=labels.length,X=labels[lowCount]-1,ends=Array(W+1).fill(0);let total=0,accept=0,states=0;
 function continueFrom(x,used){states++;while(x<=X&&!ends[x])x++;if(x>X)return true;const d=ends[x];ends[x]=0;
  function fill(i,rem,m){if(!rem)return continueFrom(x+1,m);if(i===n)return false;if(fill(i+1,rem,m))return true;
   const k=labels[i];if(m&(1<<i))return false;for(const w of [k,k+1]){const h=2*k+1-w;if(h>rem||x+w>W)continue;ends[x+w]+=h;const yes=fill(i+1,rem-h,m|1<<i);ends[x+w]-=h;if(yes)return true;}return false;}
  const b=fill(0,d,used);ends[x]=d;return b;}
 function initial(i,rem,used){if(!rem){total++;if(continueFrom(1,used))accept++;return;}if(i===n)return;initial(i+1,rem,used);
  const k=labels[i];for(const w of [k,k+1]){const h=2*k+1-w;if(w>W||h>rem)continue;ends[w]+=h;initial(i+1,rem-h,used|(1<<i));ends[w]-=h;}}
 initial(0,H,0);return{total,accept,states};
}
