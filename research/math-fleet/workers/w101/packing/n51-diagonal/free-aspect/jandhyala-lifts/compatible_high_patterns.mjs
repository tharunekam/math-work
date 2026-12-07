export function compatibleHighPatterns(input,n,workLimit=Infinity,firstStart=0,firstEnd=Infinity){
 if(n<127)throw Error('Expected a high prefix');const low=(1n<<126n)-1n,upper=(1n<<BigInt(n))-1n,high=upper^low,items=input.filter(v=>v>low&&v<=upper);
 const labels=items.map(m=>{const a=[];for(let v=m>>126n;v;v&=v-1n)a.push((v&-v).toString(2).length-1);return a;});
 const initial=items.map((_,i)=>i),masks=items.map(v=>v&high),all=Array.from({length:n-126},(_,i)=>1n<<BigInt(126+i));
 const found=new Map(),trail=[];let nodes=0,inspected=0,limited=false,leaves=0,unionPruned=0,rootChoices=0,rootLabel=null,finishedRoots=0;
 function dfs(used,pool){
   nodes++;if(inspected>workLimit){limited=true;return;}
   const need=high&~used;if(!need){leaves++;const k=(used&low).toString(16);if(!found.has(k))found.set(k,trail.map(j=>items[j].toString(16)));return;}
   let available=0n;inspected+=pool.length;for(const j of pool)available|=masks[j];
   if(need&~available){unionPruned++;return;}
   const count=new Int32Array(n-126);for(const j of pool)for(const k of labels[j])count[k]++;
   let k=-1;for(let i=0;i<count.length;i++)if((need&all[i])&&(k<0||count[i]<count[k]))k=i;
   const bit=all[k],root=trail.length===0;let order=0;if(root){rootChoices=count[k];rootLabel=127+k;}
   for(const j of pool){if(!(masks[j]&bit))continue;if(root){const o=order++;if(o<firstStart||o>=firstEnd)continue;}
    const mask=items[j],next=[];if(need&~mask){inspected+=pool.length;for(const l of pool)if(!(items[l]&mask))next.push(l);}
    trail.push(j);dfs(used|mask,next);trail.pop();if(limited)return;if(root)finishedRoots++;
   }
 }
 dfs(0n,initial);return {n,eligible:items.length,rootLabel,rootChoices,firstStart,firstEnd:Number.isFinite(firstEnd)?firstEnd:null,finishedRoots,nodes,inspected,unionPruned,limited,totalCovers:leaves,patterns:[...found]};
}
