export function coverFromDonors(boards,keys,side,options={}){
 const n=keys.length,rank=new Map(keys.map((k,i)=>[k,i])),words=Math.ceil(2*n/32),pitch=side+1;
 const radius=options.radius??0,pool=new Uint32Array(pitch*pitch*words);
 const allowed=new Set(), skyline=new Uint16Array(side), used=new Uint8Array(n), stack=[];
 for(const donor of boards)for(const [k,ox,oy,ow,oh] of donor){
  if(!rank.has(k))continue;
  for(let g=0;g<8;g++){
   const tr=!!(g&4),w=tr?oh:ow,h=tr?ow:oh;
   let x=tr?oy:ox,y=tr?ox:oy;if(g&1)x=side-x-w;if(g&2)y=side-y-h;
   const code=rank.get(k)*2+Number(w>h);
   if(x< -radius||y< -radius||x+w>side+radius||y+h>side+radius)continue;
   const signature=[code,x,y].join(",");if(allowed.has(signature))continue;allowed.add(signature);
   for(let sy=Math.max(0,y-radius);sy<=Math.min(side-h,y+radius);sy++)for(let sx=Math.max(0,x-radius);sx<=Math.min(side-w,x+radius);sx++){
    const slot=(sy*pitch+sx)*words+(code>>5);pool[slot]|=1<<(code&31);
   }
  }
 }
 let nodes=0,deepest=0,coveredPrefix=0,bestPrefix=[],solution=null,unknown=false;
 const maxNodes=options.maxNodes??500000;
 const memo=new Set(),memoLimit=options.memoLimit??60000;
 function dfs(){
  nodes++;if(nodes>maxNodes){unknown=true;return;}
  let x=-1,y=side;
  for(let j=0;j<side;j++)if(skyline[j]<y){y=skyline[j];x=j;}
  if(x<0){if(stack.length!==n)throw Error("unexpected full board");solution=stack.map(t=>t.slice());return;}
  if(y*side+x>coveredPrefix){coveredPrefix=y*side+x;bestPrefix=stack.map(t=>t.slice());}deepest=Math.max(deepest,stack.length);
  let right=x+1;while(right<side&&skyline[right]===y)right++;
  const length=right-x, origin=(y*pitch+x)*words;
  let min=Infinity;for(let i=0;i<n;i++)if(!used[i])min=Math.min(min,keys[i]);
  if(length<min||side-y<min)return;
  // Each local minimum is bounded by taller columns or the box boundary.
  // Its entire bottom row must be composed of admissible unused origins.
  // Reusing a label in the row reachability test is a conservative relaxation.
  for(let l=0;l<side;){
    const yy=skyline[l];let rr=l+1;
    while(rr<side&&skyline[rr]===yy)rr++;
    if(yy<side&&(l===0||skyline[l-1]>yy)&&(rr===side||skyline[rr]>yy)){
      const reach=new Uint8Array(rr-l+1);reach[0]=1;
      for(let xx=l;xx<rr;xx++)if(reach[xx-l]){
        const at=(yy*pitch+xx)*words;
        for(let word=0;word<words;word++)for(let v=pool[at+word];v;v=(v&(v-1))>>>0){
          const code=32*word+31-Math.clz32(v&-v),i=code>>1;
          const end=xx+keys[i]+(code&1);
          if(!used[i]&&end<=rr)reach[end-l]=1;
        }
        if(reach[rr-l])break;
      }
      if(!reach[rr-l])return;
    }
    l=rr;
  }
  let fingerprint="";
  if(stack.length>=6&&memo.size<memoLimit){
   let a=0,b=0;for(let i=0;i<n;i++)if(used[i]){if(i<32)a|=1<<i;else b|=1<<(i-32);}
   const runs=[];for(let i=0;i<side;){let j=i+1;while(j<side&&skyline[j]===skyline[i])j++;runs.push(j,skyline[i]);i=j;}
   fingerprint=a+","+b+":"+runs.join(",");if(memo.has(fingerprint))return;
  }
  const choices=[];
  for(let word=0;word<words;word++)for(let v=pool[origin+word];v;v=(v&(v-1))>>>0){
   const bit=31-Math.clz32(v&-v),code=32*word+bit,i=code>>1;
   if(used[i])continue;const k=keys[i],w=k+(code&1),h=k+1-(code&1);
   if(w>length||y+h>side)continue;
   if(w<length&&length-w<min)continue;
   choices.push([i,k,w,h]);
  }
  choices.sort((a,b)=>b[2]-a[2]||b[3]-a[3]);
  for(const [i,k,w,h]of choices){
   used[i]=1;stack.push([k,x,y,w,h]);skyline.fill(y+h,x,x+w);
   dfs();skyline.fill(y,x,x+w);stack.pop();used[i]=0;
   if(solution||nodes>=maxNodes){if(!solution)unknown=true;return;}
  }
  if(fingerprint&&memo.size<memoLimit)memo.add(fingerprint);
 }
 if(keys.reduce((a,k)=>a+k*(k+1),0)!==side*side)throw Error("inventory not square");
 dfs();return {status:solution?"feasible":unknown?"unknown":"infeasible",solution,nodes,deepest,coveredPrefix,bestPrefix,exactSourceOrigins:allowed.size,memo:memo.size};
}