function exactDisk(blocks,R,k){
 const P=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R)P.push([x,y]);
 const bit=P.map((_,i)=>1n<<BigInt(i)),index=new Map(bit.map((v,i)=>[v,i])),all=(1n<<BigInt(P.length))-1n;
 const d=(i,j)=>(P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2;
 const ns=P.map((_,i)=>P.reduce((m,_,j)=>{let v=d(i,j);return v&&blocks.every(b=>b.some(p=>v%p===0))?m|bit[j]:m},0n));
 const enough=x=>{for(let j=0;j<k;j++){if(!x)return false;x&=x-1n}return true};
 const ids=x=>{let a=[];while(x){let b=x&-x;a.push(index.get(b));x-=b}return a};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const close=x=>{let y=all;while(x){let b=x&-x;y&=ns[index.get(b)];x-=b;if(!y)break}return y};
 let count=0,both=0,best=0,bestPr=0,primitive=0,witness=null,checkedPairs=0,trimmed=0;
 function walk(A,B,start){
  count++;
  const ai=ids(A),bi=ids(B),n=Math.min(ai.length,bi.length);
  if(n>=k){both++;best=Math.max(best,n);let small=ai.length<=bi.length?ai:bi,large=ai.length<=bi.length?bi:ai;
   let dp=new Map([[0,[]]]);
   for(const j of large){let g=small.reduce((v,i)=>gcd(v,d(i,j)),0);checkedPairs+=small.length;
    for(const [old,s] of [...dp]){let h=gcd(old,g),t=[...s,j];if(!dp.has(h)||dp.get(h).length>t.length)dp.set(h,t)}}
   if(dp.has(1)){primitive++;let sel=dp.get(1).slice();if(sel.length<=n){trimmed++;if(n>bestPr){bestPr=n;for(const j of large){if(sel.length>=n)break;if(!sel.includes(j))sel.push(j)}let hist={};for(const i of small)for(const j of sel){let z=d(i,j);hist[z]=(hist[z]||0)+1}witness={A:small.map(i=>P[i]),B:sel.map(i=>P[i]),palette:Object.keys(hist).length,hist}}}}
  }
  for(let i=start;i<P.length;i++){if(A&bit[i])continue;let C=B&ns[i];if(!enough(C))continue;let D=close(C);
   if((D&(bit[i]-1n))===(A&(bit[i]-1n)))walk(D,C,i+1)}
 }
 // N(all) is the empty set because self edges are absent.
 walk(0n,all,0);
 return {blocks,R,k,N:P.length,conceptsVisited:count,balancedConcepts:both,maxBalancedAtLeastK:best||null,primitiveConcepts:primitive,trimmablePrimitiveConcepts:trimmed,maxPrimitiveBalancedAtLeastK:bestPr||null,checkedPairs,witness};
}
const scopes=[[[[5,13],[29,37]],5,2],[[[5,13],[29,37]],8,2],[[[5,13],[29,37]],11,2],[[[5,13],[53,61]],5,2],[[[5,13],[53,61]],8,2],[[[5,13],[53,61]],11,2],[[[5,13,17],[29,37,41]],5,2],[[[5,13,17],[29,37,41]],8,2],[[[5,13,17],[29,37,41]],11,2],[[[5,17],[73,89]],5,2],[[[5,17],[73,89]],8,2],[[[5,17],[73,89]],11,2],[[[5,13],[29,37]],12,3],[[[5,13,17],[29,37,41]],12,3],[[[5,13],[53,61]],14,3],[[[5,17],[73,89]],16,3]];
console.log(JSON.stringify(scopes.map(x=>exactDisk(...x)),null,2));
