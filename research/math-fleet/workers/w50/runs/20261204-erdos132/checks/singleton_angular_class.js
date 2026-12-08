// Exact combinatorial replay. t>=5 is covered by affine-index equality.
const nbr=(t,[i,k,s])=>[[i,k-1,s],[i,k+1,s],[i,k,-s],[i-1,k-t,s],[i-1,k+t,s],[i+1,k-t,s],[i+1,k+t,s],[i-2,k,-s],[i+2,k,-s]];
let out={pairs:0,comparisons:0,maxCommon:0,byT:[],failures:0};
for(let t=1;t<=5;t++){
 const C=nbr(t,[0,0,1]); let mx=0;
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
  out.pairs++;
  const a=nbr(t,C[i]),b=nbr(t,C[j]);
  let count=0;
  for(const x of a){let hit=false;for(const y of b){out.comparisons++;if(x.every((z,k)=>z===y[k]))hit=true;} if(hit)count++;}
  mx=Math.max(mx,count); if(count>4)out.failures++;
 }
 out.byT.push({t,maxCommon:mx});out.maxCommon=Math.max(out.maxCommon,mx);
}
if(out.failures)throw Error(JSON.stringify(out));


const hexNbr=([i,k])=>[[((i+1)%6),k],[((i+5)%6),k],[((i+3)%6),k],[i,k+1],[i,k-1]];
const H=hexNbr([0,0]);let hex={pairs:0,comparisons:0,maxCommon:0,failures:0};
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
 hex.pairs++;let count=0;
 for(const x of hexNbr(H[i])){let hit=false;for(const y of hexNbr(H[j])){hex.comparisons++;if(x[0]===y[0]&&x[1]===y[1])hit=true;}if(hit)count++;}
 hex.maxCommon=Math.max(hex.maxCommon,count);if(count>3)hex.failures++;
}
if(hex.failures)throw Error(JSON.stringify(hex));
out.hex=hex;console.log(JSON.stringify(out));
