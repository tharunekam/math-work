// Filter a sorted 96-label square index by disjointness from one anchor.
export function compatibleIndex(idx, hex){
 const a=BigInt("0x"+hex),deny=[0,32,64].map(j=>Number(a>>BigInt(j)&4294967295n)),ids=[];
 for(let i=0;i<idx.nrows;i++)if(!(idx.words[0][i]&deny[0])&&!(idx.words[1][i]&deny[1])&&!(idx.words[2][i]&deny[2]))ids.push(i);
 const words=[0,1,2].map(k=>Uint32Array.from(ids,i=>idx.words[k][i]));
 return {nrows:ids.length,words,lookup:idx.lookup,value:i=>idx.value(ids[i])};
}
