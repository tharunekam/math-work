export function compatiblePrefixCover(boards,anchor,minN,maxN,workLimit=200000000,rootBegin=0,rootEnd=Infinity){
 if(minN<1||minN>maxN||maxN>126)throw Error('Unsupported prefix range');
 const bound=(1n<<BigInt(maxN))-1n,maskList=[...new Set(boards)].filter(m=>m>0n&&!(m&anchor)&&m<=bound),names=new Set(maskList);
 const split=m=>[0,32,64,96].map(i=>Number((m>>BigInt(i))&4294967295n)),prefix=Array.from({length:maxN+1},(_,n)=>(1n<<BigInt(n))-1n);
 const words=maskList.map(split),initial=maskList.map((_,i)=>i),dead=new Set(),trail=[];
 const common=new Uint32Array(maxN);for(const row of words)for(let q=0;q<4;q++)for(let v=row[q];v;v=(v&(v-1))>>>0)common[32*q+31-Math.clz32(v&-v)]++;
 const ordered=Array.from({length:maxN},(_,j)=>j).filter(j=>common[j]>0).sort((a,b)=>common[b]-common[a]).slice(0,12),buckets=Array.from({length:1<<ordered.length},()=>[]),signatures=new Uint16Array(words.length);
 for(let i=0;i<words.length;i++){let key=0;for(let t=0;t<ordered.length;t++){const k=ordered[t];if(words[i][k>>5]&(1<<(k&31)))key|=1<<t;}buckets[key].push(i);signatures[i]=key;}

 let examined=0,nodes=0,pruned=0,rootChoices=0,finishedRoots=0,capped=false,matched=null,solution=null;
 function descend(used,ids,depth){
   nodes++;if(examined>workLimit){capped=true;return false;}
   const needN=Math.max(minN,used.toString(2).length);
   if(needN>maxN)return false;
   let required=prefix[needN]&~used;
   if(!required&&depth){matched=needN;solution=trail.map(i=>maskList[i]);return true;}
   if(dead.has(used))return false;
   for(let n=needN;n<=maxN;n++){const rem=prefix[n]^used;if(rem&&names.has(rem)){matched=n;solution=[...trail.map(i=>maskList[i]),rem];return true;}}
   if(!required){if(needN===maxN)return false;required=1n<<BigInt(needN);}
   if(!ids.length)return false;
   const missing=split(required),available=[0,0,0,0];examined+=ids.length;
   for(const i of ids){const v=words[i];for(let q=0;q<4;q++)available[q]|=v[q];}
   if(missing.some((m,q)=>(m&~available[q])!==0)){pruned++;dead.add(used);return false;}
   const counts=new Uint32Array(maxN),limits=Array.from({length:4},()=>[]);
   for(let q=0;q<4;q++)for(let v=missing[q];v;v=(v&(v-1))>>>0)limits[q].push(32*q+31-Math.clz32(v&-v));
   for(const i of ids){const line=words[i];for(let q=0;q<4;q++)for(let v=line[q]&missing[q];v;v=(v&(v-1))>>>0)counts[32*q+31-Math.clz32(v&-v)]++;}
   let column=-1;for(const group of limits)for(const k of group)if(column<0||counts[k]<counts[column])column=k;
   const wi=column>>5,bit=1<<(column&31);let ordinal=0;
   if(!depth)rootChoices=counts[column];
   for(const i of ids){const row=words[i];if(!(row[wi]&bit))continue;
     if(!depth){const id=ordinal++;if(id<rootBegin||id>=rootEnd)continue;}
     const next=[];
     const collect=list=>{examined+=list.length;for(const j of list){const y=words[j];if(!((y[0]&row[0])||(y[1]&row[1])||(y[2]&row[2])||(y[3]&row[3])))next.push(j);}};
     if(depth===0&&signatures[i]&&ids.length>=4096){const allowed=(buckets.length-1)^signatures[i];for(let k=allowed;;k=(k-1)&allowed){collect(buckets[k]);if(!k)break;}}
     else collect(ids);
     trail.push(i);if(descend(used|maskList[i],next,depth+1))return true;trail.pop();
     if(capped)return false;if(!depth)finishedRoots++;
   }
   if(depth||(!rootBegin&&rootEnd>=rootChoices))dead.add(used);return false;
 }
 const win=descend(anchor,initial,0);
 if(win){let m=anchor;for(let row of solution){if(row&m)throw Error('Overlap in solution');m|=row;}if(m!==prefix[matched]||!solution.length)throw Error('Invalid prefix');}
 return {status:win?'witness':capped?'partial':rootBegin||rootEnd<rootChoices?'range-excluded':'excluded',n:matched,chosen:solution?.map(m=>m.toString(16))??[],initial:initial.length,examined,nodes,pruned,rootChoices,finishedRoots};
}
