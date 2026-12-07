function saturatedLinks(word,mu,alpha,h,rangeStart=0,rangeEnd=4096,wantRecords=false) {
 const pc=new Uint8Array(4096);for(let i=1;i<4096;i++)pc[i]=pc[i>>1]+(i&1);
 const pairBit=Array.from({length:12},()=>Array(12)),pairMask=[],pairI=[],pairJ=[],edgeBit=[];
 let e=0;for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){const b=1n<<BigInt(e);edgeBit.push(b);pairMask.push((1<<i)|(1<<j));pairI.push(i);pairJ.push(j);pairBit[i][j]=pairBit[j][i]=b;e++;}
 const edges=[],quad=[];let p=0;for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)if(word[p++]==='1')edges.push(pairBit[i][j]|pairBit[i][k]|pairBit[j][k]);
 if(p!==word.length)throw Error("old word");
 const cnt=mu-edges.length,Dsize=alpha+h;
 const ground=(1n<<66n)-1n,ans={parents:0,flags:0,nodes:0,terminals:0,matches:0,flagsWithLinks:0,hist:{}};const records=[];
 function terminal(bits,D,M,rest,needed){
   if(!needed){ans.matches++;if(wantRecords)records.push([D,M.toString(16),bits.toString(16)]);return;}
   for(let it=rest;it!==0n;){const b=it&-it;it^=b;terminal(bits^b,D,M,it,needed-1);}
 }
 for(let D=rangeStart;D<rangeEnd;D++){if(pc[D]!==Dsize)continue;ans.parents++;
 const inner=pairMask.reduce((m,p,i)=>((D&p)===p)?m|edgeBit[i]:m,0n),outside=ground^inner;
 const miss=66-Dsize*(Dsize-1)/2+h-cnt;if(miss<0)continue;
 function matching(start,used,M,depth){if(depth<h){for(let j=start;j<66;j++)if((pairMask[j]&D)===pairMask[j]&&!(pairMask[j]&used))matching(j+1,used|pairMask[j],M|edgeBit[j],depth+1);return;}
 ans.flags++;
 const available=outside|M,clauses=edges.filter(x=>(x&available)===x).map(x=>x&outside);
 const buckets=[[],[],[],[]];for(const cl of clauses){const v=cl&(cl-1n);buckets[v===0n?1:(v&(v-1n))===0n?2:3].push(cl)}
 const sorted=buckets.flat();const old=ans.matches;
 function dfs(active,mandatory,holes,budget){ans.nodes++;
  if(!active.length){ans.terminals++;terminal(available^holes,D,M,outside&~(holes|mandatory),budget);return;}
  if(!budget)return;let packing=0n,lower=0,best=0n,arity=4;
  for(const cl of active){const avail=cl&~mandatory;if(!avail)return;const v=avail&(avail-1n);const n=!v?1:!(v&(v-1n))?2:3;if(n<arity){arity=n;best=avail;}if(!(packing&avail)){packing|=avail;if(++lower>budget)return;}}
  for(let it=best;it;){const b=it&-it;it^=b;dfs(active.filter(c=>!(c&b)),mandatory,holes|b,budget-1);mandatory|=b;}
 }
 dfs(sorted,0n,0n,miss);if(ans.matches!==old)ans.flagsWithLinks++;
 }
 matching(0,0,0n,0);
 }
 return {ans,records};
}
module.exports=saturatedLinks;
