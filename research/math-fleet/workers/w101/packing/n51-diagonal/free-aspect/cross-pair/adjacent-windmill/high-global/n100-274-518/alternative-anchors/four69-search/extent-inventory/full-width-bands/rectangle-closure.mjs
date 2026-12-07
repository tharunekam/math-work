export function rectangleClosure(side, labels, donors, options={}) {
 const entries=[],seen=new Set(),bySide=Array.from({length:side+1},()=>[]);
 let comparisons=0,disjoint=0,admissible=0,limited=false,comparedEntries=0;
 function add(w,h,mask,recipe){if(w>h)[w,h]=[h,w];if(h>side||!w)return false;
  const key=w+"x"+h+":"+mask.toString(16);if(seen.has(key))return false;
  if(entries.length>=(options.maxEntries??500000)){limited=true;return false;}
  seen.add(key);entries.push({w,h,mask,recipe});return true;
 }
 for(const k of labels)add(k,k+1,1n<<BigInt(k-1),["tile",k]);
 for(const [w,h,hex,shard,r]of donors)add(w,h,BigInt("0x"+hex),["donor",shard,r]);
 const base=entries.length;
 for(let i=0;i<entries.length&&!limited;i++){const a=entries[i];comparedEntries++;
  for(const [edge,rest]of a.w===a.h?[[a.w,a.h]]:[[a.w,a.h],[a.h,a.w]]){
   for(const [j,jrest]of bySide[edge]){comparisons++;if(rest+jrest>side)continue;admissible++;
    const b=entries[j];if(a.mask&b.mask)continue;disjoint++;add(edge,rest+jrest,a.mask|b.mask,["join",i,j,edge]);
   }bySide[edge].push([i,rest]);
  }
 }
 const bands=entries.map((v,i)=>[v,i]).filter(([v])=>v.h===side).map(([v,i])=>({index:i,w:v.w,hex:v.mask.toString(16),recipe:v.recipe}));
 const full=labels.reduce((a,k)=>a|(1n<<BigInt(k-1)),0n),winner=bands.find(a=>a.w===side&&BigInt("0x"+a.hex)===full)??null;
 return{base,total:entries.length,comparedEntries,comparisons,admissible,disjoint,limited,bands,winner,entries};
}