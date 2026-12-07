function encodeCertificate(original,trace,selected,shapeOf){
 const {kept,refs}=selected,chunk=1024,pivots=[],references=[128,0],retain=new Uint8Array(Math.ceil(kept.length/8)),long=new Uint8Array(retain.length);
 const initial=original.match(/noncomputable def longMask : Nat := 0x([0-9a-f]+)/)[1];
 function longAt(id){const index=initial.length-1-(id>>>2);return index>=0&&!!(parseInt(initial[index],16)&(1<<(id%4)));}
 function writeVarint(x){for(let v=BigInt(x);;v>>=7n){const low=Number(v&127n);if(v<128n){references.push(low);return;}references.push(128|low);}}
 function literal(bytes){let out='';for(let i=bytes.length-1;i>=0;i--)out+=(bytes[i]+256).toString(16).slice(1);return '0x'+(out.replace(/^0+/,'')||'0');}
 function table(name,bytes){
  const fields=[];for(let i=0;i<bytes.length;i+=chunk)fields.push(literal(bytes.slice(i,i+chunk)));
  function tree(lo,hi,indent){
   if(hi===lo+1)return indent+fields[lo];
   const mid=Math.floor((lo+hi)/2);
   return indent+'if index < '+mid+' then\n'+tree(lo,mid,indent+'  ')+'\n'+indent+'else\n'+tree(mid,hi,indent+'  ');
  }
  return 'noncomputable def '+name+' (index : Nat) : Nat :=\n  if index < '+fields.length+' then\n'+tree(0,fields.length,'    ')+'\n  else 0\n';
 }
 let cursor=0,previous=0,properSize=0,refCount=0;
 for(let i=0;i<kept.length;i++){
  const originalId=kept[i];if(longAt(originalId))long[i>>>3]|=1<<(i%8);
  if(refs.has(i)){
   const ref=refs.get(i),sm=ref.small,n=ref.large,image=ref.image.slice(0,sm),used=new Set(image);
   if(used.size!==sm||image[0]+image[1]!==1)throw Error('invalid marked permutation');
   for(let v=2;v<n;v++)if(!used.has(v))image.push(v);
   if(image.length!==n)throw Error('unfilled permutation');
   const available=Array.from({length:n-2},(_,v)=>v+2);let rank=0n;
   for(let j=2;j<n;j++){
    const x=available.indexOf(image[j]);if(x<0)throw Error('inconsistent digit');
    rank=rank*BigInt(available.length)+BigInt(x);available.splice(x,1);
   }
   writeVarint(i-previous);writeVarint(i-ref.previous);writeVarint(2n*rank+BigInt(image[0]));
   previous=i;retain[ref.previous>>>3]|=1<<(ref.previous%8);refCount++;if(sm<n)properSize++;continue;
  }
  const pivot=trace.actions[originalId];if(pivot===22||pivot===23)continue;
  if(pivot>=21)throw Error('unexpected original instruction');
  const shape=shapeOf(trace.keys[originalId],trace.sizes[originalId]),eligible=shape.degrees.flatMap((d,v)=>d<(v<2?2:3)?[v]:[]),rank=eligible.indexOf(pivot);
  if(rank<0)throw Error('pivot outside deficient labels');
  const width=eligible.length<=1?0:32-Math.clz32(eligible.length-1);
  for(let j=0;j<width;j++,cursor++){const b=cursor>>>3;if(pivots.length===b)pivots.push(0);if(rank&(1<<j))pivots[b]|=1<<(cursor%8);}
 }
 const lean='import Init\n\nnamespace W402.MemoData\n\ndef chunkBytes : Nat := '+chunk+'\ndef nodeCount : Nat := '+kept.length+'\ndef referenceCount : Nat := '+refCount+'\ndef pivotBytes : Nat := '+pivots.length+'\ndef referenceBytes : Nat := '+references.length+'\n\n'+table('pivotWord',pivots)+'\n'+table('referenceWord',references)+'\nnoncomputable def retainedMask : Nat := '+literal(retain)+'\nnoncomputable def retain (position : Nat) : Bool := retainedMask.testBit position\n\nnoncomputable def longMask : Nat := '+literal(long)+'\n\nnoncomputable def includeLong (position : Nat) : Bool := longMask.testBit position\n\nend W402.MemoData\n';
 return {lean,meta:{nodes:kept.length,references:refCount,properSize,pivotBits:cursor,referenceBytes:references.length,lastReference:previous,expectedOffset:(BigInt(cursor)+(BigInt(references.length-2)<<20n)+(BigInt(previous)<<40n)).toString()}};
}

export {encodeCertificate};
