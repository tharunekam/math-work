export function projectSquares(inputs,alternatives,maximumSide){
 const bins=Array.from({length:Math.ceil(maximumSide/16)},(_,i)=>{const a=new Uint32Array(65536);for(let v=1;v<65536;v++){const k=16*i+32-Math.clz32(v&-v);a[v]=a[v&(v-1)]+k*(k+1);}return a;});
 const found=new Map();let eligible=0,tests=0,realizations=0;
 for(const hex of inputs){const m=BigInt('0x'+hex);let v=m,s=0,i=0;
  while(v&&s<=maximumSide**2){if(i>=bins.length){s=Infinity;break;}s+=bins[i++][Number(v&65535n)];v>>=16n;}
  if(s>maximumSide**2)continue;if(!Number.isInteger(Math.sqrt(s)))throw Error('Area is not a square');eligible++;
  const sets=[];for(let x=m;x;x&=x-1n){const k=(x&-x).toString(2).length;if(!alternatives[k]?.length){sets.length=0;break;}sets.push(alternatives[k]);}if(!sets.length)continue;
  sets.sort((a,b)=>a.length-b.length);
  function assign(i,used){if(i===sets.length){realizations++;if(!found.has(used))found.set(used,hex);return;}
   for(const y of sets[i]){tests++;if(!(used&y))assign(i+1,used|y);}}
  assign(0,0n);
 }
 return {eligible,tests,realizations,masks:[...found].map(([v,h])=>[v.toString(16),h])};
}
