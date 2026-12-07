// Extend a high-covering set of genuine square anchors by any disjoint
// low-label square leaves. Keep one construction for every eligible residue.
export function extendLowAnchors(prefix,complements,lowMasks,minimum=12,maximum=26,deferredHigh=0n) {
  const masks=[...new Set(lowMasks)].map(hex=>{
    const m=Number.parseInt(hex,16);
    if(!Number.isSafeInteger(m)||m<=0)throw Error("Expected low-label square masks");
    return {m,hex,lo:m>>>0,hi:Math.floor(m/4294967296)};
  }).sort((a,b)=>a.m-b.m);
  const arrays=Array.from({length:4},()=>new Uint32Array(65536)),count=new Uint8Array(65536);
  for(let i=1;i<65536;i++){
    const bit=i&-i,j=31-Math.clz32(bit);count[i]=1+count[i^bit];
    for(let s=0;s<4;s++){const k=16*s+j+1;arrays[s][i]=arrays[s][i^bit]+k*(k+1);}
  }
  if(typeof deferredHigh!=="bigint"||deferredHigh<0n||(deferredHigh>>BigInt(prefix)))throw Error("Invalid deferred-label mask");
  let deferredArea=0,deferredCount=0;
  for(let z=deferredHigh,k=1;z;z>>=1n,k++)if(z&1n){deferredArea+=k*(k+1);deferredCount++;}
  const topDeferred=deferredHigh?deferredHigh.toString(2).length:0;
  const pending=new Map(),solutions=[];
  let nodes=0,tests=0;
  for(const [hex,highBoards] of complements){
    const whole=BigInt("0x"+hex);
    if((whole&deferredHigh)!==deferredHigh)throw Error("Missing deferred label");
    const m=Number(whole^deferredHigh);
    if(!Number.isSafeInteger(m))throw Error("Low-label remainder exceeds exact Number arithmetic");
    const lo=m>>>0,hi=Math.floor(m/4294967296);
    const path=highBoards.slice(), root=masks.filter(r=>!(r.lo&~lo)&&!(r.hi&~hi));
    function visit(remaining,options) {
      nodes++;
      if(!remaining&&!deferredHigh){if(path.length>=2)solutions.push(path.slice());return;}
      const l=remaining>>>0,h=Math.floor(remaining/4294967296),limbs=[l&65535,l>>>16,h&65535,h>>>16];
      const tiles=limbs.reduce((z,x)=>z+count[x],deferredCount);
      if(tiles>=minimum&&tiles<=maximum&&!pending.has(remaining)){
        const side=Math.sqrt(limbs.reduce((z,x,i)=>z+arrays[i][x],deferredArea));
        if(Number.isInteger(side)&&!((side%2))&&Math.max(topDeferred,h?64-Math.clz32(h):32-Math.clz32(l))<side)
          pending.set(remaining,{n:prefix,known:path.slice(),side,need:(BigInt(remaining)|deferredHigh).toString(16),count:tiles});
      }
      for(let i=0;i<options.length;i++){
        const a=options[i],next=[];
        for(let j=i+1;j<options.length;j++){
          tests++;const b=options[j];if(!(a.lo&b.lo)&&!(a.hi&b.hi))next.push(b);
        }
        path.push(a.hex);visit(remaining-a.m,next);path.pop();
      }
    }
    visit(m,root);
  }
  return {n:prefix,highCompletions:complements.length,nodes,tests,solutions,candidates:[...pending.values()]};
}
