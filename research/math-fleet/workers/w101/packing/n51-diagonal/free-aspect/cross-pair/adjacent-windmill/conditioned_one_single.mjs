/** Find a five-panel nonslicing square, with at least one distinguished
 * single oblong, that uses exactly a specified raw-label inventory.
 * Positive rectangle donors use the canonical small-side-first orientation.
 * The search is exhaustive relative to the rows supplied by the caller. */
export function conditionedWindmill(side, requiredHex, rectangles) {
 const all=BigInt("0x"+requiredHex), direct=new Map(), oriented=[];
 const key=(w,h)=>w+"/"+h, masks=rectangles.map(r=>BigInt("0x"+r[2]));
 for(let id=0;id<rectangles.length;id++){
   const [u,v]=rectangles[id],m=masks[id];if(m&~all||u>=side||v>=side)continue;
   for(const [w,h] of u===v?[[u,v]]:[[u,v],[v,u]]){
     const s=key(w,h);if(!direct.has(s)){direct.set(s,[]);oriented.push([w,h]);}
     direct.get(s).push(id);
   }
 }
 const stats={singles:0,centralFrames:0,outerFrames:0,matchedFrames:0,joins:0},chosen=[];
 function complete(c,b,g,q,distinguished,k){
   const r=side-c-g,t=side-b-q;if(Math.min(c,b,g,q,r,t)<1)return false;
   const slots=[[c,b+q],[g+r,b],[r,t+q],[c+g,t],[g,q]],refs=Array(5);
   const groups=[];refs[distinguished]=-k;
   for(let i=0;i<5;i++){if(i===distinguished)continue;const ids=direct.get(key(...slots[i]));if(!ids)return false;groups.push([i,ids]);}
   groups.sort((a,b)=>a[1].length-b[1].length);stats.matchedFrames++;
   function join(i,occupied){if(i===4)return occupied===all;
     const [slot,ids]=groups[i];for(const id of ids){stats.joins++;
       const m=masks[id];if(occupied&m)continue;refs[slot]=id;
       if(join(i+1,occupied|m))return true;}return false;
   }
   if(!join(0,1n<<BigInt(k-1)))return false;
   chosen.push(side,c,b,g,q,r,t,...refs);return true;
 }
 for(let z=all;z;){const bit=z&-z,k=bit.toString(2).length;z^=bit;stats.singles++;
   // Any distinguished outer arm can be placed on the left by rotation.
   for(const [c,h] of [[k,k+1],[k+1,k]]){
     if(c>=side||h>=side)continue;const d=side-c,t=side-h,bs=[],gs=[];
     for(let b=1;b<h;b++)if(direct.has(key(d,b)))bs.push(b);
     for(let g=1;g<d;g++)if(direct.has(key(c+g,t)))gs.push(g);
     for(const b of bs)for(const g of gs){stats.outerFrames++;if(complete(c,b,g,h-b,0,k))return {stats,chosen};}
   }
   // A distinguished central oblong fixes g,q. The left donor fixes c,b.
   for(const [g,q] of [[k,k+1],[k+1,k]])for(const [c,h] of oriented){
     const b=h-q;if(b<1||c+g>=side||h>=side)continue;stats.centralFrames++;
     if(complete(c,b,g,q,4,k))return {stats,chosen};
   }
 }
 return {stats,chosen};
}
