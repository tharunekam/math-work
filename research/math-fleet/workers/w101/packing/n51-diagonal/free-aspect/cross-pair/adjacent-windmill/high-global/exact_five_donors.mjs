/** Exhaustively test rectangular panel donors for a fixed square inventory.
 * A four-way windmill has five rectangles in the order left, bottom, right,
 * top and centre. No panel is required to be a single oblong. */
export function exactFivePanelSquare(side, required, donors) {
 const all=BigInt("0x"+required),stride=side+1,key=(a,b)=>a*stride+b;
 const shapes=new Map(),byWidth=new Map(),byHeight=new Map(),masks=donors.map(r=>BigInt("0x"+r[2]));
 for(let i=0;i<donors.length;i++){
   const [x,y]=donors[i],mask=masks[i];if(!mask||(mask&~all)||Math.max(x,y)>=side)continue;
   for(const [w,h]of x===y?[[x,y]]:[[x,y],[y,x]]){
     const k=key(w,h);if(!shapes.has(k)){shapes.set(k,[]);
       if(!byWidth.has(w))byWidth.set(w,[]);byWidth.get(w).push(h);
       if(!byHeight.has(h))byHeight.set(h,[]);byHeight.get(h).push(w);}
     shapes.get(k).push(i);
   }
 }
 const stats={shapes:shapes.size,matched:0,disjointChecks:0},seen=new Set();
 for(const [left]of shapes){const c=Math.floor(left/stride),h=left%stride,d=side-c,t=side-h;
   for(const b of byWidth.get(d)??[]){const q=h-b;if(q<1)continue;
     for(const g of byHeight.get(q)??[]){const r=d-g;if(r<1)continue;
       const slots=[left,key(d,b),key(r,side-b),key(c+g,t),key(g,q)];
       if(!shapes.has(slots[2])||!shapes.has(slots[3]))continue;
       const canonical=[slots[0],slots[1],slots[2],slots[3]].sort((a,b)=>a-b).join("/")+"/"+slots[4];
       if(seen.has(canonical))continue;seen.add(canonical);stats.matched++;
       const ordered=slots.map((s,i)=>[i,shapes.get(s)]).sort((u,v)=>u[1].length-v[1].length),refs=Array(5);
       function choose(j,used){if(j===5)return used===all;
         const [slot,ids]=ordered[j];for(const id of ids){stats.disjointChecks++;const mask=masks[id];
           if(mask&used)continue;refs[slot]=id;
           if(choose(j+1,used|mask))return true;}return false;
       }
       if(choose(0,0n))return {stats,witness:[side,c,b,g,q,r,t,...refs]};
     }
   }
 }
 return {stats,witness:null};
}
