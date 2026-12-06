/** Build all square windmills with three individually placed raw oblongs at
 * the center and two adjacent outer positions, using the supplied physical
 * rectangle catalog for the other two outer panels. Global dihedral maps
 * put these positions at the center, left and bottom. */
export function threeOblongWindmills(rectangles,cap,visit) {
 const byShape=new Map(), masks=rectangles.map(r=>BigInt("0x"+r[2]));
 for(let i=0;i<rectangles.length;i++){
   const [a,b]=rectangles[i],key=a+"/"+b;
   if(a>b)throw Error("Components require canonical dimensions");
   if(masks[i]>>BigInt(cap))continue;
   if(!byShape.has(key))byShape.set(key,[]);byShape.get(key).push(i);
 }
 const get=(a,b)=>byShape.get(Math.min(a,b)+"/"+Math.max(a,b));
 const bit=k=>1n<<BigInt(k-1);
 let sizeMatches=0,compatiblePairs=0,pairsExamined=0;
 for(let kc=1;kc<=cap;kc++)for(const [g,q] of [[kc,kc+1],[kc+1,kc]]){
   for(let kb=1;kb<=cap;kb++)if(kb!==kc)for(const [bottomWidth,b] of [[kb,kb+1],[kb+1,kb]]){
     const r=bottomWidth-g;if(r<1)continue;
     for(const delta of [-1,1]){
       const c=b+q+delta,kl=Math.min(c,b+q);
       if(kl<1||kl>cap||kl===kc||kl===kb)continue;
       const side=c+bottomWidth,t=side-b-q;
       if(t<1||side%2)continue;
       const right=get(r,t+q),top=get(c+g,t);if(!right||!top)continue;
       sizeMatches++;
       const fixed=bit(kl)|bit(kb)|bit(kc),rightCandidates=right.filter(i=>!(masks[i]&fixed));
       const topCandidates=top.filter(i=>!(masks[i]&fixed));
       for(const i of rightCandidates){const used=fixed|masks[i];for(const j of topCandidates){
         pairsExamined++;if(used&masks[j])continue;compatiblePairs++;
         visit((used|masks[j]).toString(16),[side,c,b,g,q,r,t,i,j]);
       }}
     }
   }
 }
 return {components:rectangles.length,sizeMatches,pairsExamined,compatiblePairs};
}

export function assembleWindmill(rectangles,recipe,unpack) {
 const [side,c,b,g,q,r,t,i,j]=recipe;
 function placed(index,x,y,w,h){
   const [a,z,hex]=rectangles[index],tiles=unpack(index),transpose=a!==w;
   if(!((a===w&&z===h)||(a===h&&z===w)))throw Error("Incompatible panel orientation");
   let area=0,mask=0n;
   const result=tiles.map(([k,X,Y,W,H])=>{
     if(Math.min(W,H)!==k||Math.max(W,H)!==k+1||X<0||Y<0||X+W>a||Y+H>z)throw Error("Invalid rectangle cell");
     area+=W*H;mask|=1n<<BigInt(k-1);
     return transpose?[k,x+Y,y+X,H,W]:[k,x+X,y+Y,W,H];});
   if(area!==a*z||mask.toString(16)!==hex)throw Error("Component does not match certificate");
   return result;
 }
 const bottom=[Math.min(g+r,b),c,0,g+r,b],left=[Math.min(c,b+q),0,0,c,b+q],center=[Math.min(g,q),c,b,g,q];
 const tiles=[left,bottom,center,...placed(i,c+g,b,r,t+q),...placed(j,0,b+q,c+g,t)],rows=Array(side).fill(0n);
 let mask=0n;
 for(const [k,x,y,w,h] of tiles){
   const bit=1n<<BigInt(k-1);
   if(mask&bit||x<0||y<0||x+w>side||y+h>side||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("Invalid final oblong");
   mask|=bit;const stripe=((1n<<BigInt(w))-1n)<<BigInt(x);
   for(let y1=y;y1<y+h;y1++){if(rows[y1]&stripe)throw Error("Overlapping physical cells");rows[y1]|=stripe;}
 }
 if(rows.some(row=>row!==(1n<<BigInt(side))-1n))throw Error("Incomplete square");
 return {side,mask:mask.toString(16),tiles};
}
