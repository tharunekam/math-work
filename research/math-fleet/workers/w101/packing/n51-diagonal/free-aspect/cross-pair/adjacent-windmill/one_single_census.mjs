/** Enumerate square windmills with one distinguished raw oblong. Each
 * remaining position uses a directly certified rectangular inventory. */
export function oneSingleWindmillCensus({rectangles,cap,first=1,last=cap,requiredNewStart=null,visit}) {
 const full=(1n<<BigInt(cap))-1n,maxSide=Math.floor(Math.sqrt(cap*(cap+1)*(cap+2)/3));
 const groups=new Map(),oriented=[],masks=rectangles.map(row=>BigInt("0x"+row[2]));
 const stride=maxSide+1,key=(a,b)=>a*stride+b;
 for(let i=0;i<rectangles.length;i++){const [a,b]=rectangles[i];
   if(a<1||b>=maxSide||(masks[i]&~full))continue;
   for(const [w,h]of a===b?[[a,b]]:[[a,b],[b,a]]){
     const code=key(w,h);if(!groups.has(code)){groups.set(code,[]);oriented.push([w,h]);}
     groups.get(code).push(i);
   }
 }
 const stats={singleRange:[first,last],orientedShapes:oriented.length,frames:0,viable:0,intersections:0,layouts:0};
 for(let k=first;k<=last;k++){
   const forced=1n<<BigInt(k-1),framePool=new Map();
   function pool(a,b){const code=key(a,b);if(!framePool.has(code))
     framePool.set(code,(groups.get(code)??[]).filter(i=>!(masks[i]&forced)));
     return framePool.get(code);
   }
   function combine(side,c,b,g,q,single){const r=side-c-g,t=side-b-q;
     const slots=[[c,b+q],[g+r,b],[r,t+q],[c+g,t],[g,q]],refs=Array(5),vec=[];
     for(let i=0;i<5;i++){if(i===single){refs[i]=-k;continue;}
       const [u,v]=slots[i],candidates=pool(u,v);if(!candidates.length)return;vec.push([i,candidates]);}
     if(requiredNewStart!==null&&!vec.some(([,ids])=>ids.at(-1)>=requiredNewStart))return;
     stats.viable++;vec.sort((x,y)=>x[1].length-y[1].length);
     function join(pos,mask){if(pos===4){if(requiredNewStart!==null&&!refs.some(i=>i>=requiredNewStart))return;
       stats.layouts++;visit(mask.toString(16),[side,c,b,g,q,r,t,...refs]);return;}
       const [i,ids]=vec[pos];for(const id of ids){stats.intersections++;
         const m=masks[id];if(mask&m)continue;refs[i]=id;join(pos+1,mask|m);}
     }
     join(0,forced);
   }
   for(const [c,h] of [[k,k+1],[k+1,k]])for(let side=2*Math.ceil((Math.max(c,h)+1)/2);side<=maxSide;side+=2){
     const d=side-c,t=side-h,bs=[],gs=[];
     for(let b=1;b<h;b++)if(groups.has(key(d,b)))bs.push(b);
     for(let g=1;g<d;g++)if(groups.has(key(c+g,t)))gs.push(g);
     for(const b of bs)for(const g of gs){const q=h-b;if(!groups.has(key(g,q))||!groups.has(key(d-g,side-b)))continue;
       stats.frames++;combine(side,c,b,g,q,0);}
   }
   for(const [g,q]of [[k,k+1],[k+1,k]])for(const [c,h]of oriented){
     const b=h-q;if(b<1)continue;
     for(let side=2*Math.ceil((Math.max(c+g,h)+1)/2);side<=maxSide;side+=2){
       if(!groups.has(key(side-c,b))||!groups.has(key(c+g,side-h))||!groups.has(key(side-c-g,side-b)))continue;
       stats.frames++;combine(side,c,b,g,q,4);
     }
   }
 }
 return stats;
}
