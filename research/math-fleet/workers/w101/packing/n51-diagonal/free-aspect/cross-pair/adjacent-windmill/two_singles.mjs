/** The five positions below are left, bottom, right, top and center of a
 * nonslicing windmill. Compare the common side c+g+r = b+q+t.
 * Two opposite outer single oblongs would imply g+q <= 2 by subtracting
 * their two side differences. No 1x1 rectangle tiles with positive oblongs. */
export function twoSingleConfigurations(cap,available) {
 const limit=Math.floor(Math.sqrt(cap*(cap+1)*(cap+2)/3));
 const key=(a,b)=>Math.min(a,b)+"/"+Math.max(a,b),out=[],seen=new Set();
 function add(c,b,g,q,r,t,singles){
   const side=c+g+r;if(side!==b+q+t||side%2||side>limit||Math.min(c,b,g,q,r,t)<1)return;
   const dims=[[c,b+q],[g+r,b],[r,t+q],[c+g,t],[g,q]],refs=Array(5).fill(null);
   let fixed=0n;
   for(const j of singles){const [x,y]=dims[j],k=Math.min(x,y),bit=1n<<BigInt(k-1);
     if(k>cap||Math.abs(x-y)!==1||fixed&bit)return;fixed|=bit;refs[j]=-k;}
   const needs=[];for(let i=0;i<5;i++)if(refs[i]===null){
     const shape=key(...dims[i]);if(!available.has(shape))return;needs.push([i,shape]);}
   const signature=[...dims.flat(),...singles].join("/");
   if(seen.has(signature))return;seen.add(signature);
   out.push({side,c,b,g,q,r,t,fixed,refs,needs});
 }
 // Center and left are single tiles. The opposite right arm has dimensions
 // r by r+(g+q)+delta, where delta is the signed width-height difference of the left tile.
 for(const s of available){const [r,h]=s.split("/").map(Number),gap=h-r;if(gap<=0||gap%2)continue;
   for(const delta of [-1,1]){const k=(gap-delta-1)/2;if(k<1||k>cap)continue;
     for(const [g,q] of [[k,k+1],[k+1,k]])for(let l=1;l<=cap;l++)if(l!==k){
       const c=l+(delta===1?1:0),b=c-delta-q,t=g+r+delta;
       add(c,b,g,q,r,t,[0,4]);
     }
   }
 }
 // The bottom and left outer panels are single tiles. Their dimensions fix
 // the height of the central cell and the common outer square.
 for(let k=1;k<=cap;k++)for(const [c,h] of [[k,k+1],[k+1,k]])
 for(let l=1;l<=cap;l++)if(l!==k)for(const [d,b] of [[l,l+1],[l+1,l]]){
   const q=h-b,t=c+d-h;if(q<1||t<1)continue;
   for(let g=1;g<d;g++)add(c,b,g,q,d-g,t,[0,1]);
 }
 return out;
}

export function twoSingleSquareCensus(rectangles,configs,visit) {
 const groups=new Map(), masks=rectangles.map(q=>BigInt("0x"+q[2]));
 for(let i=0;i<rectangles.length;i++){const [u,v]=rectangles[i],s=u+"/"+v;
   if(!groups.has(s))groups.set(s,[]);groups.get(s).push(i);}
 const lookups=new Map();let layouts=0,firstPairs=0,tripleChecks=0,withArms=0;
 function pool(shape,fixed){const key=shape+":"+fixed.toString(16);
   if(!lookups.has(key))lookups.set(key,(groups.get(shape)??[]).filter(i=>!(masks[i]&fixed)));
   return lookups.get(key);}
 for(const a of configs){
   const slots=a.needs.map(([j,s])=>[j,pool(s,a.fixed)]).sort((x,y)=>x[1].length-y[1].length);
   if(!slots[0][1].length)continue;withArms++;
   for(const i of slots[0][1])for(const j of slots[1][1]){firstPairs++;
     if(masks[i]&masks[j])continue;const uv=masks[i]|masks[j];
     for(const k of slots[2][1]){tripleChecks++;if(uv&masks[k])continue;
       const refs=a.refs.slice();refs[slots[0][0]]=i;refs[slots[1][0]]=j;refs[slots[2][0]]=k;layouts++;
       visit((a.fixed|uv|masks[k]).toString(16),[a.side,a.c,a.b,a.g,a.q,a.r,a.t,...refs]);}
   }
 }
 return {rectangles:rectangles.length,configurations:configs.length,withArms,firstPairs,tripleChecks,layouts};
}

export function physicalTwoSingle(recipe,component) {
 const [side,c,b,g,q,r,t,...refs]=recipe,tiles=[],occupancy=Array(side).fill(0n);let mask=0n;
 const positions=[[0,0,c,b+q],[c,0,g+r,b],[c+g,b,r,t+q],[0,b+q,c+g,t],[c,b,g,q]];
 for(let i=0;i<5;i++){const [x,y,w,h]=positions[i],id=refs[i];
   if(id<0)tiles.push([-id,x,y,w,h]);
   else {const rects=component(id),swapped=w>h;for(const [k,A,B,W,H]of rects)
     tiles.push(swapped?[k,x+B,y+A,H,W]:[k,x+A,y+B,W,H]);}}
 for(const [k,x,y,w,h]of tiles){const bit=1n<<BigInt(k-1);
   if(mask&bit||Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>side||y+h>side)throw Error("Invalid windmill tile");
   mask|=bit;const stripe=((1n<<BigInt(w))-1n)<<BigInt(x);
   for(let l=y;l<y+h;l++){if(occupancy[l]&stripe)throw Error("Windmill overlap");occupancy[l]|=stripe;}}
 if(occupancy.some(x=>x!==((1n<<BigInt(side))-1n)))throw Error("Windmill gap");
 return {side,mask:mask.toString(16),tiles};
}
