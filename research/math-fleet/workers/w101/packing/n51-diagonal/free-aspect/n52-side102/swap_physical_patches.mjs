// Return positive replacements of complete rectangular patches in physical square tilings.
// Opposite corners of the patch must be tile vertices. Every intersection is tested,
// so a patch is admitted only when all intersecting tiles lie completely inside.
export function swapPhysicalPatches(boards,donors,side,maxLabel,wantedOrder,maxBoards=20000){
 const bit=k=>1n<<BigInt(k-1), accepted=new Map(),byShape=new Map(),knownPatches=new Map();
 function normalize(T,x,y,transpose){return T.map(([k,a,b,w,h])=>transpose?[k,b-y,a-x,h,w]:[k,a-x,b-y,w,h]);}
 function addDonor(w,h,T,mask){if(w>h){[w,h]=[h,w];T=normalize(T,0,0,true);}
  const key=w+','+h+','+T.length;
  if(!byShape.has(key))byShape.set(key,new Map);
  if(!byShape.get(key).has(mask))byShape.get(key).set(mask,{tiles:T,mask});}
 for(const d of donors)addDonor(d.width,d.height,d.tiles,BigInt('0x'+d.mask));
 for(let k=1;k<=maxLabel;k++)addDonor(k,k+1,[[k,0,0,k,k+1]],bit(k));
 function patches(z){
  const vertices=new Map,T=z.tiles;
  for(const [k,x,y,w,h] of T)for(const a of [x,x+w])for(const b of [y,y+h])vertices.set(a*(side+1)+b,[a,b]);
  const V=[...vertices.values()],patches=[];
  for(const [a,b]of V)for(const [c,d]of V){if(a>=c||b>=d||(a===0&&b===0&&c===side&&d===side))continue;
   if(!vertices.has(a*(side+1)+d)||!vertices.has(c*(side+1)+b))continue;
   let mm=0n,area=0;const group=[];
   for(const p of T){const[k,x,y,w,h]=p;if(x>=c||y>=d||x+w<=a||y+h<=b)continue;
    if(x<a||y<b||x+w>c||y+h>d){area=-1;break;}area+=w*h;mm|=bit(k);group.push(p);}
   if(area!==(c-a)*(d-b))continue;
   const w=c-a,h=d-b,norm=normalize(group,a,b,w>h);addDonor(Math.min(w,h),Math.max(w,h),norm,mm);
   patches.push({a,b,w,h,mm,order:group.length});
  }return patches;
 }
 for(const z of boards){const ps=patches(z);knownPatches.set(z.mask,ps);}
 const old=new Set(boards.map(z=>z.mask)),limit=1n<<BigInt(maxLabel);
 let tried=0;
 function check(T,m){const grid=new Uint8Array(side*side);let bits=0n;for(const [k,x,y,w,h] of T){
  if(Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>side||y+h>side||bits&bit(k))throw Error("invalid patch swap");
  bits|=bit(k);for(let i=x;i<x+w;i++)for(let j=y;j<y+h;j++)if(grid[i+side*j]++)throw Error("overlap in patch swap");
 }if(bits!==m||grid.some(v=>v!==1))throw Error("incomplete patch swap");}
 for(const z of boards){const m=BigInt('0x'+z.mask);
  for(const p of knownPatches.get(z.mask)){const {a,b,w,h,mm,order}=p,needed=wantedOrder-z.tiles.length+order;
   if(needed<=0)continue;const family=byShape.get(Math.min(w,h)+','+Math.max(w,h)+','+needed),rest=m^mm;
   if(!family)continue;for(const d of family.values()){tried++;if(d.mask&rest||d.mask===mm)continue;
    const mask=rest|d.mask,hex=mask.toString(16);if(mask>=limit||old.has(hex)||accepted.has(hex))continue;
    const patch=d.tiles.map(([k,x,y,u,v])=>w>h?[k,a+y,b+x,v,u]:[k,a+x,b+y,u,v]);
    const tiles=z.tiles.filter(t=>!(mm&bit(t[0]))).concat(patch);check(tiles,mask);
    accepted.set(hex,{mask:hex,tiles,parent:z.mask,patch:[a,b,w,h],remove:mm.toString(16),insert:d.mask.toString(16)});
    if(accepted.size>=maxBoards)return {tried,stopped:true,results:[...accepted.values()]};
   }
  }
 }
 return {tried,stopped:false,results:[...accepted.values()]};
}
