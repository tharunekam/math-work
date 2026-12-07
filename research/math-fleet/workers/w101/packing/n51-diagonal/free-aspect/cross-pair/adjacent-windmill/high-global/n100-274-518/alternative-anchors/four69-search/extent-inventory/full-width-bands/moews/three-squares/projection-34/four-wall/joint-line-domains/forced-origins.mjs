function constrainRectangleDomains(width,height,initial,labels,projection,table,maxRounds=10,inside=null){
 if(!projection.feasible)return projection;const {unit}=table,n=labels.length;
 const interval=(lo,hi)=>{lo=Math.max(0,lo);hi=Math.min(width,hi);return hi>lo?unit[hi-lo]<<BigInt(lo):0n;};
 const cells=Array.from({length:n},()=>[Array(height).fill(0n),Array(height).fill(0n)]);
 for(const [i,k]of labels.entries())for(let e=0;e<2;e++)for(const b of projection.items.get(k)[e]){
  const w=k+e,h=k+1-e;for(let y=b.ylo;y<b.yhi;y++)if(b.y&(1n<<BigInt(y))){let X=b.x;if(inside){let permitted=0n;for(let x=b.xlo;x<b.xhi;x++)if((X&(1n<<BigInt(x)))&&inside(k,x,y,w,h))permitted|=1n<<BigInt(x);X=permitted;}
   cells[i][e][y]|=X;}}
 const fixed=Array(height).fill(0n);for(const[,x,y,w,h]of initial){const span=interval(x,x+w);for(let z=y;z<y+h;z++)fixed[z]|=span;}
 function low(m){let skip=0;while(!(m&4294967295n)){m>>=32n;skip+=32;}const a=Number(m&4294967295n);return skip+31-Math.clz32(a&-a);}
 function high(m){const s=m.toString(16);return 4*(s.length-1)+31-Math.clz32(parseInt(s[0],16));}
 function lengthen(bits,span){let out=0n,part=bits,used=0;for(let len=1;span;len*=2,span>>=1){if(span&1){out|=part<<BigInt(used);used+=len;}part|=part<<BigInt(len);}return out;}
 const stats={rounds:0,uniqueCellsChanged:0,pairConstraintsChanged:0};
 const fail=reason=>({feasible:false,reason,stats});
 for(let pass=0;pass<maxRounds;pass++){stats.rounds++;let modified=false;const summary=[],footprints=[];
  for(let i=0;i<n;i++){const k=labels[i],bounds={right:width+1,left:-1,top:height+1,bottom:-1},area=Array(height).fill(0n);
   for(let e=0;e<=1;e++){const w=k+e,h=k+1-e,domain=cells[i][e],line=[],cache=new Map();let xunion=0n;
    for(let y=0;y<height;y++){const x=domain[y];xunion|=x;if(x){bounds.top=Math.min(bounds.top,y+h);bounds.bottom=Math.max(bounds.bottom,y);}
     if(!cache.has(x))cache.set(x,lengthen(x,w));line.push(cache.get(x));}
    if(!xunion)continue;bounds.right=Math.min(bounds.right,low(xunion)+w);bounds.left=Math.max(bounds.left,high(xunion));
    let or=line;for(let d=1;d*2<=h;d*=2){or=or.map((v,j)=>j>=d?v|or[j-d]:v);}
    const jump=h-2**Math.floor(Math.log2(h));for(let y=0;y<height;y++)area[y]|=or[y]|(y>=jump?or[y-jump]:0n);}
   if(bounds.left<0)return fail('empty domain '+k);summary.push(bounds);footprints.push(area);}
  const single=[];for(let y=0;y<height;y++){let once=fixed[y],twice=fixed[y];for(const f of footprints){twice|=once&f[y];once|=f[y];}if(once!==unit[width])return fail('uncoverable cell');single[y]=once&~twice;}
  for(let i=0;i<n;i++){const k=labels[i],f=footprints[i];let forcedX=0n,minY=height,maxY=-1;
   for(let y=0;y<height;y++){const required=single[y]&f[y];if(required){forcedX|=required;minY=Math.min(minY,y);maxY=y;}}
   const minX=forcedX?low(forcedX):width,maxX=forcedX?high(forcedX):-1;
   for(let e=0;e<=1;e++){const w=k+e,h=k+1-e,columns=forcedX?interval(maxX+1-w,minX+1):unit[width],d=cells[i][e];
    const neighbors=[];for(let j=0;j<n;j++)if(j!==i){const b=summary[j],forbidden=interval(b.left+1-w,b.right),lo=Math.max(0,b.bottom+1-h),hi=Math.min(height,b.top);if(forbidden&&lo<hi)neighbors.push([lo,hi,forbidden]);}
    for(let y=0;y<height;y++)if(d[y]){const old=d[y];let v=y<=minY&&y+h>maxY?old&columns:0n;if(v!==old)stats.uniqueCellsChanged++;
     const before=v;for(const [lo,hi,x]of neighbors)if(y>=lo&&y<hi)v&=~x;
     if(v!==before)stats.pairConstraintsChanged++;if(v!==old){modified=true;d[y]=v;}}}}
  if(!modified)break;
 }
 const ids=new Map(labels.map((k,i)=>[k,i]));
 function allowed(k,x,y,w,h){return !!(cells[ids.get(k)][w-k][y]&(1n<<BigInt(x)));}
 return {feasible:true,stats,cells,allowed};}
export {constrainRectangleDomains};
