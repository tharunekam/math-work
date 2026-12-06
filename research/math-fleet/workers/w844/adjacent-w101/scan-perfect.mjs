/** Check signed lifts of a simple perfect squared rectangle in a prescribed
 * set of oblong labels. The underlying contact systems, integer elimination,
 * enumeration, and physical area verification are the W101 implementation.
 * This filter determines the candidate scale from the largest primitive square
 * and checks its label before evaluating the other affine offsets. */
function scanPerfectInventory(columns,rows,tiles,permitted,cap,geometry){
  const raw={w:columns,h:rows,tiles},scaled=tiles.map(([k,x,y])=>[k,x*rows,y*columns,k*rows,k*columns]);
  const crossings=geometry.fourCorners(scaled),maskOK=new Set(permitted),out=new Map();
  const minLabel=Math.min(...permitted),maxLabel=Math.max(...permitted);
  const stats={resolutions:2**crossings.length,singular:0,signs:0,lattice:0,distinctOffsets:0,
    compatibleShifts:0,physical:0,checkedCells:0};
  for(let joint=0;joint<2**crossings.length;joint++){
    const m=geometry.model(raw,joint);if(m.singular){stats.singular++;continue;}
    const {rhs,den,N,T,base,bound,ids}=m;
    // A simple perfect rectangle has pairwise distinct primitive side lengths.
    // Thus equal affine offsets can never represent identical functions of the scale.
    const spans=Array.from({length:T},(_,j)=>{
      const [l,r,b,t]=ids.slice(4*j,4*j+4);
      const side=base[r]-base[l];
      if(side!==base[t]-base[b]||side<=0)throw Error("Invalid primitive square contacts");
      return {l,r,b,t,side};
    });
    if(new Set(spans.map(q=>q.side)).size!==T)throw Error("Expected a perfect rectangle");
    spans.sort((p,q)=>q.side-p.side);
    const sums=rhs.map(r=>-r.reduce((a,b)=>a+b,0));
    const used=new Float64Array(maxLabel+1);
    let stamp=0;
    const offset=z=>sums[z]/den[z];
    const value=s=>Math.min(offset(s.r)-offset(s.l),offset(s.t)-offset(s.b));
    const first=spans[0];
    for(let i=0;i<2**T;i++){
      const gray=i^(i>>1);if(i){const bit=i&-i,j=31-Math.clz32(bit),step=(gray&bit)?2:-2;
        for(let r=0;r<sums.length;r++)sums[r]+=step*rhs[r][j];}
      stats.signs++;
      if(sums.some((s,j)=>den[j]?s%den[j]!==0:s!==0))continue;
      stats.lattice++;
      stats.distinctOffsets++;
      const d=value(first);
      const smallest=Math.ceil((minLabel-d)/first.side),largest=Math.floor((maxLabel-d)/first.side);
      for(let scale=smallest;scale<=largest;scale++){
        const k0=d+first.side*scale;
        if(!maskOK.has(k0))continue;
        used[k0]=++stamp;
        let viable=true;
        for(let j=1;j<spans.length;j++){
          const s=spans[j],k=value(s)+s.side*scale;
          if(!maskOK.has(k)||used[k]===stamp){viable=false;break;}
          used[k]=stamp;
        }
        if(!viable)continue;
        stats.compatibleShifts++;const at=j=>offset(j)+scale*base[j],width=at(bound[2]),height=at(bound[3]);
        if(width<=0||height<=0||width>cap||height>cap)continue;
        const rects=[];let area=0,mask=0n,fits=true;
        for(let j=0;j<T;j++){const [l,r,b,t]=ids.slice(4*j,4*j+4),x=at(l),y=at(b),w=at(r)-x,h=at(t)-y,k=Math.min(w,h);
          if(x<0||y<0||x+w>width||y+h>height||Math.abs(w-h)!==1||rects.some(([,X,Y,W,H])=>x<X+W&&X<x+w&&y<Y+H&&Y<y+h)){fits=false;break;}
          rects.push([k,x,y,w,h]);mask|=1n<<BigInt(k-1);area+=w*h;
        }
        if(!fits||area!==width*height)continue;stats.physical++;const hex=mask.toString(16),u=Math.min(width,height),v=Math.max(width,height);
        const key=[u,v,hex].join('/');if(out.has(key))continue;
        const canonical=width<=height?rects:rects.map(([k,x,y,w,h])=>[k,y,x,h,w]);
        const cells=Array(v).fill(0n);for(const [,x,y,w,h]of canonical){
          const strip=((1n<<BigInt(w))-1n)<<BigInt(x);for(let t=y;t<y+h;t++){if(cells[t]&strip)throw Error('Overlap');cells[t]|=strip;}}
        if(cells.some(c=>c!==(1n<<BigInt(u))-1n))throw Error('Hole');stats.checkedCells+=area;
        out.set(key,[u,v,hex,canonical,{grid:[columns,rows],joint,gray,scale}]);
      }
    }
  }
  return {grid:[columns,rows],crossings:crossings.length,stats,positive:[...out.values()]};
}

export {scanPerfectInventory};
