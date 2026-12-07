/** Resolve each four-way junction of a repeated-square grid and test its
 * signed edge equations against a prescribed finite raw oblong inventory.
 * The original squared rectangle may have arbitrary square sizes. */
function scanSubinventory(columns,rows,tiles,permitted,cap,geometry){
  const raw={w:columns,h:rows,tiles},scaled=tiles.map(([k,x,y])=>[k,x*rows,y*columns,k*rows,k*columns]);
  const crossings=geometry.fourCorners(scaled),maskOK=new Set(permitted),out=new Map();
  const minLabel=Math.min(...permitted),maxLabel=Math.max(...permitted);
  const stats={resolutions:2**crossings.length,singular:0,signs:0,lattice:0,distinctOffsets:0,
    compatibleShifts:0,physical:0,checkedCells:0};
  for(let joint=0;joint<2**crossings.length;joint++){
    const m=geometry.model(raw,joint);if(m.singular){stats.singular++;continue;}
    const {rhs,den,N,T,base,bound,ids}=m;
    const sums=rhs.map(r=>-r.reduce((a,b)=>a+b,0)),offset=Array(N);
    for(let i=0;i<2**T;i++){
      const gray=i^(i>>1);if(i){const bit=i&-i,j=31-Math.clz32(bit),step=(gray&bit)?2:-2;
        for(let r=0;r<sums.length;r++)sums[r]+=step*rhs[r][j];}
      stats.signs++;
      if(sums.some((s,j)=>den[j]?s%den[j]!==0:s!==0))continue;
      stats.lattice++;for(let z=0;z<N;z++)offset[z]=sums[z]/den[z];
      const deltas=[],steps=[];
      for(let j=0;j<T;j++){const [l,r,b,t]=ids.slice(4*j,4*j+4);
        steps.push(base[r]-base[l]);if(steps[j]!==base[t]-base[b]||steps[j]<=0)throw Error('Bad primitive quilt square');
        deltas.push(Math.min(offset[r]-offset[l],offset[t]-offset[b]));}
      if(new Set(deltas.map((v,j)=>steps[j]+"/"+v)).size!==T)continue;stats.distinctOffsets++;
      let smallest=-Infinity,largest=Infinity;
      for(let j=0;j<T;j++){smallest=Math.max(smallest,Math.ceil((minLabel-deltas[j])/steps[j]));largest=Math.min(largest,Math.floor((maxLabel-deltas[j])/steps[j]));}
      for(let scale=smallest;scale<=largest;scale++){
        const target=deltas.map((d,j)=>steps[j]*scale+d);
        if(new Set(target).size!==T||!target.every(k=>maskOK.has(k)))continue;
        stats.compatibleShifts++;const at=j=>offset[j]+scale*base[j],width=at(bound[2]),height=at(bound[3]);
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
export {scanSubinventory};
