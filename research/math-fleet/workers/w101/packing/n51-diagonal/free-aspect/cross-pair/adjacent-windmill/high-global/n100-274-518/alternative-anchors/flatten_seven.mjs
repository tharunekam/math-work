/** Recover a small primitive donor solely from its raw inventory and frame,
 * then flatten all slicing and seven-panel nodes into normalized coordinates. */
function flattenSeven(record,pattern,limit=2000000) {
  const labels=hex=>{let m=BigInt('0x'+hex),v=[];for(let k=1;m;k++,m>>=1n)if(m&1n)v.push(k);return v;};
  function orient(d,w,h,x=0,y=0){const [a,b,ps]=d;
    if(a===w&&b===h)return ps.map(([k,i,j,r,t])=>[k,x+i,y+j,r,t]);
    if(a===h&&b===w)return ps.map(([k,i,j,r,t])=>[k,x+j,y+i,t,r]);
    throw Error('Incompatible orientations');}
  function smallFrame(w,h,hex) {
    const ks=labels(hex).sort((a,b)=>b-a),roof=new Uint16Array(w),ps=[],dead=new Set();
    if(ks.length>=30)throw Error('Unexpected large primitive donor');
    let visits=0,stopped=false;
    function place(rem){
      if(!rem)return true;if(++visits>limit){stopped=true;return false;}
      let x=0,y=h;for(let z=0;z<w;z++)if(roof[z]<y){x=z;y=roof[z];}
      let end=x+1;while(end<w&&roof[end]===y)end++;const key=rem+'/'+String.fromCharCode(...roof);
      if(dead.has(key))return false;
      for(let v=rem;v;v&=v-1){const bit=v&-v,k=ks[31-Math.clz32(bit)];
        for(const [a,b]of [[k,k+1],[k+1,k]]){if(x+a>end||y+b>h)continue;
          roof.fill(y+b,x,x+a);ps.push([k,x,y,a,b]);if(place(rem^bit))return true;
          ps.pop();roof.fill(y,x,x+a);if(stopped)return false;}}
      if(dead.size<100000)dead.add(key);return false;
    }
    return place((1<<ks.length)-1)?{ps,visits}:null;
  }
  const memo=[],primitives=[];
  for(const [w,h,m,o]of record.dependencies){
    if(o[0]==='slice'){const [_,left,right,height,lw,rw]=o;
      const ps=orient(memo[left],lw,height).concat(orient(memo[right],rw,height,lw,0));
      memo.push([w,h,orient([lw+rw,height,ps],w,h)]);}
    else {const f=smallFrame(w,h,m);if(!f)return null;
      memo.push([w,h,f.ps]);primitives.push({width:w,height:h,mask:m,visits:f.visits,original:o});}
  }
  const X=[0],Y=[0];for(const a of record.xWidths)X.push(X.at(-1)+a);for(const b of record.yHeights)Y.push(Y.at(-1)+b);
  const tiles=pattern.map(([x,y,w,h],i)=>orient(memo[record.panels[i]],X[x+w]-X[x],Y[y+h]-Y[y],X[x],Y[y])).flat();
  const n=record.side,occupied=new Uint8Array(n*n);let m=0n;
  for(const [k,x,y,w,h]of tiles){const b=1n<<BigInt(k-1);
    if(m&b||x<0||y<0||x+w>n||y+h>n||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error('Raw fit');m|=b;
    for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(occupied[j*n+i]++)throw Error('Raw overlap');}
  if(m.toString(16)!==record.mask||occupied.some(v=>v!==1))throw Error('Area');
  return {mask:record.mask,side:n,labels:labels(record.mask),tiles:tiles.sort((a,b)=>a[0]-b[0]),primitives,checkedCells:n*n};
}
export {flattenSeven};