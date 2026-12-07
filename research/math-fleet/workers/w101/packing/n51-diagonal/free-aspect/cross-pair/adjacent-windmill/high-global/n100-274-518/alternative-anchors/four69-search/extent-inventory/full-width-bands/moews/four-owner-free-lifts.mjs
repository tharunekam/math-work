function edgeSystem(side,tiles,joinedCrossings) {
 const edges=[];
 for(const [,x,y,w,h] of tiles)edges.push([0,x,y,y+h],[0,x+w,y,y+h],[1,y,x,x+w],[1,y+h,x,x+w]);
 const par=edges.map((e,i)=>i);
 function root(i){while(i!==par[i]){par[i]=par[par[i]];i=par[i];}return i;}
 for (let i=0;i<edges.length;i++) for (let j=0;j<i;j++){
   const [axis,coordinate,low,high]=edges[i], [otherAxis,otherCoordinate,start,end]=edges[j];
   if(axis!==otherAxis || coordinate!==otherCoordinate)continue;
   const left=Math.max(low,start), right=Math.min(high,end);
   const point=axis===0?coordinate+","+left:left+","+coordinate;
   if(coordinate===0 || coordinate===side || left<right ||
      (left===right && joinedCrossings?.get(point)===axis)){
     par[root(i)]=root(j);
   }
 }
 const roots=[...new Set(edges.map((_,i)=>root(i)))],ids=edges.map((_,i)=>roots.indexOf(root(i))),n=roots.length,eqs=[];
 function eq(items){const row=Array(n).fill(0n);for(const [k,v] of items)row[k]+=BigInt(v);eqs.push(row);}
 function boundary(axis,c){return ids[edges.findIndex(e=>e[0]===axis&&e[1]===c)];}
 return {ids, bound:[boundary(0,0),boundary(1,0),boundary(0,side),boundary(1,side)],coord:roots.map(i=>edges[i][1])};}
function fourCorners(tiles) {
  const occurrences = new Map();
  for (const [,x,y,w,h] of tiles) for (const dx of [0,w]) for (const dy of [0,h]) {
    const point = [x+dx,y+dy].join(",");
    occurrences.set(point, 1 + (occurrences.get(point) || 0));
  }
  return [...occurrences].filter(([,n]) => n === 4).map(([point]) => point).sort();
}

// Equations 0 and 1 set the two frame origins to zero. Equation 2
// fixes width minus height. Each following tile has odd width minus height.
function decodeRectangle(row) {
  const [order,w,h,...sizes]=row,skyline=Array(w).fill(0),tiles=[];
  if(w<=h || sizes.length!==order) throw Error("Invalid rectangular source");
  for(const k of sizes) {
    const y=Math.min(...skyline),x=skyline.indexOf(y);
    if(k<1||x+k>w||y+k>h||skyline.slice(x,x+k).some(z=>z!==y))throw Error("Invalid floorplan");
    for(let j=x;j<x+k;j++)skyline[j]+=k;
    tiles.push([k,x,y,k,k]);
  }
  if(skyline.some(y=>y!==h))throw Error("Partial source");
  return {w,h,tiles};
}

function gcd(a,b) {
  if(a<0n)a=-a;if(b<0n)b=-b;
  while(b) [a,b]=[b,a%b];
  return a;
}
function bezout(a,b) {
  if(!b)return [a,1n,0n];
  const [d,x,y]=bezout(b,a%b);
  return [d,y,x-(a/b)*y];
}

function model(source,choice) {
  const {w,h,tiles}=source,T=tiles.length;
  // Independent axis scaling identifies only the contact graph with a square
  // box. All linear equations below use the unscaled, original coordinates.
  const scaled=tiles.map(([k,x,y])=>[k,x*h,y*w,k*h,k*w]);
  const crossings=fourCorners(scaled);
  const joins=new Map(crossings.map((k,i)=>[k,(choice>>i)&1]));
  const {ids,bound,coord}=edgeSystem(w*h,scaled,joins);
  const N=coord.length;
  const original=Array(N).fill(null);
  for(let j=0;j<T;j++) {
    const [k,x,y]=tiles[j];
    [x,x+k,y,y+k].forEach((v,i)=>{
      const q=ids[4*j+i];
      if(original[q]!==null&&original[q]!==v)throw Error("Conflicting source coordinate");
      original[q]=v;
    });
  }
  const g0=original.map(BigInt).reduce(gcd,0n),v=original.map(x=>BigInt(x)/g0);
  const gauge=Array(N).fill(0n);let d=0n;
  for(let i=0;i<N&&d!==1n;i++) if(v[i]) {
    const [next,a,b]=bezout(d,v[i]);
    for(let j=0;j<i;j++)gauge[j]*=a;
    gauge[i]=b;d=next;
  }
  if(d!==1n)throw Error("No primitive scale");
  const A=[];
  function eq(terms,sgn) {
    const row=Array(N+T).fill(0n);
    for(const [i,x] of terms) row[i]+=BigInt(x);
    if(sgn!==undefined)row[N+sgn]=1n;
    A.push(row);
  }
  eq([[bound[0],1]]);eq([[bound[1],1]]);
  A.push([...gauge,...Array(T).fill(0n)]);
  for(let j=0;j<T;j++) {
    const [l,r,b,u]=ids.slice(4*j,4*j+4);
    eq([[r,1],[l,-1],[b,1],[u,-1]],j);
  }
  let pivot=0;
  for(let j=0;j<N&&pivot<A.length;j++) {
    let k=pivot;while(k<A.length&&!A[k][j])k++;
    if(k===A.length)continue;
    [A[k],A[pivot]]=[A[pivot],A[k]];
    for(let i=0;i<A.length;i++)if(i!==pivot&&A[i][j]) {
      const a=A[pivot][j],b=A[i][j],r=A[i].map((x,c)=>a*x-b*A[pivot][c]);
      const f=r.reduce(gcd,0n);
      A[i]=f>1n?r.map(x=>x/f):r;
    }
    pivot++;
  }
  if(pivot!==N)return {singular:true,N,rank:pivot};
  const rhs=A.map(r=>r.slice(N).map(Number)),den=A.map((r,i)=>i<N?Number(r[i]):0);
  if(rhs.some(r=>r.reduce((s,v)=>s+Math.abs(v),0)>=2**47)||den.some(x=>!Number.isSafeInteger(x)))
    throw Error("Unsafe numerical range in integral elimination");
  return {ids,bound,base:v.map(Number),rhs,den,N,T,source};
}
/** Check signed lifts of a simple perfect squared rectangle in a prescribed
 * set of oblong labels. The underlying contact systems, integer elimination,
 * enumeration, and physical area verification are the W101 implementation.
 * This filter determines the candidate scale from the largest primitive square
 * and checks its label before evaluating the other affine offsets. */
function scanPerfectInventory(columns,rows,tiles,permitted,cap,geometry,ownerByLabel){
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
    // Precompute each linear form as a sum on two disjoint bit sets. For an
    // n-bit mask, sums[m] = sums[m without its lowest set bit] + 2*a[bit].
    // The model bounds every absolute row sum by 2^47, so these are exact
    // Float64 integers, including all intermediates and congruence checks.
    if(T>20)throw Error("This two-half enumerator supports at most 20 tiles");
    const lowBits=Math.floor(T/2),lowCount=2**lowBits,lowMask=lowCount-1;
    function half(coefficients) {
      const tab=new Float64Array(2**coefficients.length);
      tab[0]=-coefficients.reduce((a,b)=>a+b,0);
      for(let i=1;i<tab.length;i++){
        const bit=i&-i,index=31-Math.clz32(bit);
        tab[i]=tab[i-bit]+2*coefficients[index];
      }
      return tab;
    }
    const lo=rhs.map(r=>half(r.slice(0,lowBits)));
    const hi=rhs.map(r=>half(r.slice(lowBits)));
    // If every coefficient is a multiple of the denominator, every signed
    // sum is integral. A zero equation with zero coefficients is automatic.
    const checks=[];
    for(let j=0;j<rhs.length;j++) {
      if(rhs[j].some(a=>den[j]?a%den[j]!==0:a!==0))checks.push(j);
    }
    const used=new Float64Array(maxLabel+1);
    let stamp=0,il=0,ih=0;
    const numerator=j=>lo[j][il]+hi[j][ih];
    const offset=j=>numerator(j)/den[j];
    const value=s=>Math.min(offset(s.r)-offset(s.l),offset(s.t)-offset(s.b));
    const first=spans[0];
    for(let i=0;i<2**T;i++){
      const gray=i^(i>>1);il=gray&lowMask;ih=gray>>>lowBits;
      stats.signs++;
      let ok=true;
      for(const j of checks) {
        const n=numerator(j);
        if(den[j]?n%den[j]!==0:n!==0){ok=false;break;}
      }
      if(!ok)continue;
      stats.lattice++;
      stats.distinctOffsets++;
      const d=value(first);
      const smallest=Math.ceil((minLabel-d)/first.side),largest=Math.floor((maxLabel-d)/first.side);
      for(let scale=smallest;scale<=largest;scale++){
        const k0=d+first.side*scale;
        if(!maskOK.has(k0))continue;
        let owners=ownerByLabel[k0]; if(!owners)continue;
        used[k0]=++stamp;
        let viable=true;
        for(let j=1;j<spans.length;j++){
          const s=spans[j],k=value(s)+s.side*scale;
          owners&=ownerByLabel[k];if(!owners||!maskOK.has(k)||used[k]===stamp){viable=false;break;}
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
        out.set(key,[u,v,hex,canonical,{grid:[columns,rows],joint,gray,scale,owners}]);
      }
    }
  }
  return {grid:[columns,rows],crossings:crossings.length,stats,positive:[...out.values()]};
}



export { scanPerfectInventory,model,fourCorners,decodeRectangle };
