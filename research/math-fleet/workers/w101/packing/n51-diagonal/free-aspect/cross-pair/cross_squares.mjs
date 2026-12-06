import {edgeSystem} from "../../signed_squared_square_lifts.mjs";
import {fourCorners} from "../cpss/scan_isomers.mjs";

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
function geometry(m,offset,scale,cap) {
  const {w,h,tiles}=m.source,at=i=>offset[i]+scale*m.base[i];
  const W=at(m.bound[2]),H=at(m.bound[3]);
  if(W<1||H<1||W>cap||H>cap||W===H)return null;
  let mask=0n,area=0,weighted=0;
  const rects=[];
  for(let j=0;j<m.T;j++) {
    const [l,r,b,u]=m.ids.slice(4*j,4*j+4),x=at(l),y=at(b),width=at(r)-x,height=at(u)-y,k=Math.min(width,height);
    if(![x,y,width,height].every(Number.isSafeInteger))throw Error("Nonintegral coordinate");
    if(k<1||Math.abs(width-height)!==1||x<0||y<0||x+width>W||y+height>H)return null;
    const bit=1n<<BigInt(k-1);
    if(mask&bit || rects.some(([,X,Y,a,b])=>x<X+a&&X<x+width&&y<Y+b&&Y<y+height))return null;
    rects.push([k,x,y,width,height]);mask|=bit;area+=width*height;
    weighted+=tiles[j][0]*(width-height);
  }
  if(area!==W*H)return null;
  if(weighted!==h*W-w*H)throw Error("Original-square weighted boundary balance failed");
  return W<H?{u:W,v:H,mask,rects}:{u:H,v:W,mask,rects:rects.map(([k,x,y,a,b])=>[k,y,x,b,a])};
}
function enumerateModel(m,cap,visit) {
  if(m.singular)return {singular:true,N:m.N,rank:m.rank};
  const {rhs,den,N,T,base,bound}=m;
  const sums=rhs.map(r=>-r.reduce((a,b)=>a+b,0)), q=Array(N).fill(0);
  let signs=0,lattice=0,placements=0;
  for(let i=0;i<2**T;i++) {
    const gray=i^(i>>1);
    if(i) {
      const bit=i&-i,j=31-Math.clz32(bit),dir=(gray&bit)?2:-2;
      for(let r=0;r<sums.length;r++)sums[r]+=dir*rhs[r][j];
    }
    signs++;
    if(sums.some((s,j)=>den[j]?s%den[j]!==0:s!==0))continue;
    lattice++;
    for(let z=0;z<N;z++)q[z]=sums[z]/den[z];
    const x=bound[2],y=bound[3];
    const lo=Math.max(Math.ceil((1-q[x])/base[x]),Math.ceil((1-q[y])/base[y]));
    const hi=Math.min(Math.floor((cap-q[x])/base[x]),Math.floor((cap-q[y])/base[y]));
    for(let t=lo;t<=hi;t++) {
      const geo=geometry(m,q,t,cap);
      if(geo){placements++;visit(geo,gray,t);}
    }
  }
  return {signs,lattice,placements};
}
function materialize(m,gray,scale,cap) {
  const sums=m.rhs.map(r=>r.reduce((s,x,j)=>s+((gray>>j)&1?x:-x),0));
  for(let j=0;j<sums.length;j++)if(m.den[j]?sums[j]%m.den[j]!==0:sums[j]!==0)
    throw Error("Non-integral witness");
  return geometry(m,sums.slice(0,m.N).map((x,j)=>x/m.den[j]),scale,cap);
}

function assembleCross(a,b) {
  const {u,v}=a;
  if(a.u!==b.u-1||a.v!==b.v-1||u>=v)throw Error("Mismatched dimensions");
  const bits=(1n<<BigInt(u-1))|(1n<<BigInt(v-1));
  if((a.mask&b.mask)||((a.mask|b.mask)&bits))throw Error("Repeated label in cross");
  const side=u+v+1;
  const boxes=[...a.rects,[v,u,0,v+1,v],[u,0,v,u,u+1],
      ...b.rects.map(([k,x,y,w,h])=>[k,u+y,v+x,h,w])];
  let total=0,mask=0n;
  for(const [i,[k,x,y,w,h]] of boxes.entries()) {
    if(k<1||Math.min(w,h)!==k||Math.abs(w-h)!==1||x<0||y<0||x+w>side||y+h>side)
      throw Error("Invalid outer square");
    const bit=1n<<BigInt(k-1);
    if(mask&bit||boxes.slice(0,i).some(([,X,Y,W,H])=>x<X+W&&X<x+w&&y<Y+H&&Y<y+h))
      throw Error("Overlapping square witness");
    mask|=bit;total+=w*h;
  }
  if(total!==side*side||mask!==(a.mask|b.mask|bits))throw Error("Bad output area or mask");
  return {side,mask:mask.toString(16),boxes};
}
function indexRectangles(rows,cap) {
  const bins=new Map(),models=new Map(),counts=[];
  for(const [i,row] of rows.entries()) {
    const seed=decodeRectangle(row),n=fourCorners(seed.tiles).length,parts=[];
    for(let choice=0;choice<2**n;choice++) {
      const m=model(seed,choice),name=i+","+choice;models.set(name,m);
      parts.push(enumerateModel(m,cap,(geo,gray,scale)=>{
        const key=geo.u+","+geo.v;
        if(!bins.has(key))bins.set(key,new Map());
        if(!bins.get(key).has(geo.mask))bins.get(key).set(geo.mask,[i,choice,gray,scale]);
      }));
    }
    counts.push(parts);
  }
  return {bins,models,counts};
}
function pairRectangles(index,cap,visit) {
  let dimensionPairs=0,tested=0,compatible=0;
  for(const [key,small] of index.bins) {
    const [u,v]=key.split(",").map(Number);
    if ((u+v)%2!==1)continue;
    const large=index.bins.get((u+1)+","+(v+1));if(!large)continue;
    const bits=(1n<<BigInt(u-1))|(1n<<BigInt(v-1));
    const left=[...small].filter(([m])=>!(m&bits)),right=[...large].filter(([m])=>!(m&bits));
    if(!left.length||!right.length)continue;
    dimensionPairs++;
    for(const [x,a] of left)for(const [y,b] of right){
      tested++;
      if(x&y)continue;
      compatible++;visit(x|y|bits,u,v,a,b);
    }
  }
  return {dimensionPairs,tested,compatible};
}
function replayCross(index,a,b,cap) {
  const build=([i,j,gray,scale])=>materialize(index.models.get(i+","+j),gray,scale,cap);
  return assembleCross(build(a),build(b));
}

export {decodeRectangle,model,geometry,enumerateModel,materialize,indexRectangles,pairRectangles,assembleCross,replayCross};
