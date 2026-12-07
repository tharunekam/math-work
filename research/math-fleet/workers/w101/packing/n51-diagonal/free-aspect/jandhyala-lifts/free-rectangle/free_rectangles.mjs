import { contactGraph, inverseInteger } from '../../resta34/contact_lifts.mjs';
import { selectFrameBasis } from '../../diverse-tilings/diverse_contact_lifts.mjs';

// All ±1 orientations of the independent tile equations; pin one physical tile's width.
export function freeRectangles(tiles, allowed, limit, exhaustive = false, owners = null) {
  const G = contactGraph(tiles);
  const basis = selectFrameBasis(G);
  if (!basis.fullRank) throw Error('More than one free scale');
  const n = G.origin.length, m = n - 1, pin = tiles.reduce((p,t,i) => t[3] > tiles[p][3] ? i : p, 0);
  const [a,b] = G.regions[pin], row = Array(n).fill(0);
  if (a >= 0) row[a]--;
  row[b]++;
  const inv = inverseInteger([...basis.matrix.slice(0,-1), row]);
  if (!inv) throw Error('Pinned tile does not fix scale');
  const sign = Math.sign(Number(inv.den)), D = Math.abs(Number(inv.den));
  const B = inv.num.map(r => r.map(z => sign * Number(z)));
  if (m > 29 || !Number.isSafeInteger(D) || B.some(r => r.map(Math.abs).reduce((a,b)=>a+b,0) * (limit+2) >= 0x7fffffff)) throw Error('Input beyond checked integer range');
  const labels = new Set(allowed), widths = [...new Set(allowed.flatMap(k=>[k,k+1]))].filter(x=>x>0 && x<=limit);
  if (allowed.some(k=>!Number.isInteger(k)||k<1)) throw Error('Nonpositive label');
  const s = m >> 1, mod = v => (v % D + D) % D;
  function half(start,len) {
    const A = new Int32Array(n * 2**len);
    for (let i=0;i<n;i++) A[i]=-B[i].slice(start,start+len).reduce((a,b)=>a+b,0);
    for (let k=1;k<2**len;k++) {
      const bit=k&-k, col=start+31-Math.clz32(bit), prev=(k-bit)*n;
      for (let j=0;j<n;j++) A[k*n+j]=A[prev+j]+2*B[j][col];
    }
    return A;
  }
  const L=half(0,s), R=half(s,m-s), offsets=Array.from({length:2**s},(_,l)=>n*l);
  const pivots=[], codes=offsets.map(()=>0);
  for(let round=0;!exhaustive && round<3 && D**(round+1)<Number.MAX_SAFE_INTEGER;round++) {
    let best=-1, count=new Set(codes).size, newCodes=[];
    for(let j=0;j<n;j++) if(!pivots.includes(j)){
      const keys=offsets.map((o,i)=>codes[i]*D+mod(L[o+j])), size=new Set(keys).size;
      if(size>count){count=size;best=j;newCodes=keys;}
    }
    if(best<0)break;
    pivots.push(best);
    for(let i=0;i<codes.length;i++)codes[i]=newCodes[i];
    if(count===offsets.length)break;
  }
  const buckets=new Map();
  for(let i=0;i<codes.length;i++){const c=codes[i];if(!buckets.has(c))buckets.set(c,[]);buckets.get(c).push(i);}
  const x=new Int32Array(n), val=j=>j<0?0:x[j], found=new Map();
  let testing=0, integral=0, physical=0;
  function check(l,r,U){
    testing++;
    for(let j=0;j<n;j++){const v=L[l*n+j]+R[r*n+j]+U*B[j][m];if(v%D)return;x[j]=v/D;}
    if(val(b)-val(a)!==U)throw Error('Pin failed');
    integral++;
    const W=x[G.endx],H=x[G.endy];if(W<1||H<1||W>limit||H>limit)return;
    const seen=new Set(),boxes=[];let area=0,mask=0n,eligible=-1n;
    for(const [a,b,c,d] of G.regions){
      const X=val(a),Y=val(c),w=val(b)-X,h=val(d)-Y,k=Math.min(w,h);
      if(!labels.has(k)||seen.has(k)||Math.abs(w-h)!==1||X<0||Y<0||X+w>W||Y+h>H)return;
      if(owners){eligible &= owners[k] || 0n;if(!eligible)return;}
      seen.add(k);boxes.push([k,X,Y,w,h]);area+=w*h;mask|=1n<<BigInt(k-1);
    }
    if(area!==W*H)return;
    for(let i=0;i<boxes.length;i++)for(let j=0;j<i;j++){
      const [,X,Y,w,h]=boxes[i],[,u,v,p,q]=boxes[j];
      if(X<u+p && u<X+w && Y<v+q && v<Y+h)return;
    }
    physical++;
    const hex=mask.toString(16), key=[Math.min(W,H),Math.max(W,H),hex].join('/');
    if(!found.has(key))found.set(key,{key,geometry:[W,H,boxes],owners:owners ? eligible.toString(16) : undefined,orientations:[l,r],pinWidth:U});
  }
  for(let r=0;r<2**(m-s);r++)for(const U of widths){
    let c=0;for(const j of pivots)c=c*D+mod(-R[r*n+j]-U*B[j][m]);
    for(const l of buckets.get(c)||[])check(l,r,U);
  }
  return {tiles:tiles.length,independentSigns:m,pin,determinant:D,modularWalls:pivots,testing,integral,physical,rectangles:[...found.values()]};
}
