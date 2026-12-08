// Scaled coordinates are twice the actual ones. The coefficient array for each
// real algebraic expression uses 1,sqrt(3),sqrt(P),sqrt(3P),sqrt(Q),... .
// An identically zero difference of the real functions would have identically zero norm.
const trim=a=>{while(a.length && a.at(-1)===0n)a.pop();return a;};
const c=n=>n ? [BigInt(n)] : [];
const plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const neg=a=>a.map(v=>-v);
const minus=(a,b)=>plus(a,neg(b));
const times=(a,b)=>{const out=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;++i)
  for(let j=0;j<b.length;++j)out[i+j]+=a[i]*b[j]; return trim(out);};
const mulInt=(a,n)=>trim(a.map(v=>v*BigInt(n)));
const u=[0n,1n], u2=times(u,u);
const radical=[c(3),[3n,0n,2n,0n,-1n],[4n,0n,0n,0n,-1n],[4n,0n,-1n]];
const rank=1<<radical.length;
const units=Array.from({length:rank},(_,i)=>radical.reduce((v,x,j)=>(i>>j)&1?times(v,x):v,c(1)));
function mono(a,m=0){return Array.from({length:rank},(_,i)=>i===m?a:[]);}
const add=(a,b)=>a.map((r,i)=>plus(r,b[i]));
const sub=(a,b)=>a.map((r,i)=>minus(r,b[i]));
function multiply(a,b){
  const z=mono([]);
  for(let i=0;i<rank;++i) if(a[i].length) for(let j=0;j<rank;++j) if(b[j].length)
    z[i^j]=plus(z[i^j],times(times(a[i],b[j]),units[i&j]));
  return z;
}
function norm(a) {
  for(let bit=0;bit<radical.length;++bit)
    a=multiply(a,a.map((v,i)=>(i>>bit)&1?neg(v):v));
  if(a.slice(1).some(v=>v.length))throw Error('nonrational norm');
  return a[0];
}
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;};
const primitive=a=>{const d=a.reduce(gcd,0n);return d?a.map(x=>x/d):a;};
function stripEndpoints(a) {
  while(a.length&&a[0]===0n)a=a.slice(1);
  while(a.length>1&&a.reduce((x,y)=>x+y,0n)===0n){
    let b=Array(a.length-1).fill(0n),t=0n;
    for(let j=a.length-1;j>0;--j){t+=a[j];b[j-1]=t;}
    a=b;
  }
  return primitive(a);
}
const named=(a)=>a.map(x=>x.map(String).join(',')).join('|');
const one=mono(c(1)),two=mono(c(2)),zero=mono([]),twou=mono(mulInt(u,2));
const H=mono(c(1),2), Z=mono(c(1),4);
const pts=[[zero,zero],[two,zero],[one,mono(c(1),1)],
  [sub(one,mono(u2)),H],[add(one,mono(u2)),H],
  [two,twou],[zero,twou],[one,sub(H,Z)],
  [sub(two,mono(c(1),8)),mono(u)],[mono(c(1),8),mono(u)]];
const names=['a','c','x','u','v','b','d','y','l','r'];
let dist=[], rep=[], namedMap=new Map();
for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){
  const dx=sub(pts[i][0],pts[j][0]),dy=sub(pts[i][1],pts[j][1]),v=add(multiply(dx,dx),multiply(dy,dy));
  const id=named(v); if(!namedMap.has(id)){namedMap.set(id,dist.length);dist.push(v);rep.push([i,j]);}
}
const polys=[];
for(let i=0;i<dist.length;i++)for(let j=i+1;j<dist.length;j++){
  const poly=stripEndpoints(norm(sub(dist[i],dist[j])));if(!poly.length)throw Error('zero norm');
  if(poly.length>1)polys.push({i,j,poly});
}
function choose(n,k){let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r;}
function binomialTransform(a) {
  // Bernstein coefficients on [0,1], scaled by degree! to keep integers.
  const n=a.length-1;let fact=1n;for(let i=2;i<=n;i++)fact*=BigInt(i);
  return Array.from({length:n+1},(_,k)=>{
    let z=0n;for(let j=0;j<=k;j++)z+=a[j]*choose(k,j)*(fact/choose(n,j));return z;
  });
}
function halves(b) {
  const n=b.length-1,lo=[],hi=[];let row=b;
  for(let j=0;j<=n;j++){
    lo.push(row[0]<<BigInt(n-j));hi.push(row.at(-1)<<BigInt(n-j));
    row=row.slice(1).map((v,i)=>v+row[i]);
  }
  return [primitive(lo),primitive(hi.reverse())];
}
function maybe(b){return !(b.every(v=>v>0n)||b.every(v=>v<0n));}
function components(pairs) {
  const a=dist.map((_,i)=>i);function root(i){while(i!==a[i])i=a[i];return i;}
  for(const {i,j} of pairs)a[root(i)]=root(j);return new Set(a.map((_,i)=>root(i))).size;
}
const SCALE=1n<<60n;
const divFloor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const divCeil=(a,b)=>-divFloor(-a,b);
const constI=c=>[c*SCALE,c*SCALE];
const addI=(a,b)=>[a[0]+b[0],a[1]+b[1]];
function mulI(a,b){
  const p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];
  let lo=p[0],hi=p[0];for(const v of p){if(v<lo)lo=v;if(v>hi)hi=v;}
  return [divFloor(lo,SCALE),divCeil(hi,SCALE)];
}
function integerSqrt(n){
  if(n<0n)throw Error('negative square root');
  if(n<2n)return n;let x=n,y=(x+1n)/2n;
  while(y<x){x=y;y=(x+n/x)/2n;}return x;
}
function polyI(p,x){let r=constI(0n);for(let i=p.length-1;i>=0;i--)r=addI(mulI(r,x),constI(p[i]));return r;}
function distanceIntervals(k,a){
  const den=1n<<BigInt(k),x=[BigInt(a)*SCALE/den,BigInt(a+1)*SCALE/den];
  const sq=radical.map(p=>polyI(p,x)).map(([lo,hi])=>[integerSqrt(lo*SCALE),integerSqrt(hi*SCALE)+1n]);
  const basis=Array.from({length:rank},(_,i)=>sq.reduce((v,z,j)=>(i>>j)&1?mulI(v,z):v,constI(1n)));
  return dist.map(expr=>expr.reduce((t,p,i)=>addI(t,mulI(polyI(p,x),basis[i])),constI(0n)));
}
const subI=(a,b)=>[a[0]-b[1],a[1]-b[0]];
const sqrtI=q=>[integerSqrt(q[0]*SCALE),integerSqrt(q[1]*SCALE)+1n];
function dyadic(k,a){const den=1n<<BigInt(k);return [BigInt(a)*SCALE/den,BigInt(a+1)*SCALE/den];}
function evalExpr(expr,x){
  const rt=radical.map(p=>sqrtI(polyI(p,x)));
  const basis=Array.from({length:rank},(_,i)=>rt.reduce((v,z,j)=>(i>>j)&1?mulI(v,z):v,constI(1n)));
  return expr.reduce((t,p,i)=>addI(t,mulI(polyI(p,x),basis[i])),constI(0n));
}
function gap2(x,y){
  const u=subI(x[0],y[0]),v=subI(x[1],y[1]);return addI(mulI(u,u),mulI(v,v));
}
function division(a,b){
  if(a[0]<0n||b[0]<=0n)return null;
  return [divFloor(a[0]*SCALE,b[1]),divCeil(a[1]*SCALE,b[0])];
}
function extraSwitchPair(k,a){
  const x=dyadic(k,a), xy=pts.map(p=>p.map(v=>evalExpr(v,x)));
  const d=gap2(xy[4],xy[5]),D2=polyI([16n,0n,16n],x);
  const ratio=division(subI(constI(16n),d),subI(D2,d));
  if(!ratio)return 0;
  const factor=mulI(subI(constI(1n),sqrtI(ratio)),[SCALE/2n,SCALE/2n]);
  const q=[0,1].map(i=>mulI(factor,addI(xy[4][i],xy[5][i])));
  for(const idx of [0,1,3,6])if(gap2(q,xy[idx])[1]>=4n*SCALE)return 0;
  xy.push(q,[subI(constI(2n),q[0]),q[1]]);
  const gaps=[];
  for(let i=0;i<xy.length;i++)for(let j=0;j<i;j++)gaps.push(gap2(xy[i],xy[j]));
  gaps.sort((x,y)=>x[1]<y[1]?-1:x[1]>y[1]?1:0);
  let high=0n, count=0;for(const pair of gaps)if(pair[0]>high){high=pair[1];count++;}
  return count;
}
function firstSwitches(){
  const proof=[];
  for(const i of [0,3,4,6]){
    const dx=sub(pts[8][0],pts[i][0]),dy=sub(pts[8][1],pts[i][1]);
    const diff=sub(add(multiply(dx,dx),multiply(dy,dy)),mono(c(4)));
    const pw=stripEndpoints(norm(diff));if(!pw.length)throw Error('identically zero norm');
    let work=[[0,0,binomialTransform(pw)]],leaves=0,depth=0;
    while(work.length){
      const [k,a,poly]=work.pop(), sec=dyadic(k,a), at=evalExpr(diff,sec);
      depth=Math.max(depth,k);
      if(at[1]<0n){leaves++;continue;}
      if(!maybe(poly)){
        const m=(sec[0]+sec[1])/2n;
        if(evalExpr(diff,[m,m])[1]>=0n)throw Error('positive point in norm-free interval');
        leaves++;continue;
      }
      if(k>=26)throw Error('unresolved first switch');
      let [bl,bh]=halves(poly);work.push([k+1,2*a+1,bh],[k+1,2*a,bl]);
    }
    proof.push({center:names[i],leaves,depth});
  }
  return proof;
}
function run(){
  let unresolved=[], counts={},leaves=0,maxDepth=0;
  const initial=polys.map(({i,j,poly})=>({i,j,b:binomialTransform(poly)}));
  const work=[[0,0,initial]];
  while(work.length){
    const [k,a,rows]=work.pop(), inter=distanceIntervals(k,a);
    const possible=rows.filter(r=>maybe(r.b) && inter[r.i][1]>=inter[r.j][0] && inter[r.j][1]>=inter[r.i][0]);
    maxDepth=Math.max(maxDepth,k);
    if(components(possible)>=17 || extraSwitchPair(k,a)>=17){leaves++;counts[k]=(counts[k]||0)+1;continue;}
    if(k===22){unresolved.push([k,a,possible.map(r=>[r.i,r.j])]);continue;}
    let l=[],h=[];for(const {i,j,b} of possible){const [bl,bh]=halves(b);l.push({i,j,b:bl});h.push({i,j,b:bh});}
    work.push([k+1,2*a+1,h],[k+1,2*a,l]);
  }
  return {firstSwitches:firstSwitches(),representatives:rep.map(([i,j])=>names[i]+names[j]),norms:polys.length,maxDepth,leaves,counts,unresolved};
}
const result=run();
if(result.unresolved.length) throw Error('Unresolved parameter ranges');
console.log(JSON.stringify(result,null,2));
