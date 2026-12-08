// Four joined diameters, exactly one high unit contact on the singleton side.
// Reuses the fixed-coordinate multiquadratic algebra of joined-four-two-high-contacts.mjs.
// Every coordinate is scaled by 4D. Pairwise equality implies vanishing norm.
const trim=a=>{while(a.length && a.at(-1)===0n)a.pop();return a;};
const c=n=>n ? [BigInt(n)] : [];
const plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const neg=a=>a.map(v=>-v);
const minus=(a,b)=>plus(a,neg(b));
const times=(a,b)=>{const out=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;++i)
  for(let j=0;j<b.length;++j)out[i+j]+=a[i]*b[j]; return trim(out);};
const mulInt=(a,n)=>trim(a.map(v=>v*BigInt(n)));
const u=[0n,1n], u2=times(u,u);
const radical=[c(3),[-1n,0n,4n],[4n,0n,-1n]];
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
const named=(a)=>a.map(x=>x.map(String).join(',')).join('|');
const zero=mono([]),oneZ=mono(c(1)),two=mono(c(2)),t4=mono(mulInt(u2,4)),half=mono(mulInt(u2,2));
const H=mono(c(2),2), rr=add(oneZ,mono(c(1),3)), rh=sub(mono(c(1),2),mono(c(1),1));

const pts=[[zero,zero],[t4,zero],[two,H],[half,mono(mulInt(u,2),4)],[rr,rh],
 [add(mono(u2),mono(u,6)),sub(mono(u2,2),mono(u,4))]];
const pointNames=['a','c','v','x','r','b'];
const representatives=[[0,1],[0,2],[2,3],[1,4],[3,4],[1,5],[3,5],[4,5]];
function lengthSquared(i,j){
 const dx=sub(pts[i][0],pts[j][0]),dy=sub(pts[i][1],pts[j][1]);
 return add(multiply(dx,dx),multiply(dy,dy));
}
const vals=representatives.map(([i,j])=>lengthSquared(i,j));
const distinctSymbols=new Set(vals.map(named));
if(distinctSymbols.size!==8)throw Error('fixed symbolic distances coincide');
for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){
 if(!distinctSymbols.has(named(lengthSquared(i,j))))throw Error('fixed pair missing from palette');
}
const scale=mulInt;const agcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const r=a%b;a=b;b=r}return a};
function primZ(a){const g=a.reduce(agcd,0n);if(!g)return [];const h=a.at(-1)<0n?-g:g;return a.map(v=>v/h)}
function zrem(a,b){let r=a.slice();while(r.length>=b.length){let i=r.length-b.length;let lead=r.at(-1),den=b.at(-1),h=agcd(lead,den);lead/=h;den/=h;r=minus(scale(r,den),Array(i).fill(0n).concat(scale(b,lead)));r=primZ(r)}return r}
function zgcd(a,b){a=primZ(a);b=primZ(b);while(b.length){const t=zrem(a,b);a=b;b=t}return a}
function exactDiv(a,b){if(!a.length)return [];const q=[];let r=a;while(r.length>=b.length){const at=r.length-b.length;if(r.at(-1)%b.at(-1)!==0n)throw Error('nonexact leading');const x=r.at(-1)/b.at(-1);q[at]=x;r=minus(r,Array(at).fill(0n).concat(scale(b,x)))}if(r.length)throw Error('nonexact remainder');return Array.from({length:q.length},(_,i)=>q[i]||0n)}
const unscale=a=>{const d=a.reduce(agcd,0n);return d?a.map(v=>v/d):[]};
function signedRem(a,b){let r=a;while(r.length>=b.length){const j=r.length-b.length;let lc=r.at(-1),bc=b.at(-1),g=agcd(lc,bc);if(bc<0n)g=-g;r=unscale(minus(scale(r,bc/g),Array(j).fill(0n).concat(scale(b,lc/g))))}return r}
const deriv=p=>trim(p.slice(1).map((v,i)=>v*BigInt(i+1)));
function sturm(p){if(p.length<2)return [p];let a=unscale(p),b=unscale(deriv(a));const rows=[a,b];while(b.length){const r=scale(signedRem(a,b),-1);if(!r.length)break;rows.push(r);a=b;b=r;}return rows}
const evsign=(p,x,y)=>{let v=0n,pow=1n;for(let i=p.length-1;i>=0;i--){v=x*v+p[i]*pow;pow*=y}return v>0n?1:v<0n?-1:0};
function variation(p,x,y){let last=0,r=0;for(const z of p){const s=evsign(z,x,y);if(s){if(last&&last!==s)r++;last=s}}return r}
function omit(p){p=primZ(p);for(const q of [[0n,1n],[-1n,1n],[1n,1n],[-2n,0n,1n]]){for(;;){const e=zgcd(p,q);if(e.length<2)break;p=primZ(exactDiv(p,e));}}return p;}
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

const rt=q=>[integerSqrt(q[0]*SCALE),integerSqrt(q[1]*SCALE)+1n];
function at(e,x){const parts=radical.map(v=>rt(polyI(v,x)));
 const bs=Array.from({length:rank},(_,i)=>parts.reduce((a,b,j)=>((i>>j)&1)?mulI(a,b):a,constI(1n)));
 return e.reduce((a,c,i)=>addI(a,mulI(polyI(c,x),bs[i])),constI(0n));}


const palette=vals.map((_,i)=>i),start=SCALE,finish=divCeil(283n*SCALE,200n);
const subI=(x,y)=>[x[0]-y[1],x[1]-y[0]],sqI=x=>mulI(x,x);
const disjoint=(x,y)=>x[0]>y[1]||y[0]>x[1];
function squarefreeNorm(x){
 const f=norm(x);if(!f.length)throw Error('identically zero norm');
 const p=omit(f);return primZ(exactDiv(p,zgcd(p,deriv(p))));
}
function isolate(sf,certify){
 const seq=sturm(sf);
 if(!evsign(sf,start,SCALE)||!evsign(sf,finish,SCALE))throw Error('endpoint root');
 const roots=variation(seq,start,SCALE)-variation(seq,finish,SCALE),stack=[[start,finish,roots]],out=[];
 while(stack.length){
  const [lo,hi,n]=stack.pop();if(!n)continue;
  if(n===1&&hi-lo<(SCALE>>38n)){
   const why=certify([lo,hi]);if(why){out.push([String(lo),String(hi),why]);continue}
  }
  if(hi-lo<=4n)throw Error('unresolved physical candidate at '+lo);
  let mid=(lo+hi)/2n;if(!evsign(sf,mid,SCALE))mid++;
  if(!evsign(sf,mid,SCALE)||mid>=hi)throw Error('overlapping dyadic roots');
  const count=variation(seq,lo,SCALE)-variation(seq,mid,SCALE);
  stack.push([lo,mid,count],[mid,hi,n-count]);
 }
 return out;
}
const first=[];
for(let i=0;i<8;i++)for(let j=0;j<i;j++){
 const sf=squarefreeNorm(sub(vals[i],vals[j]));
 const roots=isolate(sf,I=>disjoint(at(vals[i],I),at(vals[j],I))?'fixed positive lengths distinct':null);
 for(const entry of roots)first.push([j,i,...entry]);
}
const mul=multiply,sq=x=>mul(x,x);
const L=mul(two,pts[1][0]),M=mul(L,mul(two,pts[2][1])),denSq=sq(M),diam=vals[0];
const rows=[];
for(const tau of palette.filter(i=>![0,1,5].includes(i)))for(const eta of palette.filter(i=>i!==0&&i!==1)){
 const halfX=sub(mul(two,diam),vals[tau]),X=mul(halfX,mul(two,pts[2][1]));
 const Y=sub(mul(L,sub(add(diam,vals[1]),vals[eta])),mul(mul(two,pts[2][0]),halfX));
 const radial=sub(add(sq(X),sq(Y)),mul(diam,denSq)),sf=squarefreeNorm(radial);
 const roots=isolate(sf,I=>{
  const px=at(X,I),py=at(Y,I),den=at(M,I),d2=mulI(den,den);
  if(den[0]<=0n)throw Error('denominator sign');
  const eq=subI(addI(sqI(px),sqI(py)),mulI(at(diam,I),d2));
  if(disjoint(eq,[0n,0n]))return 'radial equation false at the positive radicals';
  const T=at(vals[tau],I),H=at(vals[eta],I),unit=at(vals[1],I),low=at(vals[5],I);
  if(T[1]<low[0]||T[0]>unit[1]||H[0]>unit[1]||py[1]<0n)return 'strict leaf order fails';
  const boxes=vals.map(v=>mulI(at(v,I),d2));
  for(let i=0;i<pts.length;i++){
   const dx=subI(px,mulI(den,at(pts[i][0],I))),dy=subI(py,mulI(den,at(pts[i][1],I)));
   const candidate=addI(sqI(dx),sqI(dy));
   if(boxes.every(v=>disjoint(candidate,v)))return 'ninth squared length to '+pointNames[i];
  }
  return null;
 });
 rows.push({tau,eta,squarefreeDegree:sf.length-1,roots});
}
console.log(JSON.stringify({positiveInterval:['1','sqrt(2)'],rootSearchUpper:'283/200',integerScale:String(SCALE),pointNames,
 representatives:representatives.map(([i,j])=>pointNames[i]+pointNames[j]),fixedComparisons:28,fixedRoots:first,
 observerAssignments:rows.length,observerRoots:rows.reduce((n,r)=>n+r.roots.length,0),rows},null,2));
