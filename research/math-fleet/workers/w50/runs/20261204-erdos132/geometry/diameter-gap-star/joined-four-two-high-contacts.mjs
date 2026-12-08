// Four joined diameters: the two high contacts and one low-low contact.
// This standalone proof reuses the multiquadratic norm and Sturm arithmetic
// from joined-five-four-switches.mjs at commit 1aad85fb8e40af37c2a405dad23ac3e12c68d1b0.
// All interval bounds and root counts use integers.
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
const radical=[c(3),[-1n,0n,4n],[4n,0n,-1n],[-1n,0n,6n,0n,-1n]];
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
const pts=[[zero,zero],[t4,zero],[two,H],[sub(t4,two),H],[half,mono(mulInt(u,2),4)],
 [rr,rh],[sub(t4,rr),rh],[half,sub(H,mono(c(2),8))]];

// The two outer hubs are points 0 and 1. The strict lower leaf is the
// positive low-angle intersection of the a diameter circle and the unit circle at u.
pts.push([add(mono(u2),mono(u,6)),sub(mono(u2,2),mono(u,4))]);
const keys=new Map(), vals=[], pairs=[];
for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){
  const dx=sub(pts[i][0],pts[j][0]),dy=sub(pts[i][1],pts[j][1]);
  const v=add(multiply(dx,dx),multiply(dy,dy));
  const k=named(v);if(!keys.has(k)){keys.set(k,vals.length);vals.push(v);pairs.push([])}
  pairs[keys.get(k)].push([j,i]);
}
const frames=[[-1,15],[4,11],[5,13],[6,13],[7,11]].map(([omitSite,target])=>({omitSite,target,
 rows:pairs.map((v,i)=>v.some(([a,b])=>a!==omitSite&&b!==omitSite)?i:-1).filter(i=>i>=0)}));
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

const upperNumer=283n,upperDen=200n;
const comparisons=new Map();
for(const frame of frames){
  const rows=frame.rows.slice(0,frame.target);
  for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
    const key=rows[j]+'/'+rows[i];if(comparisons.has(key))continue;
    const f=omit(norm(sub(vals[rows[i]],vals[rows[j]])));
    if(f.length===0)throw Error('zero norm '+key);
    const sf=primZ(exactDiv(f,zgcd(f,deriv(f))));
    comparisons.set(key,sf);
  }
}
function separated(ids,boxes){
  const sorted=ids.map(i=>boxes[i]).sort((u,v)=>u[1]<v[1]?-1:u[1]>v[1]?1:0);
  let out=0,hi=0n;
  for(const [a,b] of sorted)if(a>hi){out++;hi=b}
  return out;
}
const unique=new Map();for(const [label,pol]of comparisons){const key=pol.join(',');if(!unique.has(key))unique.set(key,{pol,labels:[]});unique.get(key).labels.push(label);}
let cases=0,totalRoots=0;let worst=frames.map(f=>f.rows.length);const summary=[];
for(const {pol,labels}of unique.values()){
  if(pol.length<2)continue;
  const seq=sturm(pol),lo=SCALE,hi=divCeil(upperNumer*SCALE,upperDen);
  if(evsign(pol,lo,SCALE)===0||evsign(pol,hi,SCALE)===0)throw Error('endpoint root');
  const num=variation(seq,lo,SCALE)-variation(seq,hi,SCALE);
  totalRoots+=num; const queue=[[lo,hi,num]];
  while(queue.length){const [left,right,n]=queue.pop();if(!n)continue;
    if(n===1&&right-left<(SCALE>>35n)){
      const ranges=vals.map(v=>at(v,[left,right]));
      const ranks=frames.map(f=>separated(f.rows,ranges));
      if(ranks.every((v,i)=>v>=frames[i].target)){
        for(let i=0;i<ranks.length;i++)worst[i]=Math.min(worst[i],ranks[i]);
        cases++;summary.push([labels[0],String(left),String(right),ranks]);continue;
      }
    }
    if(right-left<=4n)throw Error('unresolved cluster '+labels[0]+' '+Number(left)/Number(SCALE));
    let mid=(left+right)/2n;
    if(evsign(pol,mid,SCALE)===0)mid++;
    if(evsign(pol,mid,SCALE)===0)throw Error('two adjacent dyadic roots');
    const leftCount=variation(seq,left,SCALE)-variation(seq,mid,SCALE);
    queue.push([left,mid,leftCount],[mid,right,n-leftCount]);
  }
}
const pointNames=['a','c','u','v','x','r','l','y','b'];
const receipt={pointNames,rowRepresentatives:pairs.map(row=>row[0].map(i=>pointNames[i]).join('')),frames:frames.map((f,i)=>({omitted:f.omitSite,target:f.target,symbolicRows:f.rows.length,minimumIsolated:worst[i]})),
comparisons:comparisons.size,primitiveNorms:unique.size,realRootOccurrences:totalRoots,isolatedBoxes:cases,
integerScale:String(SCALE),diameterParameterRange:['1','283/200'],roots:summary};
console.log(JSON.stringify(receipt,null,2));
