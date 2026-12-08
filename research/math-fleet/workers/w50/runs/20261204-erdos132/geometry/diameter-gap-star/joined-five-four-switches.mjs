// Work in the multiquadratic ring over Z[D] for the joined four-disk frame.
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
const names=['a','c','u','v','x','r','l','y'];let dist=[], rep=[], namedMap=new Map();
for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++){
  const dx=sub(pts[i][0],pts[j][0]),dy=sub(pts[i][1],pts[j][1]),v=add(multiply(dx,dx),multiply(dy,dy));
  const id=named(v); if(!namedMap.has(id)){namedMap.set(id,dist.length);dist.push(v);rep.push([i,j]);}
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
const dif=[];for(let i=0;i<dist.length;i++)for(let j=0;j<i;j++){const f=omit(norm(sub(dist[i],dist[j])));if(!f.length)throw Error('zero norm');dif.push({i,j,f});}
const combos=new Map();for(let i=0;i<dif.length;i++)for(let j=0;j<i;j++){const p=zgcd(dif[i].f,dif[j].f);if(p.length<=1)continue;const key=p.join(',');if(!combos.has(key)){const z=sturm(p);combos.set(key,{ids:[],p,roots:variation(z,1n,1n)-variation(z,283n,200n)});}combos.get(key).ids.push([j,i]);}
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
function rankAt(x){const ranges=dist.map(e=>at(e,x)).sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);let last=0n,n=0;for(const [lo,hi] of ranges)if(lo>last){last=hi;n++}return n}
const subI=(a,b)=>[a[0]-b[1],a[1]-b[0]];let receipts=[],extras=[];for(const q of combos.values()){if(!q.roots)continue;let l=SCALE,h=(283n*SCALE+199n)/200n;const t=sturm(q.p);if(q.roots!==1)throw Error('root count');
 for(let d=0;d<42;d++){const m=(l+h)/2n;if(variation(t,l,SCALE)-variation(t,m,SCALE)===1)h=m;else l=m;}
 const n=rankAt([l,h]);if(n<10){const D=[l,h],d2=mulI(D,D),den=mulI(constI(16n),d2),raw=pts.map(t=>t.map(e=>at(e,D)));
  for(let k=0;k<dist.length;k++){
    if(k===0||k===1)continue; // diameter ac or unit au, neither is possible for a strict lower leaf.
    const a=at(dist[k],D),ss=[divFloor(a[0]*SCALE,den[1]),divCeil(a[1]*SCALE,den[0])];
    if(ss[0]>=SCALE)continue;
    const f=mulI(constI(4n),d2), bx=subI(f,mulI(constI(2n),ss)),by=mulI(constI(2n),rt(mulI(ss,subI(f,ss))));
    const ran=dist.map(e=>at(e,D));for(const [px,py]of raw){const dx=subI(bx,px),dy=subI(by,py);ran.push(addI(mulI(dx,dx),mulI(dy,dy)))}
    ran.sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);let last=0n,c=0;for(const [lo,hi]of ran)if(lo>last){last=hi;c++}
    if(c<10)throw Error('low leaf failed '+k+'/'+c);
    extras.push([k,c]);
  }
 }receipts.push({forest:q.ids,root:[String(l),String(h)],rank:n});}
const result={rows:rep.map(([i,j])=>names[i]+names[j]),differences:dif.length,rootCandidates:receipts,strictLeaf:extras,scale:String(SCALE)};
console.log(JSON.stringify(result,null,2));