function collinearFour(){
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function frac(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const d=gcd(a,b);return [a/d,b/d]}
const add=(a,b)=>frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),sub=(a,b)=>frac(a[0]*b[1]-a[1]*b[0],a[1]*b[1]),mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]),div=(a,b)=>frac(a[0]*b[1],a[1]*b[0]),sq=a=>mul(a,a);
const key=a=>a[1]===1n?String(a[0]):a.join("/");
const rad=["1","4","9","16"], anchors=[0,2,3,4].map(n=>frac(n)), old=new Set(rad); const pts=new Map;
for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)for(const r of rad)for(const s of rad){
 let R=frac(r),S=frac(s),A=anchors[a],B=anchors[b],x=div(add(sub(R,S),sub(sq(B),sq(A))),mul(frac(2),sub(B,A)));let h=sub(R,sq(sub(x,A)));if(h[0]<0n)continue;
 let ds=anchors.map(c=>key(add(h,sq(sub(x,c)))));if(ds.includes("0"))continue;
 let exc=[...new Set(ds.filter(d=>!old.has(d)))];if(exc.length>1)continue;
 pts.set(key(x)+","+key(h),[key(x),key(h),exc[0]||"free",ds]);}
const q=[...new Set([...pts.values()].map(p=>p[2]))];const counts=q.map(v=>[v,[...pts.values()].filter(p=>p[2]===v||p[2]==="free").reduce((n,p)=>n+(p[1]==="0"?1:2),0)]);return {candidates:[...pts.values()],counts}}

function fiveHueCollinear(){
const gcdInt=(a,b)=>b?gcdInt(b,a%b):Math.abs(a),trim=p=>{if(!p.every(Number.isSafeInteger))throw Error("nonintegral or oversized coefficient");p=p.slice();while(p.length&&!p.at(-1))p.pop();return p};
const primitive=p=>{p=trim(p);if(!p.length)return p;const g=p.reduce(gcdInt,0)*(p.at(-1)<0?-1:1);return p.map(v=>v/g)};
const scale=(p,c)=>trim(p.map(x=>x*c)),add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0)+(q[i]||0))),sub=(p,q)=>add(p,scale(q,-1)),mul=(p,q)=>{let r=[];for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=(r[i+j]||0)+p[i]*q[j];return trim(r)};
const rem=(a,b)=>{a=primitive(a);b=primitive(b);while(a.length>=b.length){let shift=Array(a.length-b.length).fill(0).concat(b);a=primitive(sub(scale(a,b.at(-1)),scale(shift,a.at(-1))))}return a};
const gcd=(a,b)=>{a=primitive(a);b=primitive(b);while(b.length){let r=rem(a,b);a=b;b=r}return a};
const factors=p=>{p=primitive(p);if(p.length<2)return [];if(p.length===2)return [p];if(!p[0])return [[0,1],...factors(p.slice(1))];for(let den=1;den<=p.at(-1);den++)if(p.at(-1)%den===0)for(let m=1;m<=Math.abs(p[0]);m++)if(p[0]%m===0)for(const n of [m,-m]){if(gcdInt(n,den)!==1)continue;const linear=[-n,den];if(rem(p,linear).length)continue;let out=Array(p.length-1),acc=p.slice();for(let k=p.length-1;k;k--){out[k-1]=acc[k]/den;acc[k-1]+=n*out[k-1]}return [linear,...factors(out)]}return [p]};
const t=[0,1],t2=[0,0,1],c=[[1],[4],t2,[1,-2,1],[4,-4,1]],uniq=new Map,universals=[],items=[];for(let a=0;a<5;a++)for(let b=0;b<5;b++)for(let d=0;d<5;d++)for(let e=0;e<5;e++){
const x2=add(sub(c[a],c[b]),[1]),h4=sub(scale(c[a],4),mul(x2,x2));
const f=sub(add(c[d],c[a]),add(scale(c[b],2),[2]));
const g=sub(c[e],add(sub(c[a],mul(t,x2)),t2));const cg=gcd(f,g),row={labels:[a,b,d,e],f,g,x2,h4};items.push(row);if(!cg.length)universals.push(row);for(let fac of factors(cg))uniq.set(fac.join(","),fac)}
const collides=fac=>c.some((p,i)=>!rem(p,fac).length||c.some((q,j)=>i<j&&!rem(sub(p,q),fac).length));const result=[];for(const fac of uniq.values()){if(collides(fac))continue;const valid=items.filter(r=>!rem(r.f,fac).length&&!rem(r.g,fac).length);const at_anchors=valid.filter(r=>{if(rem(r.h4,fac).length)return false;return [[],[2],[4],scale(t,2)].some(q=>!rem(sub(q,r.x2),fac).length)});const extra=valid.filter(r=>!at_anchors.includes(r));let upper=extra.reduce((n,r)=>n+(rem(r.h4,fac).length?2:1),0);result.push({fac,rows:extra.map(r=>({labels:r.labels,x2:r.x2,h4:r.h4})),upper})}return {universals,result,c}}

const four = collinearFour(), five = fiveHueCollinear();
const str = JSON.stringify;
if (str(four.candidates.map(x=>x.slice(0,3)).sort()) !== str([["1","0","free"],["-1","0","25"],["5","0","25"],["6","0","36"],["7/2","15/4","6"]].sort())) throw Error("four-hue census");
for(const row of five.result){const [u,v]=row.fac;
 if(row.fac.length!==2)throw Error("nonlinear surviving factor");
 for(const {h4} of row.rows){const z=h4.reduce((s,c,k)=>s+c*(-u)**k*v**(h4.length-1-k),0);if(z!==0)throw Error("nonzero ordinate");}}
if(five.universals.length || five.result.length!==6)throw Error("five-hue census");
console.log(JSON.stringify({four,five},null,2));