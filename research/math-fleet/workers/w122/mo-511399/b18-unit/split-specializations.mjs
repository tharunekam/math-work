const abs=a=>a<0n?-a:a;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
function rat(a,b=1n){if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return {a:a/g,b:b/g}}
const add=(u,v)=>rat(u.a*v.b+u.b*v.a,u.b*v.b),sub=(u,v)=>rat(u.a*v.b-u.b*v.a,u.b*v.b),mul=(u,v)=>rat(u.a*v.a,u.b*v.b),div=(u,v)=>rat(u.a*v.b,u.b*v.a);
const zero=rat(0n),one=rat(1n),coeff=(p,j)=>p[j]??zero;
const psum=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(coeff(p,i),coeff(q,i)));
function pmul(p,q){const r=Array(p.length+q.length-1).fill(zero);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=add(r[i+j],mul(p[i],q[j]));return r}
const at=(p,t)=>p.reduceRight((u,v)=>add(mul(u,t),v),zero),diff=p=>p.slice(1).map((v,i)=>mul(v,rat(BigInt(i+1))));
const fmt=z=>z.b===1n?String(z.a):z.a+'/'+z.b;
function allFixedCoefficients(mark){
 const P=mark.p.map(BigInt),den=BigInt(mark.d),d=P.length-1;if(d<1||d%2)return null;const lead=P[d],n=d/2,v=Array(n+1).fill(zero);v[n]=rat(lead);
 for(let j=n-1;j>=0;j--){let t=rat(P[n+j]*lead);for(let i=j+1;i<n;i++)t=sub(t,mul(v[i],v[n+j-i]));v[j]=div(t,rat(2n*lead));}
 for(let h=n-1;h>=1;h--){let t=rat(P[h]*lead);for(let j=0;j<=h;j++)t=sub(t,mul(v[j],v[h-j]));if(t.a)return null;}
 const K=sub(rat(P[0]*lead),mul(v[0],v[0]));if(K.a>=0n)return null;
 const a=div(rat(-lead*den),K);if(a.b!==1n)return {rational:fmt(a),normalizedNegativeConstant:fmt(K)};return {integer:fmt(a),normalizedNegativeConstant:fmt(K)};
}


function oddDegree(poly,p){const n=z=>(z%p+p)%p,trim=a=>{while(a.length>1&&!a.at(-1))a.pop();return a;},inv=new Uint32Array(p);inv[1]=1;for(let j=2;j<p;j++)inv[j]=(p-Math.floor(p/j)*inv[p%j]%p)%p;
const monic=a=>{const f=inv[a.at(-1)];return f?a.map(t=>t*f%p):[0];},div=(a,b)=>{let r=[...a],q=Array(Math.max(1,a.length-b.length+1)).fill(0);const v=inv[b.at(-1)];while(r.length>=b.length&&(r.length>1||r[0])){const j=r.length-b.length,t=v*r.at(-1)%p;q[j]=t;for(let k=0;k<b.length;k++)r[k+j]=n(r[k+j]-t*b[k]);trim(r);}return [trim(q),r];},gcd=(a,b)=>{while(b.length>1||b[0]){const r=div(a,b)[1];a=b;b=r;}return monic(a);};
const f=poly.map(z=>Number((z%BigInt(p)+BigInt(p))%BigInt(p)));if(!f.at(-1))return -1;if(f.length<=1)return 0;const fp=f.slice(1).map((c,i)=>c*(i+1)%p);let C=gcd(f,fp),w=div(f,C)[0],i=1,deg=0;while(w.length>1){const y=gcd(w,C),z=div(w,y)[0];if(i%2)deg+=z.length-1;C=div(C,y)[0];w=y;i++;}return deg;}
function generateMarks(points,unit,steps){
const trim=p=>{let q=[...p];while(q.length>1&&!q.at(-1))q.pop();return q},add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));function mul(p,q){const a=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]+=p[i]*q[j];return trim(a);}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}function f(p,d=1n){const a=trim(p),g=a.reduce((t,k)=>gcd(t,k),d);return {p:a.map(v=>v/g),d:d/g}}const sum=(a,b,s=1n)=>f(add(mul([b.d],a.p),mul([a.d*s],b.p)),a.d*b.d),prod=(a,b)=>f(mul(a.p,b.p),a.d*b.d);
const U=f(unit.ur.map(BigInt),8n),V=f(unit.vr.map(BigInt),8n),C=f([8n,970n,38880n,518400n]),two=f([2n]),four=f([4n]),j0=f([1n]);
const U2=sum(prod(two,prod(U,U)),j0,-1n),V2C=prod(four,prod(prod(V,V),C)),UV=prod(four,prod(U,V)),twice=prod(two,U2),offset=prod(two,V2C);const seen=new Set(),out=[];
for(let i=0;i<points.length;i++){const x=f(points[i].x.map(BigInt)),y=f(points[i].y.map(BigInt));for(const s of [-1,1]){let a=x,b=sum(sum(prod(U2,x),V2C),prod(UV,y),BigInt(s));for(let k=1;k<=steps;k++){const key=b.p.join(',')+'/'+b.d;if(!seen.has(key)){seen.add(key);out.push({seed:i,sign:s,step:k,p:b.p.map(String),d:String(b.d)});}const c=sum(sum(prod(twice,b),a,-1n),offset);a=b;b=c;}}}return out;}
import {enumerate} from './polynomial-cover.mjs';
const r=enumerate(),seeds=[{x:['0'],y:['1']},...r.points],lifts=generateMarks(seeds,r.unit,4),reduced=r.points.filter(z=>z.degree>0).map(z=>({p:z.x,d:'1'}));const low=[...reduced,...lifts.filter(z=>z.step<=3&&z.p.length<=41)];if(low.length!==61||low.some(z=>allFixedCoefficients(z)!==null))throw Error('constant first coefficient');const u=new Map;for(const z of [...reduced,...lifts])if(z.p.length>1&&z.p.length<=49)u.set(z.p.join(',')+'/'+z.d,z);const rows=[...u.values()].map(z=>{const P=z.p.map(t=>8n*BigInt(t));P[0]+=BigInt(z.d);return {degree:z.p.length-1,origin:z.p[0]+'/'+z.d,odd:[1009,1013].map(p=>oddDegree(P,p))};});const kept=rows.filter(z=>Math.max(...z.odd)<=2);if(rows.length!==72||kept.length!==2||kept[0].degree!==1||kept[1].degree!==2)throw Error('odd degree');if(oddDegree([-31000n,-1243191n,-16549920n,518400n],7)!==3)throw Error('linear exception');console.log(JSON.stringify({fixedFirst:low.length,rows,kept}));
