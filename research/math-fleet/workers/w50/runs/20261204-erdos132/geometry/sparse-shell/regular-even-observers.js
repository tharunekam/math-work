'use strict';
const {field}=require('./pin-number-field.js');
function divide(p,q){const a=p.slice(),v=Array(p.length-q.length+1).fill(0);for(let k=v.length-1;k>=0;k--){v[k]=a[k+q.length-1];for(let j=0;j<q.length;j++)a[k+j]-=v[k]*q[j];}if(a.some(Boolean))throw Error('nonexact polynomial division');return v;}
function cyclo(n){let p=Array(n+1).fill(0);p[0]=-1;p[n]=1;for(let k=1;k<n;k++)if(n%k===0)p=divide(p,cyclo(k));return p;}
function realCyclo(n){const h=cyclo(n),d=(h.length-1)/2;if(!Number.isInteger(d)||d<2)throw Error('nonlinear real field required');const T=[[2],[0,1]];
 for(let j=2;j<=d;j++){const a=[0,...T[j-1]];T[j-2].forEach((x,k)=>a[k]-=x);T.push(a);}const out=Array(d+1).fill(0);out[0]=h[d];for(let j=1;j<=d;j++)T[j].forEach((x,k)=>out[k]+=h[d+j]*x);return out;}
function observers(n,palette){if(n%2||palette>=n)throw Error('even polygon and repeated spoke required');const s=n/2,extra=palette-s,poly=realCyclo(2*n),F=field(poly.map(String)),{r,add,sub,mul,div,sq,eq,key}=F,T=[r(2),r([0,1])];
 for(let j=2;j<=n;j++)T.push(sub(mul(T[1],T[j-1]),T[j-2]));const old=Array.from({length:s},(_,j)=>sub(r(2),T[2*j+2])),set=new Set(old.map(key)),axes=[];
 for(let axis=0;axis<=1;axis++){const cs=Array.from({length:s+1-axis},(_,j)=>T[2*j+axis]),need=cs.length-extra; if(need<2)throw Error('two old values required');
  const seen=new Set(),out=[];for(let j=0;j<cs.length;j++)for(let k=j+1;k<cs.length;k++)for(const a of old)for(const b of old)if(!eq(a,b)){
   const rho=div(sub(b,a),sub(cs[j],cs[k])),id=key(rho);if(seen.has(id))continue;seen.add(id);if(axis===0&&(eq(rho,r(1))||eq(rho,r(-1))))continue;
   const l=cs.map(t=>sub(add(r(1),sq(rho)),mul(rho,t))),fresh=l.filter(v=>!set.has(key(v)));if(fresh.length<=extra)out.push({rho:rho.map(String),fresh:fresh.map(v=>v.map(String))});
  }axes.push({axis,need,candidates:seen.size,observers:out});
 }return {n,palette,poly,axes};}
module.exports={realCyclo,observers};if(require.main===module)console.log(JSON.stringify(observers(Number(process.argv[2]),Number(process.argv[3]))));
