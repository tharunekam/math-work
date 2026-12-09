'use strict';
const F=1n<<52n;
function floor(a,b){if(b<0n)return floor(-a,-b);return a>=0n?a/b:-((-a+b-1n)/b);}
const ceil=(a,b)=>-floor(-a,b);
const fix=x=>[BigInt(x)*F,BigInt(x)*F],frac=(a,b)=>[floor(BigInt(a)*F,BigInt(b)),ceil(BigInt(a)*F,BigInt(b))];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]],neg=a=>[-a[1],-a[0]];
const lo=a=>a.reduce((x,y)=>x<y?x:y),hi=a=>a.reduce((x,y)=>x>y?x:y);
function mul(a,b){const z=a.flatMap(x=>b.map(y=>x*y));return [floor(lo(z),F),ceil(hi(z),F)];}
function div(a,b){if(b[0]<=0n&&b[1]>=0n)throw Error('uncertified divisor');const z=a.flatMap(x=>b.map(y=>[floor(x*F,y),ceil(x*F,y)]));return [lo(z.map(x=>x[0])),hi(z.map(x=>x[1]))];}
const sq=a=>a[0]<0n&&a[1]>0n?[0n,ceil(hi([a[0]*a[0],a[1]*a[1]]),F)]:mul(a,a);
function isqrt(x){if(x<0n)throw Error('sqrt');if(x<2n)return x;let a=x,b;for(;;){b=(a+x/a)/2n;if(b>=a)return a;a=b;}}
function sqrt(a){if(a[1]<0n)return null;const v=isqrt(a[1]*F);return [isqrt((a[0]<0n?0n:a[0])*F),v*v===a[1]*F?v:v+1n];}
function atanRecip(b){let t=fix(0),pow=BigInt(b);for(let j=0;j<35;j++){const s=frac(1n,pow*BigInt(2*j+1));t=(j%2?sub:add)(t,s);pow*=BigInt(b*b);}return [t[0]-1n,t[1]+1n];}
const PI=sub(mul(fix(16),atanRecip(5)),mul(fix(4),atanRecip(239))),cache=new Map();
function rot(j,N){j=(j%N+N)%N;const key=j+'/'+N;if(cache.has(key))return cache.get(key);if(j*2>N)j-=N;
 const x=mul(PI,frac(2*j,N));let term=fix(1),c=fix(1),s=fix(0);
 for(let k=1;k<=40;k++){term=div(mul(term,x),fix(k));if(k%2)s=(k%4===1?add:sub)(s,term);else c=(k%4===0?add:sub)(c,term);}
 const v=[[c[0]-1n,c[1]+1n],[s[0]-1n,s[1]+1n]];cache.set(key,v);return v;
}
const dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1])),pair=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],norm=a=>add(sq(a[0]),sq(a[1])),dist=(a,b)=>norm(pair(a,b));
const inter=(a,b)=>[hi([a[0],b[0]]),lo([a[1],b[1]])],meet=(a,b)=>a&&b&&a[0]<=b[1]&&b[0]<=a[1];
function triang(coords,labels){const [A,B,C]=coords,[a,b,c]=labels,u=pair(B,A),v=pair(C,A),r=sub(add(norm(u),a),b),s=sub(add(norm(v),a),c),det=mul(fix(2),sub(mul(u[0],v[1]),mul(u[1],v[0])));if(det[0]<=0n&&det[1]>=0n)return null;return [add(A[0],div(sub(mul(r,v[1]),mul(s,u[1])),det)),add(A[1],div(sub(mul(u[0],s),mul(v[0],r)),det))];}
function match(coords,rank,K=7){const ranks=Array(K+1).fill(null);for(let i=0;i<coords.length;i++)if(coords[i])for(let j=0;j<i;j++)if(coords[j]){
 const k=rank[i][j],v=dist(coords[i],coords[j]);if(ranks[k]){if(!meet(ranks[k],v))return null;ranks[k]=inter(ranks[k],v);}else ranks[k]=v;
 }for(let i=1;i<=K;i++)if(ranks[i])for(let j=1;j<i;j++)if(ranks[j]&&ranks[i][1]<=ranks[j][0])return null;return ranks;}
function xCandidates(coords,ranks,pins,O,rank,N,res){
 const known=pins.filter(i=>ranks[rank[O][i]]),xs=pins.map((p,i)=>[p,i]);if(known.length>=3){for(let i=2;i<known.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
 const tri=[known[k],known[j],known[i]],pt=triang(tri.map(a=>coords[a]),tri.map(a=>ranks[rank[a][O]]));if(pt)return [pt];}}
 const axes=[];for(const [a,i]of xs)for(const [b,j]of xs)if(i<j&&rank[O][a]===rank[O][b]){const t=(res[i]+res[j])%N;if(!axes.includes(t))axes.push(t);}
 if(axes.length>=2)return [[fix(0),fix(0)]];
 if(axes.length&&known.length){const e=rot(axes[0],2*N),p=known[0],u=dot(e,coords[p]),h=sqrt(sub(add(sq(u),ranks[rank[p][O]]),fix(1)));
 if(!h)return [];return [add(u,h),sub(u,h)].map(t=>e.map(v=>mul(v,t)));}
 if(known.length>=2){const [a,b]=known,A=coords[a],B=coords[b],v=pair(B,A),q=norm(v),u=div(sub(add(q,ranks[rank[a][O]]),ranks[rank[b][O]]),mul(fix(2),q)),h=sqrt(sub(div(ranks[rank[a][O]],q),sq(u)));
 if(!h)return [];return [h,neg(h)].map(t=>[add(A[0],sub(mul(u,v[0]),mul(t,v[1]))),add(A[1],add(mul(u,v[1]),mul(t,v[0])))]);}
 return null;
}
function extend(coords,ranks,need=3){
 const P=coords.filter(Boolean);let anchor=null;
 for(let i=2;i<P.length&&!anchor;i++)for(let j=1;j<i&&!anchor;j++)for(let k=0;k<j&&!anchor;k++)if(triang([P[k],P[j],P[i]],[fix(1),fix(1),fix(1)]))anchor=[P[k],P[j],P[i]];
 const bins=ranks.slice(1,-1);if(bins.some(v=>!v))return {unknown:true};const candidates=[];
 for(const a of bins)for(const b of bins)for(const c of bins){const v=triang(anchor,[a,b,c]);if(P.every(p=>bins.some(w=>meet(w,dist(v,p)))))candidates.push(v);}
 const adj=candidates.map((v,i)=>candidates.map((w,j)=>i!==j&&bins.some(x=>meet(x,dist(v,w)))));let max=0;function visit(ids,t){max=Math.max(max,t);if(t===need)return;while(ids.length){const i=ids.pop();visit(ids.filter(j=>adj[i][j]),t+1);}}visit(candidates.map((_,i)=>i),0);
 return {count:candidates.length,max};}
function runCircle(n,rank,pins,code){const [N,...res]=code,coords=Array(n).fill(null);pins.forEach((p,i)=>coords[p]=rot(res[i],N));const base=match(coords,rank);if(!base)return [];const extras=coords.map((x,i)=>x?null:i).filter(x=>x!==null),choices=extras.map(i=>xCandidates(coords,base,pins,i,rank,N,res));if(choices.includes(null))return [{unknown:true}];const out=[];function go(k){if(k===extras.length){const r=match(coords,rank);if(r)out.push(extend(coords,r));return;}for(const pt of choices[k]){coords[extras[k]]=pt;go(k+1);}coords[extras[k]]=null;}go(0);return out;}
module.exports={runCircle,extend,match,triang,rot,fix,frac,add,sub,mul,div,sq,sqrt,dist};