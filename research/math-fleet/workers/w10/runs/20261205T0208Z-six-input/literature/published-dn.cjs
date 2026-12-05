const j=(v)=>JSON.stringify(v,(_,a)=>typeof a==='bigint'?a.toString():a);
const abs=n=>n<0n?-n:n;
function gcd(a,b){while(b)[a,b]=[b,a%b];return abs(a)}
const lcm=(a,b)=>a/gcd(a,b)*b;
function q(n,d=1n){if(!d)throw Error('zero denom');if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const Q=(n)=>q(BigInt(n)),add=(x,y)=>q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>q(x[0]*y[1],x[1]*y[0]),cmp=(x,y)=>{let d=sub(x,y)[0];return d<0n?-1:d>0n?1:0},sq=x=>mul(x,x);
function isqrt(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}} 
const exact=n=>{if(n<0n)return null;let s=isqrt(n);return s*s===n?s:null};
function val(p,t){let y=0n;for(let i=p.length-1;i>=0;i--)y=y*t+p[i];return y}
function V(p,t){let y=Q(0);for(let i=p.length-1;i>=0;i--)y=add(mul(y,t),Q(p[i]));return y}
const der=p=>p.slice(1).map((v,i)=>v*BigInt(i+1));
function pointadd(F,P,R){if(!P)return R;if(!R)return P;let [x,y]=P,[z,w]=R,m;if(cmp(x,z)){m=div(sub(w,y),sub(z,x))}else{if(!cmp(y,neg(w)))return null;m=div(V(der(F),x),mul(Q(2),y))}let t=sub(sub(div(sub(sq(m),Q(F[2])),Q(F[3])),x),z),v=sub(mul(m,sub(x,t)),y);if(cmp(sq(v),V(F,t)))throw Error('pointadd');return [t,v]}
function pmul(F,P,k){if(k<0)return pmul(F,[P[0],neg(P[1])],-k);let ans=null;while(k){if(k%2)ans=pointadd(F,ans,P);P=pointadd(F,P,P);k=Math.floor(k/2)}return ans}
function gcdQ(a,b){return q(gcd(a[0],b[0]),lcm(a[1],b[1]))}
function cliqueNormalization(branches,coords,need=6){let ys=[],stats={n:coords.length,need,graphs:0,edges:0,sixCliques:0,origins:0},details=[];for(let pole=-1;pole<3;pole++){let map=t=>pole===-1?t:div(Q(1),sub(t,branches[pole])),rs=(pole===-1?branches:[Q(0),...branches.filter((_,i)=>i!==pole).map(map)]).slice().sort(cmp),W=sub(rs[2],rs[0]),Z=coords.map(map);for(let sign of [1n,-1n]){stats.graphs++;let outside=sign===1n?rs[2]:rs[0],far=sign===1n?rs[0]:rs[2],z=Z.filter(v=>cmp(mul(Q(sign),sub(v,far)),mul(Q(2),W))>0),v=z.map(t=>mul(Q(sign),sub(t,far))),N=z.length,E=Array.from({length:N},()=>Array(N).fill(false));for(let i=0;i<N;i++)for(let l=i+1;l<N;l++)if(cmp(gcdQ(v[i],v[l]),W)>0){E[i][l]=true;stats.edges++}function go(ids,cand){if(ids.length===need){stats.sixCliques++;let T=ids.map(i=>z[i]),gs=rs.map(r=>T.map(t=>mul(Q(sign),sub(t,r))).reduce(gcdQ,Q(0))),i0=sign===1n?0:2,g=gs[i0],H=div(g,W),high=(H[0]-1n)/H[1];for(let n=1n;n<=high;n++){let o=add(far,mul(Q(sign),div(g,Q(n))));if(T.some(t=>cmp(mul(Q(sign),sub(t,o)),Q(0))<=0)||rs.some(r=>cmp(mul(Q(sign),sub(o,r)),Q(0))<=0))continue;let dist=rs.map(r=>mul(Q(sign),sub(o,r)));if(!gs.every((h,k)=>div(h,dist[k])[1]===1n))continue;stats.origins++;let L=dist.reduce((x,y)=>q(lcm(x[0],y[0]),gcd(x[1],y[1]))),as=dist.map(d=>div(L,d)[0]),xs=T.map(t=>div(mul(Q(sign),sub(t,o)),L));if(!xs.every(x=>x[0]>0n&&x[1]===1n))throw Error('allroots');let roots=xs.map(x=>exact(as.reduce((n,a)=>n*(1n+a*x[0]),1n)));if(roots.every(r=>r!==null))ys.push({pole,sign,T,o,L,as,xs,roots})}return}for(let u=0;u+need-ids.length<=cand.length;u++){let i=cand[u];go([...ids,i],cand.slice(u+1).filter(l=>E[i][l]))}}go([],Array.from({length:N},(_,i)=>i))}}return{stats,ys}}
function pointPool(ec,radius){
 let pre=ec.pts.map(P=>Array.from({length:radius+1},(_,i)=>pmul(ec.F,P,i))),map=new Map(),vectors=0;
 function save(P,coeff){if(!P)return;for(let t=-1;t<3;t++){let R=t===-1?P:pointadd(ec.F,P,[Q(ec.roots[t]),Q(0)]);if(!R||R[1][0]===0n)continue;let k=j(R[0]);if(!map.has(k))map.set(k,{P:R,coeff:[...coeff],torsion:t});}}
 function rec(i,left,started,P,coeff){if(i===ec.pts.length){if(started){vectors++;save(P,coeff);}return;}
  for(let k=-left;k<=left;k++){if(!started&&k<0)continue;let R=k===0?null:pre[i][Math.abs(k)];if(k<0)R=[R[0],neg(R[1])];coeff.push(k);rec(i+1,left-Math.abs(k),started||k!==0,pointadd(ec.F,P,R),coeff);coeff.pop();}
 }
 rec(0,radius,false,null,[]);
 return {radius,vectors,entries:[...map.values()]};
}

// Group arithmetic and four-chart normalizer are excerpted unchanged from
// math-work 87fd680a, H2010/exact-search-optimized.js (blob 167c6e1c).
const fs = require('fs');
const input = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
for (const record of input) {
 const [a,b,c]=record.abc.map(BigInt), roots=[-a*b,-a*c,-b*c], [r,s,t]=roots;
 const F=[-r*s*t,r*s+s*t+t*r,-r-s-t,1n], inputs=record.n.map(BigInt);
 const checks=[],halves=[];
 const radius=Number(process.argv[3]||2);
 for (const x of inputs) {
  const signs=roots.map(r=>exact(x-r));
  if(signs.some(z=>z===null))throw Error('bad given D(n) input');
  const y=signs.reduce((u,v)=>u*v,1n), [i,h,f]=[-signs[0],signs[1],signs[2]];
  const cross=i*h+i*f+h*f, Qh=[Q(x+cross),Q(-y-(i+h+f)*cross)];
  if(cmp(sq(Qh[1]),V(F,Qh[0])))throw Error('half off curve');
  const twice=pointadd(F,Qh,Qh);
  if(cmp(twice[0],Q(x))||cmp(twice[1],Q(y)))throw Error('bad double');
  halves.push(Qh);checks.push({x,individual:signs,y,half:Qh});
 }
 const P0=[Q(0),Q(a*b*c)];if(cmp(sq(P0[1]),V(F,P0[0])))throw Error('bad canonical point');
 const given=cliqueNormalization(roots.map(Q),inputs.map(Q));
 const pool=pointPool({F,roots,pts:[P0,...halves]},radius);
 const T=pool.entries.map(r=>r.P[0]), norm=cliqueNormalization(roots.map(Q),T);
 console.log(j({abc:record.abc,source:record.source,source_checks:checks,source_only:given,radius,words:pool.vectors,coords:T.length,normal:norm}));
}

