// Exact global-origin solver on split rank-one and rank-two rational elliptic curves.
// The original allgens input supplies a certified free basis and the torsion generators.
function check(b,msg){if(!b)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function ceil(n,d){return (n+d-1n)/d;}
function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}
function dot(r,s){return r.reduce((v,n,i)=>v+n*s[i],0n);}

function gcd(a,b){a=abs(a);b=abs(b);while(b){const v=a%b;a=b;b=v;}return a;}
function rat(n,d=1n){check(d!==0n,'zero denominator');if(d<0n){n=-n;d=-d;}const h=gcd(n,d);return[n/h,d/h];}
function jacobian(roots) {
 const A=-roots[1]-roots[2],B=roots[1]*roots[2];
 function normalize(x,y,z){if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),s=isqrt(g);check(s*s===g&&y%(s*g)===0n,'weighted cancellation');return[x/g,y/(s*g),z/s];}
 function add(P,Q,xOnly=false){if(!P||!Q){const v=P||Q;return v&&xOnly?[v[0],v[2]*v[2]]:v;}
  const [x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,R=v*z2*z;let h,n,X,Y,Z;
  if(U===V){if(S===-R)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);if(xOnly)return[X,Z*Z];Y=n*(x*h*h-X)-y*h*h*h;}
  else{n=R-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);if(xOnly)return[X,Z*Z];Y=n*(U*h*h-X)-S*h*h*h;}
  return normalize(X,Y,Z);
 }
 function shift(x,t){const e=roots[t];if(!x)return[e,1n];const[n,d]=x,v=n-e*d;if(!v)return null;
  const u=e*v+d*(e-roots[(t+1)%3])*(e-roots[(t+2)%3]);return v>0n?[u,v]:[-u,-v];}
 return{add,shift};
}
function unpack(line){
 const fields=line.split(' '),[a1,a2,a3,a4,a6]=fields[3].slice(1,-1).split(',').map(BigInt),rank=Number(fields[4]),tor=fields[5].slice(1,-1).split(',').map(Number);
 check([1,2].includes(rank)&&tor[0]===2&&[2,4,6,8].includes(tor[1]),'rank or torsion');
 const A=a1*a1+4n*a2,B=8n*(a1*a3+2n*a4),C=16n*(a3*a3+4n*a6),ps=fields.slice(6).map(row=>{
  const[a,b,c]=row.slice(1,-1).split(':').map(BigInt),[x,d]=rat(4n*a,c),[y,e]=rat(8n*b+4n*a1*a+4n*a3*c,c),z=isqrt(d);
  check(z*z===d&&z*d===e,'minimal equation denominators');return[x,y,z];});
 function double(P){const[x,y,z]=P,w=z*z;if(!y)return null;const n=3n*x*x+2n*A*x*w+B*w*w,h=2n*y,Z=h*z,X=n*n-h*h*(2n*x+A*w),Y=n*(x*h*h-X)-y*h*h*h;
  const g=gcd(X,Z*Z),t=isqrt(g);return Z>0n?[X/g,Y/(g*t),Z/t]:[X/g,-Y/(g*t),-Z/t];}
 const tr=ps.slice(rank);
 function root(P){check(P&&P[1]===0n&&P[2]===1n,'torsion root');return P[0];}
 const first=root(tr[0]),exp=tor[1];let second;
 if(exp===2)second=root(tr[1]);else if(exp===4)second=root(double(tr[1]));else if(exp===8)second=root(double(double(tr[1])));else{
  const P=tr[1],Q=double(P),[x,y,z]=P,[u,v,w]=Q,X=x*w*w,Y=y*w*w*w,U=u*z*z,V=v*z*z*z,h=U-X,n=V-Y,Z=h*z*w;
  const out=n*n-h*h*(X+U+A*z*z*w*w);check(n*(X*h*h-out)===Y*h*h*h&&out%(Z*Z)===0n,'order six');second=out/(Z*Z);}
 const roots=[first,second,-A-first-second].sort((x,y)=>x<y?-1:1);
 check(roots[0]<roots[1]&&roots[1]<roots[2]&&roots.every(x=>((x+A)*x+B)*x+C===0n),'branch set');
 const change=([x,y,z])=>[x-roots[0]*z*z,y,z],ri=roots.map(x=>x-roots[0]),op=jacobian(ri),gens=ps.slice(0,rank).map(change),extra=[null];
 for(let i=1;i<exp/2;i++)extra.push(op.add(extra.at(-1),change(tr[1])));
 for(const [x,y,z] of gens)check(y*y===ri.reduce((s,e)=>s*(x-e*z*z),1n),'source point');
 return{label:fields.slice(0,3).join(''),rank,exp,roots:ri,gens,extra,op};
}function logs(M,precision){
 const T=10n**BigInt(precision),one=[T,T];
 const plus=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c/T,ceil(b*d,T)];
 const div=([a,b],[c,d])=>[a*T/d,ceil(b*T,c)];
 const squareRoot=([lo,hi])=>[isqrt(lo*T),isqrt(hi*T)+1n];
 function rf(args){
  let v=args.map(([n,d])=>[n*T/d,ceil(n*T,d)]);
  for(let i=0;i<45;i++){
   const [a,b,c]=v.map(squareRoot),lam=plus(mul(a,b),plus(mul(a,c),mul(b,c)));
   v=v.map(u=>{const [l,h]=plus(u,lam);return[l/4n,ceil(h,4n)];});
  }
  const mx=v.map(r=>r[1]).reduce((a,b)=>a>b?a:b),center=[mx,mx];
  const q=v.map(([l,h])=>div([mx-h,mx-l],center));const delta=q.map(r=>r[1]).reduce((a,b)=>a>b?a:b);
  check(2n*delta<T,'Taylor contraction');
  const terms=Math.ceil(precision/22)+5;
  let a=[one];
  for(const t of q){let power=one,beta=one;const h=[];
   for(let j=0;j<=terms;j++){h.push(mul(power,beta));power=mul(power,t);const n=BigInt(2*j+1),d=BigInt(2*j+2);beta=[beta[0]*n/d,ceil(beta[1]*n,d)];}
   const out=Array.from({length:terms+1},()=>[0n,0n]);
   for(let i=0;i<a.length;i++)for(let j=0;i+j<=terms;j++)out[i+j]=plus(out[i+j],mul(a[i],h[j]));a=out;
  }
  let total=[0n,0n];for(let j=0;j<=terms;j++){const d=BigInt(2*j+1);total=plus(total,[a[j][0]/d,ceil(a[j][1],d)]);}
  let tail=T;for(let j=0;j<=terms;j++)tail=ceil(tail*delta,T);total[1]+=8n*BigInt(terms+3)**2n*tail;
  return div(total,squareRoot(center));
 }

 const [zero,p,q]=M.roots,period=rf([[q,1n],[zero,1n],[q-p,1n]]).map(v=>2n*v);
 const signs=[],theta=M.gens.map(P=>{const [x,y,z]=M.op.add(P,P),d=z*z;signs.push(y>0n?1n:-1n);return div(rf(M.roots.map(e=>[x-e*d,d])),period);});
 return {precision,period,theta,signs};
}
function det(m){let r=m.map(row=>row.slice()),old=1n,sign=1n;
 for(let i=0;i<r.length-1;i++){let k=i;while(k<r.length&&!r[k][i])k++;if(k===r.length)return 0n;
  if(i!==k){[r[i],r[k]]=[r[k],r[i]];sign=-sign;}
  const p=r[i][i];for(let a=i+1;a<r.length;a++)for(let b=i+1;b<r.length;b++){const n=r[a][b]*p-r[a][i]*r[i][b];check(n%old===0n,'Bareiss');r[a][b]=n/old;}old=p;
 }return sign*r.at(-1).at(-1);
}
function gs(rows){
 const b=x=>abs(x).toString(2).length,top=Math.max(...rows.flat().map(b));const sf=x=>{if(x===0n)return 0;const sh=Math.max(0,b(x)-50);return(x<0n?-1:1)*Number(abs(x)>>BigInt(sh))*2**(sh-top);};
 const dp=(r,s)=>r.reduce((v,n,i)=>v+n*s[i],0);const v=[],mu=[],length=[];
 for(let i=0;i<rows.length;i++){const x=rows[i].map(sf),z=Array(rows.length).fill(0);
  for(let run=0;run<2;run++)for(let j=0;j<i;j++){const t=dp(x,v[j])/length[j];z[j]+=t;for(let k=0;k<x.length;k++)x[k]-=t*v[j][k];}
  const h=dp(x,x);check(h>0,'floating row rank');v.push(x);mu.push(z);length.push(h);
 }return {mu,length};
}
function lattice(angles,digits,heightDigits){const dim=angles.theta.length+1;
 const T=10n**BigInt(angles.precision),H=10n**BigInt(heightDigits);const u=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>i===j?1n:0n));
 let w,rows,rounds=0;
 for(let d=4;;d=Math.min(d+7,digits)){const C=10n**BigInt(d);w=angles.theta.map(([l,h])=>{const v=l*C/T;check(v===h*C/T,'rounding');return v;});
  rows=u.map(z=>[...z.slice(0,dim-1),dot(z.slice(0,dim-1),w)+z[dim-1]*C]);
  let k=1;while(k<dim){rounds++;let g=gs(rows);for(let j=k-1;j>=0;j--){const v=Math.round(g.mu[k][j]);if(!v)continue;check(Number.isSafeInteger(v),'integer proposal');for(const m of [rows,u])for(let s=0;s<dim;s++)m[k][s]-=BigInt(v)*m[j][s];g=gs(rows);}
   if(g.length[k]>=(.75-g.mu[k][k-1]**2)*g.length[k-1])k++;else{for(const m of [rows,u])[m[k],m[k-1]]=[m[k-1],m[k]];k=Math.max(k-1,1);}
  }if(d===digits)break;
 }
 check(abs(det(u))===1n,'unimodularity');
 const g=rows.map(r=>rows.map(s=>dot(r,s)));let prev=1n;
 for(let k=1;k<=dim;k++){const d=det(g.slice(0,k).map(r=>r.slice(0,k)));check(d>BigInt(dim*dim+dim-1)*H*H*prev,'Gram floor');prev=d;}
 return {scaleDigits:digits,heightDigits,weights:w.map(String),matrix:u.map(row=>row.map(String))};
}
function canonicalBounds(M){
 const r=M.rank,q=M.roots[2],p=M.roots[1],B=p*q,A=-(p+q),C=r===1?10n**35n:10n**28n,up=r===1?81n:65n,down=r===1?580n:470n;
 check((1n+B)**2n<C&&4n*(1n-A+B)<C,'duplication coefficients');
 for(let k=4;k<=8;k++){
  function height(P){let[x,zz]=[P[0],P[2]*P[2]];for(let i=0;i<k;i++){const f=(x*x-B*zz*zz)**2n,g=4n*x*zz*(x*x+A*x*zz+B*zz*zz);[x,zz]=rat(f,g);}
   const n=BigInt((abs(x)>zz?abs(x):zz).toString(2).length),den=6n*4n**BigInt(k)*10000n,lo=1000n*(3n*(n-1n)*6931n-down*10000n),hi=1000n*(3n*n*6932n+up*10000n);
   return[(lo-(lo<0n?den-1n:0n))/den,ceil(hi,den)];}
  const diag=M.gens.map(height),G=diag.map((x,i)=>Array.from({length:i+1},()=>x));
  if(r===2){const sum=height(M.op.add(...M.gens)),lo=sum[0]-diag[0][1]-diag[1][1],hi=sum[1]-diag[0][0]-diag[1][0];G[1][0]=[(lo-(lo<0n?1n:0n))/2n,(hi+(hi>0n?1n:0n))/2n];}
  function pos(t){if(G[0][0][0]<=t)return false;if(r===1)return true;
   const b=G[1][0].reduce((a,b)=>abs(a)>abs(b)?a:b);
   return (G[0][0][0]-t)*(G[1][1][0]-t)>b*b;}
  let lo=0n,hi=diag[0][0]+1n;while(hi-lo>1n){const m=(hi+lo)/2n;if(pos(m))lo=m;else hi=m;}
  if(lo>=35n||k===8){check(lo>0n,'definite height');return{steps:k,lower:lo,gram:G};}
 }
}
function finiteWords(M,h,angles,cap,periodPower,upperLoss){
 const W=10n**12n,S=10n**BigInt(angles.precision),ws=angles.theta.map(([l,u],i)=>{const n=l*W/S;check(n===u*W/S,'finite angle precision');return angles.signs[i]*n;});
 const roots=M.roots,scale=gcd(roots[1],roots[2]),p=roots[1]/scale,q=roots[2]/scale,mult=BigInt(M.exp/2),pool=new Map,gen=M.gens.map(()=>[null]);
 function fetch(i,j){const v=gen[i],k=Math.abs(j);while(v.length<=k)v.push(M.op.add(v.at(-1),M.gens[i]));const P=v[k];return !P||j>=0?P:[P[0],-P[1],P[2]];}
 let words=0,exact=0;
 for(let i=0;i<=cap;i++)for(let j=M.rank===1?0:i?-cap:0;j<=(M.rank===1?0:cap);j++){
  const w=[i,j].slice(0,M.rank).map(BigInt);words++;let lower=0n;
  for(let a=0;a<M.rank;a++)for(let b=0;b<=a;b++){const v=(a===b?1n:2n)*w[a]*w[b];lower+=v*h.gram[a][b][v<0n?1:0];}
  const rem=abs((mult*dot(w,ws))%W),dist=(2n*rem<W?rem:W-rem)-mult*w.reduce((v,n)=>v+abs(n),0n);
  if(dist>0n){const zb=roots[2]+(periodPower*BigInt(M.exp)*W)**2n/(dist*dist)+1n;if(lower>694n*BigInt(zb.toString(2).length)+upperLoss)continue;}
  exact++;const need=M.extra.length>1,P=M.op.add(fetch(0,i),M.rank===1?null:fetch(1,j),!need);
  M.extra.forEach((T,tier)=>{const base=need?M.op.add(P,T,true):P;for(let t=-1;t<3;t++){
   const x=t<0?base:M.op.shift(base,t);if(!x||x[0]<=2n*roots[2]*x[1])continue;
   const[n,d]=rat(x[0],x[1]*scale);if(q*(q-p)*d*d>=p*n)continue;
   if(!pool.has(String([n,d])))pool.set(String([n,d]),[i,j,t,tier,String(n),String(d)]);
  }});
 }
 return {words,exact,eligible:[...pool.values()],roots:[String(p),String(q)]};
}
function checkCharts(r){
 const [p,q]=r.roots.map(BigInt),pts=r.eligible.map(row=>row.slice(-2).map(BigInt)),models=new Map,counts=Array(6).fill(0);
 const rg=([n,d],[m,f])=>rat(gcd(n*f,m*d),d*f),lcm=(a,b)=>a/gcd(a,b)*b;
 function visit(start,depth,x,y){counts[depth]++;if(depth===5){const[gn,gd]=x,limit=(gn-1n)/(q*gd);
  for(let j=1n;j<=limit;j++){const[u,h]=rat(gn,gd*j),gaps=[u,u-p*h,u-q*h],step=gaps.reduce(lcm,1n),abc=gaps.map(d=>step/d),marks=[];
   for(const[n,d]of pts){const top=n*h-u*d,bottom=d*step;if(top<=0n||top%bottom)continue;const k=top/bottom,z=abc.reduce((v,a)=>v*(1n+a*k),1n),s=isqrt(z);
    if(s*s===z)marks.push([k,s]);}
   if(marks.length>=5){marks.sort((a,b)=>a[0]<b[0]?-1:1);models.set(String(abc),{abc:abc.map(String),marks:marks.map(v=>v.map(String))});}
  }return;}
  for(let i=start;i<pts.length;i++){const[n,d]=pts[i],u=rg(x,[n,d]);if(u[0]<=q*u[1])continue;const v=rg(y,[n-p*d,d]);if(v[0]<=(q-p)*v[1])continue;visit(i+1,depth+1,u,v);}
 }
 visit(0,0,[0n,1n],[0n,1n]);return{compatible:counts,five:[...models.values()]};
}
function solveRecord(line){
 const m=unpack(line),h=canonicalBounds(m),q=m.roots[2],p=m.roots[1],r=m.rank;
 const standard=r===2||q<=1000000n*(q-p)&&m.gens[0][0].toString().replace('-','').length<=73&&String(m.gens[0][2]**2n).length<=73;
 if(r===2)check(q<6000000n&&q<=1000000n*(q-p),'rank-two roots');
 else check(q<340000000n&&q<=20000000n*(q-p),'rank-one roots');
 const precision=r===2?600:standard?407:930,stage0=r===2?[550,558,568]:standard?[368,375,383]:[897,905,915],h0=standard?180:445;
 const rf=logs(m,precision),T=10n**BigInt(precision),periodPower=r===2?1000n:10000n,upperLoss=r===2?11000n:14000n;
 check(rf.period[0]*periodPower>T,'period lower');
 const wordCap=(C,H)=>{const b=q+(periodPower*BigInt(m.exp)*10n**BigInt(C)/10n**BigInt(H))**2n+1n;return Number(isqrt((694n*BigInt(b.toString(2).length)+upperLoss)/h.lower))+1;};
 let cap;const levels=[];for(const [opts,hd]of [[stage0,h0],[r===2?[16,17,18]:[11,13,15],4]]){
  let tier;for(const c of opts){try{tier=lattice(rf,c,hd);break;}catch(e){if(!String(e).includes('Gram floor'))throw e;}}
  check(tier,'lattice ceiling');levels.push(tier.scaleDigits);cap=wordCap(tier.scaleDigits,hd);
  if(levels.length===1)check(cap*(m.exp/2)<10000,'second-stage coefficient bound');
 }
 check(cap<=(r===2?140:300),'finite cap');
 const finite=finiteWords(m,h,rf,cap,periodPower,upperLoss);
 return {label:m.label,steps:h.steps,spectrum:String(h.lower),levels,cap,...finite,...checkCharts(finite)};
}
function factorEngine(){
 const cache=new Map,primality=new Map,small=[];
 for(let p=2;p<2000;p++)if(!small.some(q=>p%q===0))small.push(p);
 function pow(a,n,p){let v=1n;a%=p;while(n){if(n%2n)v=v*a%p;a=a*a%p;n/=2n;}return v;}
 function probable(n){if(n<2n)return false;for(const v of small.slice(0,16)){const p=BigInt(v);if(n%p===0n)return n===p;}
  let d=n-1n,e=0;while(d%2n===0n){d/=2n;e++;}for(const v of small.slice(0,12)){let b=pow(BigInt(v),d,n);if(b===1n||b===n-1n)continue;let ok=false;for(let j=1;j<e;j++){b=b*b%n;if(b===n-1n){ok=true;break;}}if(!ok)return false;}return true;}
 function prime(n){if(primality.has(n))return true;if(n<4000000n){if(n<2n)return false;for(const v of small){const p=BigInt(v);if(p*p>n)break;if(n%p===0n)return n===p;}primality.set(n,[]);return true;}
  if(!probable(n))return false;const fs=factor(n-1n),proof=[];for(const [p,e]of fs){let found=0n;for(let a=2n;a<2000n;a++){if(pow(a,n-1n,n)!==1n)return false;if(gcd(pow(a,(n-1n)/p,n)-1n,n)===1n){found=a;break;}}if(!found)throw Error('prime witness');proof.push([String(p),e,String(found)]);}primality.set(n,proof);return true;}
 function rho(n){for(let c=1n;;c++){let a=2n+c,b=a,g=1n;for(let j=0;j<5000&&g===1n;j++){let m=1n;for(let k=0;k<64;k++){a=(a*a+c)%n;b=(b*b+c)%n;b=(b*b+c)%n;m=m*(a-b)%n;}g=gcd(m,n);}if(g>1n&&g<n)return g;}}
 function factor(n){if(cache.has(n))return cache.get(n);const old=n,fs=new Map;
  for(const v of small){const p=BigInt(v);if(p*p>n)break;let e=0;while(n%p===0n){n/=p;e++;}if(e)fs.set(p,e);}
  if(n>1n){if(prime(n))fs.set(n,(fs.get(n)||0)+1);else{const d=rho(n);for(const t of [d,n/d])for(const [p,e] of factor(t))fs.set(p,(fs.get(p)||0)+e);}}
  let check=1n;for(const [p,e]of fs)check*=p**BigInt(e);if(check!==old)throw Error('factorization');cache.set(old,fs);return fs;}
 return{factor,primality};
}
function allModels(row,engine){
 const [p,q]=row.roots.map(BigInt),models=new Map;let divisors=0,possible=0,integral=0,squares=0;
 for(const hit of row.eligible){const[n,d]=hit.slice(-2).map(BigInt),f=new Map;
  for(let u of [n,n-p*d])for(const [prime,e]of engine.factor(u))f.set(prime,(f.get(prime)||0)+e);
  const ds=[1n];for(const [prime,e]of f){let v=1n;const count=ds.length;for(let j=1;j<=e;j++){v*=prime;for(let k=0;k<count;k++)ds.push(v*ds[k]);}}
  divisors+=ds.length;for(const value of ds){if(value>=n||(n-value)%(p*d))continue;const k=(n-value)/(p*d);if(k<2n||k*q*d>=n)continue;possible++;
   if(k*(n-p*d)%value||k*(n-q*d)%(n-k*q*d))continue;integral++;const j=k*(n-p*d)/value,l=k*(n-q*d)/(n-k*q*d),y=isqrt(k*j*l);if(y*y!==k*j*l)continue;squares++;
   const x=gcd(gcd(k-1n,j-1n),l-1n),abc=[k-1n,j-1n,l-1n].map(z=>z/x),key=String(abc),o=rat(n,k*d).map(String);
   if(abc.reduce((v,c)=>v*(1n+c*x),1n)!==y*y)throw Error('square reproduction');
   if(!models.has(key))models.set(key,{abc:abc.map(String),origin:o,marks:[]});const m=models.get(key);
   if(String(m.origin)!==String(o))throw Error('origin uniqueness');m.marks.push([String(x),String(y)]);
  }
 }
 return{divisors,possible,integral,squares,models:[...models.values()]};
}
export { solveRecord, allModels, factorEngine };
