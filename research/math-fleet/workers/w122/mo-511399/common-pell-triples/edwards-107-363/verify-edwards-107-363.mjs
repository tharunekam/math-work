import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer} from '../five-mark-1-2-53/split-descent.mjs';
import {secondSaturation,splitGraph} from '../../projective-grids/record-quotients/verify-record-isogeny-descent.mjs';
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
function logs(M,precision){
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

function gramAny(field){
 const rs=field.roots.map(BigInt),p=rs[1]-rs[0],q=rs[2]-rs[0],G=field.gs.map(v=>v.map(BigInt)).map(([x,y,z])=>[x-rs[0]*z*z,y,z]),M=jacobian([0n,p,q]),B=p*q,R=(4n*p*q*(q-p))**4n,U=(B+1n)**2n>4n*(1n+p)*(1n+q)?(B+1n)**2n:4n*(1n+p)*(1n+q);
 const ab=x=>x<0n?-x:x,bit=x=>BigInt(ab(x).toString(2).length),up=693148n*bit(U),down=693148n*bit(R*q*q),milli=1000000n;
 function bounds(P,j){let a=P[0],d=P[2]**2n;for(let i=0;i<j;i++){let x=(a*a-B*d*d)**2n,y=4n*a*d*(a-p*d)*(a-q*d),div=gcd(gcd(x,R),y);if(y<0n)throw Error('real point');a=x/div;d=y/div;}
  let k=bit(a>d?a:d),den=6n*4n**BigInt(j)*milli;
  const lo=(3n*(k-1n)*693147n-down)*1000n,hi=(3n*k*693148n+up)*1000n;return [(lo-(lo<0n?den-1n:0n))/den,(hi+den-1n)/den];}

 const n=G.length;for(let j=3;j<=8;j++){
 const diag=G.map(P=>bounds(P,j)),lo=Array.from({length:n},()=>Array(n)),hi=Array.from({length:n},()=>Array(n));
 for(let i=0;i<n;i++)for(let k=0;k<=i;k++){if(k===i){lo[i][k]=diag[i][0];hi[i][k]=diag[i][1];continue;}
 const q=bounds(M.add(G[i],G[k]),j),a=q[0]-diag[i][1]-diag[k][1],b=q[1]-diag[i][0]-diag[k][0];
 lo[i][k]=lo[k][i]=(a-(a<0n?1n:0n))/2n;hi[i][k]=hi[k][i]=(b+(b>0n?1n:0n))/2n;}
 const rho=lo.map((r,i)=>r.reduce((a,x,k)=>a+hi[i][k]-x,0n)).reduce((a,b)=>a>b?a:b);
 const lower=lo.map((r,i)=>r.map((v,k)=>v+hi[i][k]-(i===k?rho:0n)));
 const pos=t=>lower.every((r,i)=>det(lower.slice(0,i+1).map((row,a)=>row.slice(0,i+1).map((x,b)=>x-(a===b?2n*t:0n))))>0n);
 let low=0n,high=diag.reduce((a,b)=>a<b[1]?a:b[1],diag[0][1]);while(high-low>1n){const mid=(high+low)/2n;if(pos(mid))low=mid;else high=mid;}
 if(low>=250n||j===8){check(low>0n,'inconclusive Gram');return {j,lower:String(low),lo:lo.map(r=>r.map(String)),hi:hi.map(r=>r.map(String)),form:lower.map(r=>r.map(String)),up:String(up),down:String(down)};}
 }}
function boundAny(field,hb,e){const rr=field.roots.map(BigInt),roots=rr.map(z=>z-rr[0]),gen=field.gs.map(P=>P.map(BigInt)).map(([x,y,z])=>[x-rr[0]*z*z,y,z]),op=jacobian(roots),n=gen.length;
 const hd=n===2?121:n===5?201:241,d0=(n+1)*hd+10,dig=d0+70,S=10n**BigInt(dig),g=logs({roots,gens:gen,op},dig),iO=ceil(S,g.period[0]);
 const upper=(BigInt(hb.up)+5999n)/6000n,lam=BigInt(hb.lower),q=roots[2];let c,ceilH;const tiers=[];
 for(const h of [hd,3]){const H=10n**BigInt(h);if(c!==undefined)check(BigInt(c)*BigInt(e)/2n<H,'small coefficient stage');
  let t;for(let extra=8;extra<=25;extra+=2){try{t=lattice(g,(n+1)*h+extra,h);break;}catch(x){if(!String(x).includes('Gram floor'))throw x;}}check(t,'lattice rank stage');
  const z=q+(BigInt(e)*iO*10n**BigInt(t.scaleDigits-h))**2n+1n;ceilH=694n*BigInt(z.toString(2).length)+upper;c=Number(isqrt(ceilH/lam));tiers.push({H:h,d:t.scaleDigits,cap:c,heightUpper:String(ceilH)});}
 const unit=10n**48n,ws=g.theta.map(([lo,hi],i)=>{const z=lo*unit/S;check(z===hi*unit/S,'short angle');return g.signs[i]*z;});return {c,ceilH,tiers,iO,unit,ws,roots,gen,op,upper};
}function enumerateAny(field,hb,e,reps){
 const {c,ceilH,tiers,iO,unit,ws,roots:[o,p,q],gen,op,upper}=boundAny(field,hb,e),r0=BigInt(field.roots[0]),g=gcd(p,q),P=p/g,Q=q/g,n=gen.length;
 const rep=reps.map(z=>z&&z.map(BigInt)).map(z=>z&&[z[0]-r0*z[2]*z[2],z[1],z[2]]);
 const lo=hb.lo.map(r=>r.map(BigInt)),hi=hb.hi.map(r=>r.map(BigInt)),forms=Array(n+1);let A=hb.form.map(r=>r.map(BigInt)),d=1n;
 for(let k=n;k>=1;k--){forms[k]=[A,d];const t=A[k-1][k-1];let y=d*t;const a=A.slice(0,-1).map((r,i)=>r.slice(0,-1).map((z,j)=>z*t-A[i][k-1]*A[k-1][j]));const common=a.flat().reduce((s,x)=>gcd(s,x),y);A=a.map(r=>r.map(x=>x/common));d=y/common;}
 const vv=[],cache=gen.map(()=>[null]),dest=new Map();let nodes=0,words=0,exact=0;
 const mul=(i,n)=>{const v=cache[i];while(v.length<=Math.abs(n))v.push(op.add(v.at(-1),gen[i]));let w=v[Math.abs(n)];return n<0&&w?[w[0],-w[1],w[2]]:w;};
 function put(arr){const w=arr.map(BigInt),half=BigInt(e)/2n;let hh=0n;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)hh+=w[i]*w[j]*(w[i]*w[j]<0n?hi[i][j]:lo[i][j]);if(hh>ceilH)return;words++;
  const a=abs(half*dot(w,ws))%unit,delta=(2n*a>unit?unit-a:a)-half*w.reduce((s,x)=>s+abs(x),0n);
  if(delta>0n){const z=q+(BigInt(e)*iO*unit)**2n/(delta*delta)+1n;if(hh>694n*BigInt(z.toString(2).length)+upper)return;}
  exact++;const W=arr.reduce((s,a,i)=>op.add(s,mul(i,a)),null);for(let h=0;h<rep.length;h++){const x=op.add(W,rep[h],true);
   for(let j=-1;j<3;j++){const y=j<0?x:op.shift(x,j);if(!y||y[0]<=2n*q*y[1])continue;
    const [num,den]=rat(y[0],g*y[1]);if(Q*(Q-P)*den*den>=P*num)continue;
    const id=num+'/'+den;if(!dest.has(id))dest.set(id,{z:[String(num),String(den)],word:arr.slice(),coset:[h,j]});}}}
 function rec(k,nonzero){if(k===n){put(vv);return;}const [m,d]=forms[k+1];const a=m[k][k];let b=0n,h=0n;
  for(let i=0;i<k;i++){b+=2n*m[i][k]*BigInt(vv[i]);for(let j=0;j<k;j++)h+=m[i][j]*BigInt(vv[i])*BigInt(vv[j]);}
  const limit=2n*ceilH*d;for(let v=nonzero?-c:0;v<=c;v++){let x=BigInt(v);if(a*x*x+b*x+h>limit)continue;nodes++;vv[k]=v;rec(k+1,nonzero||v!==0);}vv.length=k;}
 rec(0,false);return {roots:field.roots,exponent:e,tiers,nodes,words,exact,dest:[...dest.values()]};}function allOrigins(row){
 const rr=row.roots.map(BigInt),g=gcd(rr[2]-rr[0],rr[1]-rr[0]),p=(rr[1]-rr[0])/g,q=(rr[2]-rr[0])/g;let tests=0;const accepted=new Map();
 for(const v of row.dest){const [n,d]=v.z.map(BigInt);for(let j=2n;j*q*d<n;j++){
    tests++;const [h,k]=rat(n,d*j),a=h,b=h-p*k,c=h-q*k,lc=(x,y)=>x/gcd(x,y)*y,L=lc(lc(a,b),c),num=n*k-h*d;if(num%(d*L))continue;
    const x=num/(d*L),coeff=[L/a,L/b,L/c],V=coeff.reduce((u,e)=>u*(1n+x*e),1n),y=isqrt(V);if(y*y!==V)continue;
    const y0=g**3n*a*b*c*k,r=isqrt(y0);if(r*r!==y0)throw Error('origin on other twist');
    const key=coeff.join('/');if(!accepted.has(key))accepted.set(key,{abc:coeff.map(String),origin:[String(h),String(k)],marks:[]});
    accepted.get(key).marks.push({x:String(x),y:String(y),word:v.word,coset:v.coset});
 }}
 return {tests,accepted:[...accepted.values()]};}
function finiteCurve(p,q,t){
 const mod=x=>{x%=t;return x<0?x+t:x;},m=(x,y)=>mod(x*y),pow=(x,k)=>{let v=1;for(;k;k=Math.floor(k/2),x=m(x,x))if(k%2)v=m(v,x);return v;};
 function inv(a){let r=t,s=a,x=0,y=1;while(s){const q=Math.floor(r/s);[r,s]=[s,r-q*s];[x,y]=[y,x-q*y];}if(r!==1)throw Error('zero inverse');return mod(x);}
 const neg=P=>P&&[P[0],mod(-P[1])],key=P=>P?P[0]+','+P[1]:'O';
 function add(P,Q){if(!P||!Q)return P||Q;const [x,y]=P,[u,v]=Q;let s;if(x===u){if(mod(y+v)===0)return null;s=m(mod(3*m(x,x)-2*m(p+q,x)+m(p,q)),inv(mod(y+y)));}else s=m(mod(v-y),inv(mod(u-x)));
  const z=mod(m(s,s)+p+q-x-u);return[z,mod(m(s,mod(x-z))-y)];}
 const mul=(k,P)=>{if(k<0){P=neg(P);k=-k;}let Q=null;for(;k;k=Math.floor(k/2),P=add(P,P))if(k%2)Q=add(Q,P);return Q;};
 const red=G=>{const [X,Y,Z]=G.map(x=>Number((x%BigInt(t)+BigInt(t))%BigInt(t)));if(!Z)return null;const u=inv(Z);return [m(X,m(u,u)),m(Y,m(u,m(u,u)))];};
 return {m,add,neg,mul,key,red};
}
function reduceRows(basis,row,l){const m=x=>(x%l+l)%l;let r=row.slice();for(const [p,s]of basis){const a=r[p];if(a)r=r.map((v,j)=>m(v-a*s[j]));}
 let j=r.findIndex(x=>x);if(j<0)return false;let inv=1;while(m(inv*r[j])!==1)inv++;r=r.map(x=>m(x*inv));basis.push([j,r]);return true;
}
function proofRows(E,gens,l,N){const D=gens.map(P=>E.mul(N/l,P)),a=D.find(Boolean);if(!a)return [];const tab=new Map();let P=null;for(let j=0;j<l;j++,P=E.add(P,a))tab.set(E.key(P),j);
 if(P||tab.size!==l)throw Error('wrong group order');const b=D.find(p=>!tab.has(E.key(p))),x=[],y=[];for(const g of D){let h=g;
  for(let j=0;j<l;j++){const a=tab.get(E.key(h));if(a!==undefined){x.push(a);y.push(j);break;}h=E.add(h,E.neg(b));}
 }if(x.length!==gens.length)throw Error('torsion coordinates');return b?[x,y]:[x];
}


const f={"author":"Edwards d=107/363","roots":["0","321","1089"],"gs":[["121","4840","1"],["33","-3168","1"]],"reps":[null],"tor":4};
const P=321,Q=1089;
const expected=JSON.parse(readFileSync(new URL('./edwards-107-363-all-origins.json',import.meta.url),'utf8'));
function order(t){
  const sq=new Uint8Array(t);
  for(let y=0;y<t;y++)sq[y*y%t]++;
  let n=1;
  for(let x=0;x<t;x++)n+=sq[((x*(x-P)%t)*(x-Q)%t+t)%t];
  return n;
}
assert.deepEqual([5,7,13].map(order),[8,12,16]);
assert.equal(((-2)**2-4*5+18)%3,2);
assert.equal(selmer({p:P,q:Q,primes:[2,3,11,107]}).rankBound,2);
assert.equal(secondSaturation(f).index,1);
assert.equal(splitGraph(f).length,1);
for(const [x,y,z]of f.gs.map(row=>row.map(BigInt)))
  assert.equal(y*y,x*(x-321n*z*z)*(x-1089n*z*z));
const gram=gramAny(f);
assert.deepEqual(gram,expected.gram);
assert(gram.lower==='299');
const detBound=BigInt(gram.hi[0][0])*BigInt(gram.hi[1][1]);
assert(16n*detBound < 9n*11n**2n*80n**2n);
const checked=[];
for(const [l,places]of expected.saturation){
  const basis=[];
  for(const [t,n,expectedRows]of places){
    assert(t!==l&&n%l===0&&order(t)===n);
    const ec=finiteCurve(P%t,Q%t,t);
    const rows=proofRows(ec,f.gs.map(g=>ec.red(g.map(BigInt))),l,n);
    assert.deepEqual(rows,expectedRows);
    for(const r of rows)reduceRows(basis,r,l);
  }
  assert.equal(basis.length,2);
  checked.push(l);
}
assert.deepEqual(checked,[3,5,7]);
const pool=enumerateAny(f,gram,2,[null]);
assert.deepEqual(pool,expected.destinations);
const origins=allOrigins(pool);
assert.deepEqual(origins,expected.origins);
assert.deepEqual(origins.accepted.map(row=>[row.abc,row.marks.map(m=>Number(m.x)).sort((a,b)=>a-b)]),[[['8','11','107'],[1,105,334]]]);
console.log('Verified full rank-two basis and all 4,199 positive-origin tests on the Edwards 107/363 isogeny class.');
