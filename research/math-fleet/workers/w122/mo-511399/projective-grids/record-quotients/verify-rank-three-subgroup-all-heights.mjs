import {deepStrictEqual} from 'node:assert';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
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

function heightBox(field){
 const rs=field.roots.map(BigInt),p=rs[1]-rs[0],q=rs[2]-rs[0],G=field.gs.map(v=>v.map(BigInt)).map(([x,y,z])=>[x-rs[0]*z*z,y,z]),M=jacobian([0n,p,q]),B=p*q,R=(4n*p*q*(q-p))**4n,U=(B+1n)**2n>4n*(1n+p)*(1n+q)?(B+1n)**2n:4n*(1n+p)*(1n+q);
 const ab=x=>x<0n?-x:x,bit=x=>BigInt(ab(x).toString(2).length),up=693148n*bit(U),down=693148n*bit(R*q*q),milli=1000000n;
 function bounds(P,j){let a=P[0],d=P[2]**2n;for(let i=0;i<j;i++){let x=(a*a-B*d*d)**2n,y=4n*a*d*(a-p*d)*(a-q*d),div=gcd(gcd(x,R),y);if(y<0n)throw Error('real point');a=x/div;d=y/div;}
  let k=bit(a>d?a:d),den=6n*4n**BigInt(j)*milli;
  const lo=(3n*(k-1n)*693147n-down)*1000n,hi=(3n*k*693148n+up)*1000n;return [(lo-(lo<0n?den-1n:0n))/den,(hi+den-1n)/den];}
 for(let j=3;j<=7;j++){const g=G.map(P=>bounds(P,j)),pairs=[[0,1],[0,2],[1,2]].map(([i,k])=>{const x=bounds(M.add(G[i],G[k]),j);let l=x[0]-g[i][1]-g[k][1],h=x[1]-g[i][0]-g[k][0];return [(l-(l<0n?1n:0n))/2n,(h+(h>0n?1n:0n))/2n];});
  function positive(t){for(let m=0;m<64;m++){const v=[...g,...pairs].map((r,i)=>r[m>>i&1]),[a,b,c,d,e,f]=v.map((x,i)=>x-(i<3?t:0n));if(a<=0n||a*b-d*d<=0n||a*b*c+2n*d*e*f-a*f*f-b*e*e-c*d*d<=0n)return false;}return true;}
  let lo=0n,hi=g[0][1];while(hi-lo>1n){const t=(hi+lo)/2n;if(positive(t))lo=t;else hi=t;}
  if(lo>=500n||j===7){if(!positive(lo)||lo<=0n)throw Error('Gram not proved');return {j,lower:String(lo),diag:g.map(v=>v.map(String)),off:pairs.map(v=>v.map(String)),up:String(up),down:String(down)};}
 }
}
function recordBound(field,hb,exp){
 const r=field.roots.map(BigInt),roots=r.map(x=>x-r[0]),gen=field.gs.map(P=>P.map(BigInt)).map(([x,y,z])=>[x-r[0]*z*z,y,z]),op=jacobian(roots);
 const angle=logs({roots,gens:gen,op},555),S=10n**555n,periodFloor=10n**14n,e=BigInt(exp),q=roots[2],p=roots[1],lam=BigInt(hb.lower),upper=(BigInt(hb.up)+5999n)/6000n;
 const zz=z=>Number(isqrt((694n*BigInt(z.toString(2).length)+upper)/lam));
 if(angle.period[0]*periodFloor<=S)throw Error('period floor');
 const levels=[];let cap;
 for(const [hd,choices] of [[121,[498,501,504,508,510,515]],[3,[17,18,19,20,21,22]]]){
  const H=10n**BigInt(hd);if(cap!==undefined&&e*BigInt(cap)/2n>=H)throw Error('coefficient scale');
  let tier;
  for(const d of choices)try{tier=lattice(angle,d,hd);break;}catch(e){if(!String(e).includes('Gram floor'))throw e;}
  if(!tier)throw Error('unproved lattice bound');const t=10n**BigInt(tier.scaleDigits)/H,z=q+(e*periodFloor*t)**2n+1n;cap=zz(z);
  levels.push({scale:tier.scaleDigits,heightDigits:hd,cap});
 }
 const T=10n**48n,ws=angle.theta.map(([a,b],i)=>{const c=a*T/S;if(c!==b*T/S)throw Error('angle digit');return angle.signs[i]*c;});
 return {roots,gen,op,angle,levels,cap,ws,unit:T,upper};
}
function allTargets(field,hb,exponent,reps){
 const b=recordBound(field,hb,exponent),{roots:[o,p,q],gen,op,angle,cap,ws,unit,upper}=b;
 const g=gcd(p,q),P=p/g,Q=q/g,wd=10n**BigInt(angle.precision), invOmega=ceil(wd,angle.period[0]);
 const e=BigInt(exponent),half=e/2n,r=BigInt(field.roots[0]);
 reps=reps.map(T=>T&&T.map(BigInt)).map(T=>T&&[T[0]-r*T[2]*T[2],T[1],T[2]]);
 const multiples=gen.map(()=>[null]);
 function mul(i,n){const v=multiples[i];while(v.length<=Math.abs(n))v.push(op.add(v.at(-1),gen[i]));const P=v[Math.abs(n)];return n<0&&P?[P[0],-P[1],P[2]]:P;}
 const d=hb.diag.map(a=>BigInt(a[0])),h=hb.off.map(a=>a.map(BigInt));let words=0,pruned=0,translated=0;const dest=new Map();
 for(let i=0;i<=cap;i++)for(let j=i?-cap:0;j<=cap;j++)for(let k=i||j?-cap:0;k<=cap;k++){
  words++;const a=BigInt(i),b=BigInt(j),c=BigInt(k),ind=[a*b,a*c,b*c],low=d[0]*a*a+d[1]*b*b+d[2]*c*c+ind.reduce((s,x,u)=>s+2n*x*h[u][x<0n?1:0],0n);
  const v=abs(half*(a*ws[0]+b*ws[1]+c*ws[2]))%unit,gap=(2n*v>unit?unit-v:v)-half*(abs(a)+abs(b)+abs(c));
  if(gap>0n){const up=q+(e*invOmega*unit)**2n/(gap*gap)+1n;if(low>694n*BigInt(up.toString(2).length)+upper){pruned++;continue;}}
  const W=op.add(op.add(mul(0,i),mul(1,j)),mul(2,k));for(let v=0;v<reps.length;v++){
   const x=op.add(W,reps[v],true);for(let j2=-1;j2<3;j2++){const y=j2<0?x:op.shift(x,j2);if(!y)continue;translated++;
    if(y[0]<=2n*q*y[1])continue;const [n,den]=rat(y[0],g*y[1]);if(Q*(Q-P)*den*den>=P*n)continue;
    const key=n+'/'+den;if(!dest.has(key))dest.set(key,{z:[String(n),String(den)],word:[i,j,k],coset:[v,j2]});
   }}
 }
 return{roots:field.roots,exponent,lambda:hb.lower,levels:b.levels,invOmega:String(invOmega),words,pruned,translated,dest:[...dest.values()]};
}
function torsionReps(field,e){if(e===8)return field.reps;if(e===2)return [null];const [r,p,q]=field.roots.map(BigInt),a=isqrt(q-r),b=isqrt(q-p);check(a*a===q-r&&b*b===q-p,'order-four halves');return [null,[q+a*b,-a*b*(a+b),1n]];}
function pairReport(row){const rr=row.roots.map(BigInt),g=gcd(rr[2]-rr[0],rr[1]-rr[0]),p=(rr[1]-rr[0])/g,q=(rr[2]-rr[0])/g;const vals=row.dest.map(t=>t.z.map(BigInt)),out=[];for(let i=0;i<vals.length;i++)for(let j=0;j<i;j++){const [a,b]=vals[i],[c,d]=vals[j],den=b*d/gcd(b,d);const m=gcd(a*(den/b),c*(den/d)),n=gcd((a-p*b)*(den/b),(c-p*d)*(den/d));if(m>q*den&&n>(q-p)*den)out.push([j,i,String((m-1n)/(q*den))]);}return out;}
function allOrigins(row){
 const rr=row.roots.map(BigInt),g=gcd(rr[2]-rr[0],rr[1]-rr[0]),p=(rr[1]-rr[0])/g,q=(rr[2]-rr[0])/g;let tests=0;const accepted=new Map();
 for(const v of row.dest){const [n,d]=v.z.map(BigInt);for(let j=2n;j*q*d<n;j++){
    tests++;const [h,k]=rat(n,d*j),a=h,b=h-p*k,c=h-q*k,lc=(x,y)=>x/gcd(x,y)*y,L=lc(lc(a,b),c),num=n*k-h*d;if(num%(d*L))continue;
    const x=num/(d*L),coeff=[L/a,L/b,L/c],V=coeff.reduce((u,e)=>u*(1n+x*e),1n),y=isqrt(V);if(y*y!==V)continue;
    const y0=g**3n*a*b*c*k,r=isqrt(y0);if(r*r!==y0)throw Error('origin on other twist');
    const key=coeff.join('/');if(!accepted.has(key))accepted.set(key,{abc:coeff.map(String),origin:[String(h),String(k)],marks:[]});
    accepted.get(key).marks.push({x:String(x),y:String(y),word:v.word,coset:v.coset});
 }}
 return {tests,accepted:[...accepted.values()]};}
function davidData(field){
 const [r,s,t]=field.roots.map(BigInt),p=s-r,q=t-r;
 check(0n<p&&p<q&&q<10n**26n&&q<10n**7n*(q-p),'model envelope');
 for(const point of field.gs){const [x,y,z]=point.map(BigInt),n=x-r*z*z;
  check(z>0n&&y*y===n*(n-p*z*z)*(n-q*z*z),'generator on model');
  check(abs(n)<10n**1237n&&z*z<10n**1237n,'generator height envelope');}
}
export function prove(field,e,originSieve=allOrigins){
 davidData(field);
 const gram=heightBox(field),base=allTargets(field,gram,e,torsionReps(field,e));
 return {...base,gram,pairs:pairReport(base),origins:originSieve(base)};
}
export function positiveControl(){
 return prove({roots:['0','53','104'],gs:[['2','102','1'],['4','140','1'],['26','234','1']]},2);
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const {records}=await import('./verify-record-isogeny-descent.mjs');
 const curves=await records(process.argv[2]);
 const groups=JSON.parse(readFileSync(new URL('./record-isogeny-descent.json',import.meta.url),'utf8'));
 const result=curves.slice(113).flatMap((src,i)=>[src,...groups.second[i]].map((v,j)=>prove(v,8>>j)));
 const expected=JSON.parse(readFileSync(new URL('./rank-three-subgroup-all-heights.json',import.meta.url),'utf8'));
 deepStrictEqual({positiveControl:positiveControl(),vertices:result},expected);
 console.log('Verified 102 rank-three subgroup certificates and the five-mark positive control.');
}
