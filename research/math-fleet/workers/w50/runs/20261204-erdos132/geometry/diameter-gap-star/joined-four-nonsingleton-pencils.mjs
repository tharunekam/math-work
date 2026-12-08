// Four joined diameters, exactly one high unit contact on the two-leaf side.
// Reuses the fixed-coordinate multiquadratic algebra of joined-four-two-high-contacts.mjs.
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
const radical=[c(3),[-1n,0n,4n],[4n,0n,-1n]];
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

const pts=[[zero,zero],[t4,zero],[two,H],[half,mono(mulInt(u,2),4)],[rr,rh],
 [add(mono(u2),mono(u,6)),sub(mono(u2,2),mono(u,4))]];
const pointNames=['a','c','v','x','r','b'];
const representatives=[[0,1],[0,2],[2,3],[1,4],[3,4],[1,5],[3,5],[4,5]];
function lengthSquared(i,j){
 const dx=sub(pts[i][0],pts[j][0]),dy=sub(pts[i][1],pts[j][1]);
 return add(multiply(dx,dx),multiply(dy,dy));
}
const vals=representatives.map(([i,j])=>lengthSquared(i,j));
const distinctSymbols=new Set(vals.map(named));
if(distinctSymbols.size!==8)throw Error('fixed symbolic distances coincide');
for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){
 if(!distinctSymbols.has(named(lengthSquared(i,j))))throw Error('fixed pair missing from palette');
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


const palette=vals.map((_,i)=>i),start=SCALE,finish=divCeil(283n*SCALE,200n);
const subI=(x,y)=>[x[0]-y[1],x[1]-y[0]],sqI=x=>mulI(x,x);
const disjoint=(x,y)=>x[0]>y[1]||y[0]>x[1];
function squarefreeNorm(x){
 const f=norm(x);if(!f.length)throw Error('identically zero norm');
 const p=omit(f);return primZ(exactDiv(p,zgcd(p,deriv(p))));
}
function isolate(sf,certify){
 const seq=sturm(sf);
 if(!evsign(sf,start,SCALE)||!evsign(sf,finish,SCALE))throw Error('endpoint root');
 const roots=variation(seq,start,SCALE)-variation(seq,finish,SCALE),stack=[[start,finish,roots]],out=[];
 while(stack.length){
  const [lo,hi,n]=stack.pop();if(!n)continue;
  if(n===1&&hi-lo<(SCALE>>38n)){
   const why=certify([lo,hi]);if(why){out.push([String(lo),String(hi),why]);continue}
  }
  if(hi-lo<=4n)throw Error('unresolved physical candidate at '+lo);
  let mid=(lo+hi)/2n;if(!evsign(sf,mid,SCALE))mid++;
  if(!evsign(sf,mid,SCALE)||mid>=hi)throw Error('overlapping dyadic roots');
  const count=variation(seq,lo,SCALE)-variation(seq,mid,SCALE);
  stack.push([lo,mid,count],[mid,hi,n-count]);
 }
 return out;
}

const mz=multiply,square=z=>mz(z,z),minusR=z=>sub(zero,z),sum=(...args)=>args.reduce(add,zero);
const four=mono(c(4)),sixteen=mono(c(16)),dD=mono(u2),gF=mz(sixteen,dD),dia=vals[0],old=[0,1,2,3,4];
const Rzero=v=>v.every(p=>!p.length);
const fixedNorm=i=>add(square(pts[i][0]),square(pts[i][1]));
function observers(isB){
 const rows=(isB?[0,2,3,4]:[1,2,3,4]).map(i=>{
  const [x,y]=pts[i];
  return isB?[fixedNorm(i),sub(gF,mz(four,x)),minusR(mz(two,y))]:
     [sub(add(dia,fixedNorm(i)),mz(mz(two,pts[1][0]),x)),mz(four,x),minusR(mz(two,y))];
 });
 const equalities=[];
 function record(label,G){
  const [c0,c1,cy]=G;
  const p=Rzero(cy)?[c0,c1]:[square(c0),sub(mz(two,mz(c0,c1)),mz(gF,square(cy))),add(square(c1),mz(four,square(cy)))];
  while(p.length>1&&Rzero(p[0]))p.shift();
  while(p.length>1&&Rzero(p.reduce(add,zero))){const q=[];q[p.length-2]=p.at(-1);for(let k=p.length-2;k>0;k--)q[k-1]=add(p[k],q[k]);p.splice(0,p.length,...q);}
  if(p.length===1)return;
  if(Rzero(p.at(-1)))throw Error('degenerate pin '+label);
  equalities.push({label,G,p});
 }
 for(let i=0;i<4;i++){
  for(const k of old.slice(2))record(i+'=k'+k,[sub(rows[i][0],vals[k]),rows[i][1],rows[i][2]]);
  for(let j=0;j<i;j++)record(i+'=v'+j,rows[i].map((v,k)=>sub(v,rows[j][k])));
 }
 return equalities;
}
const BP=observers(true),UP=observers(false);
function trimR(q){while(q.length&&Rzero(q.at(-1)))q.pop();return q}
const psum=(p,q)=>trimR(Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(p[i]||zero,q[i]||zero)));
const pdiff=(p,q)=>psum(p,q.map(minusR));
function pprod(p,q){const a=Array.from({length:p.length+q.length},()=>zero);
 for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]=add(a[i+j],mz(p[i],q[j]));return trimR(a);}
function factorPoly(p){
 p=trimR(p);if(!p.length)return {p,g:[]};
 let ix=Array.from({length:rank},(_,i)=>i).filter(i=>p.some(x=>x[i].length));
 let mask=ix.reduce((x,y)=>x&y);if(mask)p=p.map(n=>n.map((_,i)=>(i&mask)?[]:n[i|mask]));
 const list=p.flat().filter(x=>x.length);
 let g=list[0];for(const f of list.slice(1)){g=zgcd(g,f);if(g.length<2)break}
 g=primZ(g);if(g.length>1)p=p.map(v=>v.map(z=>exactDiv(z,g)));
 let denom=0n;for(const v of p)for(const z of v)for(const x of z)denom=agcd(denom,x);
 if(denom>1n)p=p.map(v=>v.map(z=>z.map(x=>x/denom)));return {p,g};
}
const A=add(mz(mono(c(3)),dD),oneZ),C=mz(dD,square(sub(dD,oneZ)));
function crossPolynomial(uq){
 const p=factorPoly(uq.p).p,[c,b,a]=p;
 if(p.length===2){const t=mz(c,b);return factorPoly([mz(C,square(b)),add(square(c),mz(A,t)),minusR(t)]).p}
 const P=[mz(a,C),minusR(c)],Q=[zero,minusR(add(mz(a,A),b)),a],R=[mz(b,C),mz(c,A),minusR(c)];
 return factorPoly(pdiff(pprod(P,P),pprod(Q,R))).p;
}
function remaining(Bpin,H){
 const p=factorPoly(Bpin.p).p,[c,b,a]=p;
 if(p.length===2){
  let v=H.at(-1),pow=oneZ;
  for(let j=H.length-2;j>=0;j--){pow=mz(pow,b);v=sub(mz(pow,H[j]),mz(c,v));}
  return v;
 }
 let u=zero,v=H.at(-1),pow=oneZ;
 for(let i=H.length-2;i>=0;i--){pow=mz(pow,a);[u,v]=[sub(mz(a,v),mz(b,u)),sub(mz(pow,H[i]),mz(c,u))];}
 return sum(mz(a,square(v)),minusR(mz(b,mz(u,v))),mz(c,square(u)));
}
const Hs=UP.map(crossPolynomial);
function candidateNorm(i,j){
 const v=remaining(BP[i],Hs[j]);if(Rzero(v))return null;
 const {p,g}=factorPoly([v]);const z=omit(times(g,norm(p[0])));
 return primZ(exactDiv(z,zgcd(z,deriv(z))));
}

const iz=x=>[x*SCALE,x*SCALE],negI=x=>[-x[1],-x[0]],subb=(x,y)=>addI(x,negI(y));
const abssq=x=>{const [l,h]=x;if(l>=0n)return mulI(x,x);if(h<=0n)return mulI(negI(x),negI(x));return [0n,mulI([0n,(-l>h?-l:h)],[0n,(-l>h?-l:h)])[1]]};
function divI(x,y){if(y[1]<0n)return divI(negI(x),negI(y));if(y[0]<=0n)return null;
 let lo=null,hi=null;for(const a of x)for(const b of y){let l=divFloor(a*SCALE,b),u=divCeil(a*SCALE,b);if(lo===null||l<lo)lo=l;if(hi===null||u>hi)hi=u;}return[lo,hi];}
const posroot=x=>x[1]<0n?null:rt([x[0]>0n?x[0]:0n,x[1]]);
function variableRoots(p,I){
 const cs=p.map(t=>at(t,I)),[v,b,a]=cs;if(!a){const root=divI(negI(v),b);return root?[root]:null;}
 const disc=posroot(subb(abssq(b),mulI(iz(4n),mulI(a,v))));if(!disc)return [];
 const den=mulI(iz(2n),a);const x=divI(addI(negI(b),disc),den),y=divI(subb(negI(b),disc),den);
 return x&&y?[x,y]:null;
}
const clip=x=>[x[0]>0n?x[0]:0n,x[1]<SCALE?x[1]:SCALE];
const squared=(p,q)=>addI(abssq(subb(p[0],q[0])),abssq(subb(p[1],q[1])));
function separatedP(pt){let rs=[];for(let i=0;i<pt.length;i++)for(let j=0;j<i;j++)rs.push(squared(pt[i],pt[j]));
 rs.sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);let hi=0n,num=0;for(const box of rs)if(box[0]>hi){hi=box[1];num++;}return num;}
function certifiedSwitches(pt,unit){
 const centers=[0,1,2,6],out=pt.slice();
 for(let m=0;m<centers.length;m++)for(let n=0;n<m;n++){
  const p=pt[centers[m]],q=pt[centers[n]],l=squared(p,q),ratio=divI(unit,l);if(!ratio)continue;
  const f=posroot(subb(ratio,[SCALE/4n,SCALE/4n]));if(!f||f[0]<=0n)continue;
  const x0=mulI(addI(p[0],q[0]),[SCALE/2n,SCALE/2n]),y0=mulI(addI(p[1],q[1]),[SCALE/2n,SCALE/2n]);
  const xx=mulI(f,subb(q[1],p[1])),yy=mulI(f,subb(p[0],q[0]));
  for(const sign of [1n,-1n]){
   const candidate=[addI(x0,mulI(iz(sign),xx)),addI(y0,mulI(iz(sign),yy))];
   if(centers.every((ind,k)=>k===m||k===n||squared(candidate,pt[ind])[1]<unit[0]))out.push(candidate);
  }
 }
 return out;
}
function physicalCheck(i,j,I){
 const B=variableRoots(BP[i].p,I),U=variableRoots(UP[j].p,I);if(!B||!U)return null;
 const base=pts.slice(0,5).map(p=>p.map(v=>at(v,I))),unit=at(vals[1],I),fourD2=at(t4,I);
 let branches=[];
 for(let si=0;si<B.length;si++)for(let ti=0;ti<U.length;ti++){
  const S=clip(B[si]),T=clip(U[ti]);if(S[0]>S[1]||T[0]>T[1]||S[1]<=0n||S[0]>=SCALE||T[1]<=0n||T[0]>=SCALE){branches.push('outside');continue;}
  const by=mulI(iz(2n),posroot(mulI(S,subb(fourD2,S)))),uy=mulI(iz(2n),posroot(mulI(T,subb(fourD2,T))));
  const b=[mulI(iz(2n),S),by],u=[subb(fourD2,mulI(iz(2n),T)),uy];
  if(disjoint(squared(b,u),unit)){branches.push('low pair');continue;}
  const obs=[[BP[i],S,by],[UP[j],T,uy]],bad=obs.some(([pin,W,Y])=>{
   const coeff=pin.G.map(v=>at(v,I)),res=addI(coeff[0],addI(mulI(coeff[1],W),mulI(coeff[2],Y)));return res[0]>0n||res[1]<0n;});
  if(bad){branches.push('signed pin');continue;}
  const sites=[...base,b,u];if(separatedP(sites)>=9){branches.push('nine');continue;}
  if(separatedP(certifiedSwitches(sites,unit))>=9){branches.push('switch');continue;}
  return null;
 }return branches.join('/')||'no real branches';
}

const referenceI=[6n*SCALE/5n,6n*SCALE/5n+1n],referenceRoots=[];
for(let k=0;k<8;k++)for(let l=0;l<k;l++){
 const sf=squarefreeNorm(sub(vals[k],vals[l]));
 const hits=isolate(sf,I=>disjoint(at(vals[k],I),at(vals[l],I))?'eight reference lengths distinct':null);
 for(const hit of hits)referenceRoots.push([l,k,...hit]);
}
if(!(at(vals[3],referenceI)[1]<at(vals[5],referenceI)[0]&&at(vals[7],referenceI)[1]<at(vals[5],referenceI)[0]))throw Error('reference distance order');
function inspectPair(i,j){
 const rec={i,j,b:BP[i].label,u:UP[j].label,roots:[],unresolved:[]};
 if(rec.b==='0=k3'||rec.u==='0=k3'){rec.excluded='below the necessary low spoke';return rec;}
 if(rec.u==='3=k3'){rec.excluded='reflected r angle below the low spoke';return rec;}
 if(rec.u==='3=v0'){rec.excluded='ur shorter than uc';return rec;}
 if(rec.b==='3=v1'){rec.excluded='bv shorter than br';return rec;}
 const mirror=rec.b==='2=v0'&&rec.u==='2=v0';
 const sf=mirror?[2n,3n,-4n,-1n,1n]:candidateNorm(i,j);
 if(mirror)rec.mirror=true;
 if(!sf){rec.identity=true;return rec;}
 rec.degree=sf.length-1;const st=sturm(sf),lo=SCALE,hi=divCeil(283n*SCALE,200n);
 if(!evsign(sf,lo,SCALE)||!evsign(sf,hi,SCALE))throw Error('search endpoint root');
 const N=variation(st,lo,SCALE)-variation(st,hi,SCALE),stack=[[lo,hi,N]];
 while(stack.length){const [l,h,n]=stack.pop();if(!n)continue;
  if(n===1&&h-l<(SCALE>>36n)){const why=physicalCheck(i,j,[l,h]);if(why!==null){rec.roots.push([String(l),String(h),why]);continue;}}
  if(h-l<=8n){rec.unresolved.push([String(l),String(h),n]);continue;}
  let m=(l+h)/2n;if(!evsign(sf,m,SCALE))m++;if(!evsign(sf,m,SCALE)||m>=h)throw Error('bisector root');
  const num=variation(st,l,SCALE)-variation(st,m,SCALE);stack.push([l,m,num],[m,h,n-num]);
 }return rec;
}
const arg=process.argv[2];
const rows=arg===undefined?BP.map((_,i)=>i):[Number(arg)];
if(rows.some(i=>!Number.isInteger(i)||i<0||i>=BP.length))throw Error('expected a row number from 0 through 17');
const families=rows.flatMap(i=>UP.map((_,j)=>inspectPair(i,j)));
console.log(JSON.stringify({source:'four joined diameters, nonsingleton high',scale:String(SCALE),fixedComparisons:28,referenceRoots,families},null,2));
if(families.some(q=>q.identity||q.unresolved.length))process.exitCode=1;
