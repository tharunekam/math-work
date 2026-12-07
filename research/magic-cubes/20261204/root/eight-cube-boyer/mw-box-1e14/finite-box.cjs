'use strict';
const D=1147627,A=240597;
const basis=[[320268,1,179670348,1],[1059348,1,1090069092,1],[13771524,1,51106125564,1],[2703801,25,3297904299,125]];
function mod(a,p){const x=a%p;return x<0?x+p:x;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function lcm(a,b){return a/gcd(a,b)*b;}
function prime(n){if(n<2)return false;for(let k=2;k*k<=n;k++)if(!(n%k))return false;return true;}
function field(p){
 if(!prime(p)||p%6!==1||D%p===0)throw Error('prime of bad or unsupported reduction');
 const iv=new Uint32Array(p);iv[1]=1;for(let j=2;j<p;j++)iv[j]=mod(-Math.floor(p/j)*iv[p%j],p);
 const cube=new Uint8Array(p);for(let j=0;j<p;j++)cube[(j*j%p)*j%p]=1;
 const mk=(x,y)=>1+x*p+y;
 function add(P,Q){if(!P)return Q;if(!Q)return P;
  const x=Math.floor((P-1)/p),y=(P-1)%p,u=Math.floor((Q-1)/p),v=(Q-1)%p;
  if(x===u&&!( (y+v)%p))return 0;
  const slope=x===u?3*(x*x%p)*iv[2*y%p]%p:mod((v-y)*iv[mod(u-x,p)],p);
  const w=mod(slope*slope-x-u,p);return mk(w,mod(slope*(x-w)-y,p));
 }
 function mul(P,n){let r=0;while(n){if(n%2)r=add(r,P);P=add(P,P);n=Math.floor(n/2);}return r;}
 const gs=basis.map(([x,v,y,w])=>{if(v%p===0)return 0;
  const u=(x%p)*iv[v%p]%p,z=(y%p)*iv[w%p]%p;
  if(mod((u*u%p)*u-(432*(D%p)**2)%p-z*z,p)!==0)throw Error('basis off curve');return mk(u,z);});
 function accept(P){if(!P)return true;const x=Math.floor((P-1)/p),y=(P-1)%p;
  if(!x)return true;const b=mod((y-36*(D%p))*iv[6*x%p],p);
  return !!cube[mod((b*b%p)*b-A,p)];}
 function subgroup(gs){const pts=[0],S=new Set(pts);
  for(const G of gs){if(S.has(G))continue;const old=pts.slice();let Q=G;
   while(!S.has(Q)){for(const P of old)pts.push(add(P,Q));Q=add(Q,G);}
   for(const P of pts)S.add(P);
  }return pts;}
 const H=subgroup(gs),n=H.length;let exp=1;const order=gs.map(G=>{let ord=n,t=n;
  for(let f=2;f*f<=t;f++)if(t%f===0){while(t%f===0)t/=f;while(ord%f===0&&mul(G,ord/f)===0)ord/=f;}
  if(t>1)while(ord%t===0&&mul(G,ord/t)===0)ord/=t;
  exp=lcm(exp,ord);return ord;});
 function quotient(M){
  const K=subgroup(gs.map(G=>mul(G,M))),coset=new Map(),reps=[],ok=[];
  for(const P of H){if(coset.has(P))continue;const j=reps.length;reps.push(P);let good=false;
   for(const T of K){const W=add(P,T);coset.set(W,j);if(accept(W))good=true;}ok.push(+good);}
  if(coset.size!==n||reps.length*K.length!==n)throw Error('coset mismatch');
  const allow=ok.reduce((a,b)=>a+b,0);
  if(allow===ok.length)return null;
  const step=gs.map(G=>reps.map(P=>coset.get(add(P,G))));
  return {p,n,exp,order,kernel:K.length,q:ok.length,allow,step,ok};
 }
 return {p,n,exp,order,allowed:H.filter(accept).length,quotient,gs,mul,add,accept,H};
}

function cubicField(p){
 if(!prime(p)||p%6!==1||D%p===0)throw Error('prime of bad or unsupported reduction');
 const iv=new Int32Array(p);iv[1]=1;for(let j=2;j<p;j++)iv[j]=mod(-Math.floor(p/j)*iv[p%j],p);
 const d=D%p,cubes=new Uint8Array(p);for(let j=0;j<p;j++)cubes[j*j%p*j%p]=1;
 function norm(X,Y,Z){X=mod(X,p);Y=mod(Y,p);Z=mod(Z,p);
   if(Z){const v=iv[Z];return 1+(X*v%p)*p+Y*v%p;}
   if(!X)throw Error('zero projective point');return 1+p*p+Y*iv[X]%p;
 }
 const O=norm(1,-1,0);
 function pt(P){if(P>p*p)return [1,P-1-p*p,0];return [Math.floor((P-1)/p),(P-1)%p,1];}
 const tr=(a,b,c)=>mod((a[0]*b[0]%p)*c[0]+(a[1]*b[1]%p)*c[1]-d*((a[2]*b[2]%p)*c[2]%p),p);
 function add(I,J){if(I===O)return J;if(J===O)return I;const P=pt(I),Q=pt(J);let R;
  if(I===J){const v=P[0]?[-P[1]*P[1]%p,P[0]*P[0]%p,0]:[1,0,0];
    if(tr(P,P,v))throw Error('wrong tangent direction');
    if(!P[2]){
      // At infinity the tangent direction (0,0,1) is independent of P.
      v[0]=v[1]=0;v[2]=1;
    }
    const w=tr(v,v,v),k=3*tr(P,v,v);R=P.map((x,i)=>w*x-k*v[i]);
  }else{const a=tr(P,P,Q),b=tr(P,Q,Q);R=P.map((x,i)=>b*x-a*Q[i]);}
  return norm(R[1],R[0],R[2]);
 }
 const gs=basis.map(([xn,xd,yn,yd])=>{if(xd%p===0)return O;
   const x=(xn%p)*iv[xd%p]%p,y=(yn%p)*iv[yd%p]%p;
   const id=norm(y+36*d,36*d-y,6*x);const P=pt(id);if(tr(P,P,P))throw Error('basis off Fermat cubic');return id;});
 function accept(I){const [x,y,z]=pt(I);return !!cubes[mod(-(y*y%p)*y-(A%p)*z,p)];}
 function mult(P,k){let V=O;while(k){if(k%2)V=add(V,P);P=add(P,P);k=Math.floor(k/2);}return V;}
 function span(vecs){const H=[O],seen=new Set(H);for(const G of vecs){if(seen.has(G))continue;
   const prev=H.slice();let d=G;while(!seen.has(d)){for(const v of prev)H.push(add(v,d));d=add(d,G);}
   for(const v of H)seen.add(v);}return H;}
 function rule(M){
  const H=span(gs),K=span(gs.map(G=>mult(G,M))),qmap=new Map(),qreps=[],ok=[];
  for(const y of H){if(qmap.has(y))continue;const idx=qreps.length;qreps.push(y);let s=false;
   for(const k of K){const z=add(y,k);qmap.set(z,idx);if(accept(z))s=true;}ok.push(+s);}
  const step=gs.map(g=>qreps.map(y=>qmap.get(add(y,g))));
  if(H.length!==qmap.size||H.length!==K.length*ok.length)throw Error('wrong coset decomposition');
  return {p,n:H.length,q:ok.length,kernel:K.length,allow:ok.reduce((a,b)=>a+b,0),step,ok};
 }
 return {O,gs,pt,add,mult,span,accept,rule};
}


function testOnOffset(rule,center,M){
 const orders=[],pows=rule.step.map(s=>{let length=1,z=s[0];while(z){z=s[z];length++;}orders.push(length);
  const a=[Uint32Array.from(s)];for(let bit=2;bit<length;bit*=2){const prev=a.at(-1),a2=new Uint32Array(prev.length);for(let i=0;i<a2.length;i++)a2[i]=prev[prev[i]];a.push(a2);}return a;});
 const multiplier=orders.map(o=>M%o);
 return (a,b,c,d)=>{let state=0;const coeff=[a,b,c,d];for(let i=0;i<4;i++){let v=mod(center[i]+multiplier[i]*coeff[i],orders[i]),k=0;
   while(v){if(v%2)state=pows[i][k][state];v=Math.floor(v/2);k++;}}
  return !!rule.ok[state];};
}
function finiteBox(M,B,engine){
 if(!['fermat','weierstrass'].includes(engine))throw Error('unknown engine');
 function project(p,m){if(engine==='fermat'){const f=cubicField(p);return f.rule(m||f.span(f.gs).length);}const f=field(p);return f.quotient(m||f.n);}
 const cs=[[0,0,0,0],[0,1,0,0],[1,0,0,0]],spec=[[17,[3469,13669,24379,41413,44983]],[23,[6211,19183,32983,42643]],[29,[2437,17923,32887]]];
 const masks=spec.map(([q,primes])=>{
  const ts=cs.map(()=>new Uint8Array(q**4).fill(1));
  for(const p of primes){const r=project(p,M*q);if(!r)continue;
   for(let k=0;k<3;k++){const pass=testOnOffset(r,cs[k],M),mask=ts[k];let n=-1;
    for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++)for(let d=0;d<q;d++)
      if(mask[++n]&&!pass(a,b,c,d))mask[n]=0;
   }}
  return {q,primes,ts};});
 const extra=[127,157,181,223,283,313,337,349,379].map(p=>{
  const r=project(p,0);return {p,tests:cs.map(c=>testOnOffset(r,c,M)),hits:0};});
 const forms=(q,a,b,c,d)=>((mod(a,q)*q+mod(b,q))*q+mod(c,q))*q+mod(d,q);
 let after17=0,after23=0,after29=0;const hits=[],by=[],periods=masks.map(z=>({q:z.q,primes:z.primes,survivors:z.ts.map(v=>v.reduce((a,b)=>a+b,0))}));
 for(let ci=0;ci<3;ci++){const cent=cs[ci],lo=cent.map(c=>Math.ceil((-B-c)/M)),hi=cent.map(c=>Math.floor((B-c)/M));
  for(let i=0;i<4;i++){const m=BigInt(M),bb=BigInt(B),c=BigInt(cent[i]);
   if(c+BigInt(lo[i])*m < -bb||c+BigInt(lo[i]-1)*m>=-bb||c+BigInt(hi[i])*m>bb||c+BigInt(hi[i]+1)*m<=bb)throw Error('incorrect box bounds');}
  by.push({center:cent,min:lo,max:hi});
  for(let idx=0;idx<17**4;idx++)if(masks[0].ts[ci][idx]){
    const r=[];let n=idx;for(let i=0;i<4;i++){r.unshift(n%17);n=Math.floor(n/17);}
    let start=r.map((v,i)=>lo[i]+mod(v-lo[i],17));
    for(let a=start[0];a<=hi[0];a+=17)for(let b=start[1];b<=hi[1];b+=17)for(let c=start[2];c<=hi[2];c+=17)for(let d=start[3];d<=hi[3];d+=17){
     after17++;if(!masks[1].ts[ci][forms(23,a,b,c,d)])continue;
     after23++;if(!masks[2].ts[ci][forms(29,a,b,c,d)])continue;
     after29++;let j=0;for(;j<extra.length;j++){if(!extra[j].tests[ci](a,b,c,d))break;extra[j].hits++;}
     if(j===extra.length)hits.push([a,b,c,d].map((v,i)=>cent[i]+M*v));
    }
  }
 }
 return {M,bound:String(B),vectors:String((2n*BigInt(B)+1n)**4n),periods,offset_boxes:by,after17,after23,after29,
  fields:extra.map(x=>({p:x.p,remaining:x.hits})),hits};
}

const engine=process.argv[2]||'weierstrass';console.log(JSON.stringify(finiteBox(1352045494800,100000000000000,engine),null,2));
