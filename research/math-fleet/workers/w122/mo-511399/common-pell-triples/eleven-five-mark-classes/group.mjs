function makeCurve(cfg){
 const roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],A=-roots[1]-roots[2],B=roots[1]*roots[2];
 const gs=cfg.gens.map(p=>p.map(BigInt));
 function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
 function sqrt(n){if(n<0n)throw Error('negative');if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let b=(a+n/a)>>1n;if(b>=a)return a;a=b;}}
 function norm(x,y,z){if(!z)return null;if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),h=sqrt(g);if(h*h!==g||y%(h*g))throw Error('fraction');return [x/g,y/(g*h),z/h];}
 function add(P,Q){if(!P)return Q;if(!Q)return P;const [x,y,d]=P,[v,w,e]=Q,dd=d*d,ee=e*e,U=x*ee,V=v*dd,S=y*ee*e,T=w*dd*d;let h,m,z,X;if(U===V){if(T!==S||!y)return null;h=2n*y;m=3n*x*x+2n*A*x*dd+B*dd*dd;z=h*d;X=m*m-2n*x*h*h-A*z*z;return norm(X,m*(x*h*h-X)-y*h*h*h,z);}h=V-U;m=T-S;z=h*d*e;X=m*m-(U+V)*h*h-A*z*z;return norm(X,m*(U*h*h-X)-S*h*h*h,z);}
 return {gs,roots,A,B,gcd,sqrt,add};
}
function arithmeticBounds(cfg) {
 const p=BigInt(cfg.p),q=BigInt(cfg.q),res=256n*(p*q*(q-p))**4n;
 const bits=x=>BigInt(x.toString(2).length);
 const Cminus=bits(res)+2n*bits(q),Cplus=bits((1n+p*q)**2n)+4n;
 return {Cminus,Cplus};
}
function heights(cfg,onlyPoint=false) {
 const {gs,add,A,B,gcd}=makeCurve(cfg),{Cminus,Cplus}=arithmeticBounds(cfg);
 const denom=24576n,E=100000000n,M=1000000n;
 function hh(P){let n=P[0],d=P[2]**2n;for(let i=0;i<6;i++){
  const f=(n*n-B*d*d)**2n,g=4n*n*d*(n*n+A*n*d+B*d*d),v=gcd(f,g);n=f/v;d=g/v;
  if(d<0n){d=-d;n=-n;}
 }
 const a=n<0n?-n:n,b=BigInt((a>d?a:d).toString(2).length);
 return [((b-1n)*3n*69314718n-Cminus*E)*M/(denom*E)-1n,(b*3n*69314719n+Cplus*E)*M/(denom*E)+1n];
 }
 if(onlyPoint)return {hh};
 const box=[],hs=gs.map(hh);
 for(let i=0;i<gs.length;i++)for(let j=i;j<gs.length;j++){
 if(i===j)box.push([i,j,...hs[i].map(Number)]);
 else {const h=hh(add(gs[i],gs[j]));box.push([i,j,Number((h[0]-hs[i][1]-hs[j][1])/2n-1n),Number((h[1]-hs[i][0]-hs[j][0])/2n+1n)]);}
 }
 return {hh,box};
}
function minimumHeight(cfg,heightEighths) {
 const {gcd,sqrt}=makeCurve(cfg),{hh}=heights(cfg,true),p=BigInt(cfg.p),q=BigInt(cfg.q);
 
 let K=1n;
 for(const s0 of cfg.primes){const s=BigInt(s0);let e=0;
 const vals=[p,q,q-p].map(gap=>{let t=0;while(gap%s===0n){gap/=s;t++;}return t;}).sort((a,b)=>a-b);e=vals[2];
 if(e===0)throw Error('prime list check');
 if(vals[0]>0){if(vals[2]===vals[0])throw Error('unhandled equal-depth cluster');K*=s**BigInt(2*(vals[2]+vals[0])+(s===2n?2:0));}
 else if(s===2n) K*=s**BigInt(2*e+2);
 else if(e>1) K*=s**BigInt(2*e);
 }
 // For a trial height j/8, exp(24j/8) is below 2^ceil(3000j/693).
 const upper=(2n**BigInt(Math.ceil(3*heightEighths*1000/693)))*K*q*q/((q-p)**2n);
 let lo=0n,hi=1n;while(hi**3n<=upper)hi*=2n;
 while(lo+1n<hi){const mid=(lo+hi)/2n;if(mid**3n<=upper)lo=mid;else hi=mid;}
 const maxN=lo, maxD=sqrt(maxN/q), maxU=sqrt(maxN);
 if(maxN>2000000000000000n)throw Error('enumeration bound');
 const ip=Number(p),iq=Number(q),aMax=Number(maxU),dMax=Number(maxD),records=[];
 let pairs=0;
 for(let d=1;d<=dMax;d++)for(let a=Number(sqrt(q*BigInt(d*d)));a<=aMax;a++){
 const n=a*a,dd=d*d;if(n<=iq*dd)continue;pairs++;
 const b=Number(sqrt(BigInt(n-ip*dd))),c=Number(sqrt(BigInt(n-iq*dd)));
 if(b*b!==n-ip*dd||c*c!==n-iq*dd||gcd(BigInt(a),BigInt(d))!==1n)continue;
 const P=[BigInt(n),BigInt(a)*BigInt(b)*BigInt(c),BigInt(d)];
 const range=hh(P);if(range[0]<=(500000n*BigInt(heightEighths)))throw Error('lower height too small '+P+' '+range);
 records.push({abscissa:[n,dd],lowerHeight:String(range[0])});
 }
 return {K:String(K),maxN:String(maxN),maxD:String(maxD),pairs,records};
}
function constants(box){const n=Math.max(...box.map(v=>v[1]))+1,scale=2000000,S=Array.from({length:n},()=>Array(n)),r=Array(n).fill(0);for(const[i,j,l,u]of box){S[i][j]=S[j][i]=BigInt(l+u);r[i]+=u-l;if(i!==j)r[j]+=u-l;}const err=BigInt(Math.max(...r)),det=a=>a.length?a[0].reduce((s,v,j)=>s+(j%2?-v:v)*det(a.slice(1).map(R=>R.filter((_,i)=>i!==j))),0n):1n;let low=0,high=scale*5;while(high>low+1){const z=Math.floor((low+high)/2),T=S.map((R,i)=>R.map((v,j)=>v-(i===j?err+BigInt(z):0n)));if(Array.from({length:n},(_,i)=>i+1).every(k=>det(T.slice(0,k).map(x=>x.slice(0,k)))>0n))low=z;else high=z;}const U=S.map((R,i)=>R.map((v,j)=>v+(i===j?err:0n)));return {scale,rad:String(err),lambdaNum:low,upperDet:String(det(U)),det:Number(det(U))/scale**n};}
function saturate(cfg,bound,lmax){
 const pts=cfg.gens,rank=pts.length;
 const bad=new Set(cfg.primes),com=new Uint8Array(lmax+1),pr=[];
 for(let i=2;i<=lmax;i++)if(!com[i]){pr.push(i);for(let j=i*i;j<=lmax;j+=i)com[j]=1;}
 const targets=pr.filter(v=>v<=bound&&v>2),rows=new Map(targets.map(v=>[v,[]])),probes=new Map(targets.map(v=>[v,[]]));
 function mod(a,p){const v=a%p;return v<0?v+p:v;}
 function inv(a,n){let m=n,b=0,c=1;a=mod(a,n);while(a){const q=Math.floor(m/a);[a,m]=[m-q*a,a];[b,c]=[c,b-q*c];}if(m!==1)throw Error('inverse');return mod(b,n);}
 for(const l of pr){if(bad.has(l))continue;if(targets.every(p=>rows.get(p).length===rank))break;
  const sq=new Int8Array(l);for(let i=0;i<l;i++)sq[i*i%l]++;
  const s=cfg.p%l,t=cfg.q%l,A=mod(-s-t,l),B=s*t%l;
  let order=1;for(let i=0;i<l;i++)order+=sq[mod(((i*(i-s))%l)*(i-t),l)];
  function add(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[v,w]=Q;let m;
   if(x===v){if((y+w)%l===0)return null;m=mod((3*x*x+2*A*x+B)%l*inv(2*y,l),l);}
   else m=mod((w-y)*inv(v-x,l),l);
   const z=mod(m*m-x-v-A,l);return [z,mod(m*(x-z)-y,l)];
  }
  function mul(n,P){let Q=null;while(n){if(n%2)Q=add(Q,P);P=add(P,P);n=Math.floor(n/2);}return Q;}
  for(const p of targets){const data=rows.get(p);if(l===p||order%p||order%(p*p)===0||data.length===rank)continue;
   const ps=pts.map(([x,y,z])=>{
    const residue=v=>Number((BigInt(v)%BigInt(l)+BigInt(l))%BigInt(l));
    if(residue(z)===0)return null;const iz=inv(residue(z),l),iz2=iz*iz%l;
    const X=residue(x)*iz2%l,Y=residue(y)*(iz2*iz%l)%l;
    if(mod(Y*Y-X*(X-s)*(X-t),l)!==0)throw Error('invalid good reduction');
    return mul(order/p,[X,Y]);
   }),G=ps.find(v=>v);if(!G)continue;
   const logs=new Map([['O',0]]);let P=null;for(let j=1;j<p;j++){P=add(P,G);logs.set(P.join(','),j);}if(logs.size!==p||add(P,G)!==null)throw Error('subgroup');
   const row=ps.map(P=>logs.get(P?P.join(','):'O'));if(row.some(x=>x===undefined))throw Error('DLog');const v=row.slice();
   for(const old of data){const h=v[old.pivot];for(let i=0;i<rank;i++)v[i]=mod(v[i]-h*old.row[i],p);}
   const pivot=v.findIndex(x=>x!==0);if(pivot<0)continue;
   const sc=inv(v[pivot],p);for(let i=0;i<rank;i++)v[i]=v[i]*sc%p;
   data.push({pivot,row:v});probes.get(p).push({l,order,row});
  }
 }return Object.fromEntries(probes);
}
function isogenyChecks(cfg){
 const degrees=[3,5,7,11,13,17,19,37,43,67,163],out={},torsion={};
 for(const l of [5,7,11,19,23,29,31,37,41,43,47,59,61,67,71,73,79,83,89,97]){
  if(cfg.primes.includes(l))continue;
  const squares=Array(l).fill(0);for(let a=0;a<l;a++)squares[a*a%l]++;
  let order=1;for(let x=0;x<l;x++){const f=x*(x-cfg.p%l)*(x-cfg.q%l);order+=squares[(f%l+l)%l];}
  torsion[l]=order;
  for(const p of degrees){if(out[p]||p===l)continue;const a=l+1-order,d=((a*a-4*l)%p+p)%p;let square=false;for(let k=0;k<p;k++)if(k*k%p===d)square=true;if(!square)out[p]=[l,order,d];}
 }
 if(Object.keys(out).length!==degrees.length)throw Error('odd isogeny residue');
 return {oddIsogenies:out,torsionCounts:torsion};
}


export {makeCurve,arithmeticBounds,heights,minimumHeight,constants,saturate,isogenyChecks};
