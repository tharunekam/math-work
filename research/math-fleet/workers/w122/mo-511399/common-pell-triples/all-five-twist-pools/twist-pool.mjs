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

function walker(p,q,cmax,callback) {
 const gap=q-p;
 function divisors(v){let ds=[];for(let i=1;i*i<=v;i++)if(v%i===0){ds.push(i);if(i*i!==v)ds.push(v/i);}return ds;}
 const inv=(u,m)=>{if(m===1)return 0;let r=u,s=m,a=1,b=0;while(s){const t=Math.floor(r/s);[r,s]=[s,r-t*s];[a,b]=[b,a-t*b];}if(r!==1)throw Error('CRT coprimality');return(a%m+m)%m;};
 let total=0;
 for(const aDiv of divisors(gap))for(const bDiv of divisors(q))for(const dDiv of divisors(p)){
  if(aDiv>cmax || bDiv>cmax || dDiv>=cmax)continue;
  const lim=Math.floor(cmax/(p/dDiv));if(!lim)continue;
  const invB=inv(bDiv,dDiv);
  const top=Math.min(Math.floor(cmax/aDiv),Math.floor(Math.sqrt(lim*bDiv/aDiv))+1);
  for(let u=1;u<=top;u++){const a=aDiv*u,s=Math.floor(a/bDiv)+1,e=Math.min(Math.floor(lim/u),Math.floor((q*a-1)/(gap*bDiv)),Math.floor(cmax/bDiv));
   if(s>e)continue;const residue=((a%dDiv)*invB)%dDiv;let v=s+((residue-s)%dDiv+dDiv)%dDiv;
   for(;v<=e;v+=dDiv){const b=bDiv*v;if(gcd(a,b)!==1||gcd(a,gap)!==aDiv||gcd(b,q)!==bDiv||gcd(b-a,p)!==dDiv)continue;
    const D=q*a-gap*b,G=aDiv*bDiv*dDiv;if(D%G)throw Error('scale divisibility');const mult=D/G,A=a*mult,B=b*mult,C=(p/dDiv)*u*v;
    if(!(0<A&&A<B&&B<C&&C<=cmax)||gcd(gcd(A,B),C)!==1)throw Error('bad normalized triple');
    callback(a,b,A,B,C);total++;
   }
  }
 }return total;
}
function tables(){
 const primes=[11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139];
 return primes.map(p=>{
  const squares=Array(p).fill(false);for(let i=0;i<p;i++)squares[i*i%p]=true;
  const neg=new Uint32Array(p*p),zero=new Uint32Array(p*p);
  for(let a=0;a<p;a++){let n=0,z=0;
   for(let i=31;i>=0;i--){const v=(1+a*i)%p;n=(n<<1)|Number(!squares[v]);z=(z<<1)|Number(v===0);}
   for(let i=0;i<p;i++){neg[a*p+i]=n;zero[a*p+i]=z;
    const v=(1+a*(i+32))%p;n=(n>>>1)|(Number(!squares[v])<<31);z=(z>>>1)|(Number(v===0)<<31);}
  }return{p,neg,zero};
 });
}
function run(p,q,lo,hi,limit,all){
 const blocks=Math.ceil(limit/32),stats={first:lo,last:hi,limit,models:0,tested:0,survivors:0,squareIncidences:0,multiplicities:{},triples:[],controls:[]};
 walker(p,q,hi,(a,b,A,B,C)=>{if(C<=lo)return;
  const cycles=[];for(const t of all){const l=t.p,ia=A%l*l,ib=B%l*l,ic=C%l*l,cycle=new Uint32Array(l);let allPass=true;
   for(let j=0;j<l;j++){const r=(32*j+1)%l;cycle[j]=~(t.neg[ia+r]^t.neg[ib+r]^t.neg[ic+r])|t.zero[ia+r]|t.zero[ib+r]|t.zero[ic+r];if(cycle[j]!==4294967295)allPass=false;}
   if(!allPass)cycles.push(cycle);
  }
  const aB=BigInt(A),bB=BigInt(B),cB=BigInt(C),hits=[];
  for(let k=0;k<blocks;k++){let mask=4294967295;
   for(let j=0;j<cycles.length&&mask;j++){const u=cycles[j];mask&=u[k%u.length];}
   while(mask){const off=31-Math.clz32(mask&-mask),x=32*k+off+1;mask&=mask-1;if(x>limit)continue;stats.survivors++;
    const X=BigInt(x),r=(1n+aB*X)*(1n+bB*X)*(1n+cB*X),y=isqrt(r);if(y*y===r)hits.push([x,String(y)]);
   }
  }
  stats.models++;stats.tested+=limit;stats.squareIncidences+=hits.length;stats.multiplicities[hits.length]=(stats.multiplicities[hits.length]||0)+1;
  if(hits.length>=1)stats.triples.push({a,b,coefficients:[A,B,C],marks:hits});
  
 });
 return stats;
}
function makeSeedPools(p,q,cmax){
 const spf=new Uint32Array(cmax+1);for(let p=2;p*p<=cmax;p++)if(!spf[p])for(let n=p*p;n<=cmax;n+=p)if(!spf[n])spf[n]=p;
 const groups=new Map();let total=0;
 walker(p,q,cmax,(a,b,A,B,C)=>{
 const u=a/gcd(a,q-p),v=b/gcd(b,q),t=A/a,z=(b-a)/gcd(b-a,p),fs=new Set;
 for(let n of [u,v,t,z])while(n>1){const p=spf[n]||n;if(fs.has(p))fs.delete(p);else fs.add(p);n/=p;}
 let d=1n;for(const p of fs)d*=BigInt(p);const key=String(d);let g=groups.get(key);if(!g){g=[];groups.set(key,g);}g.push([a,b,A,B,C]);total++;
 });
 const sizes={};let populated=0,second=0;for(const g of groups.values()){sizes[g.length]=(sizes[g.length]||0)+1;if(g.length>1){populated++;second+=g.length;}}
 return{groups,total,sizes,populated,second};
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

function twistCurve(pn,qn,d,rows,allowHalves,rad,extraMarked=[]){
 const D=BigInt(d),p=BigInt(pn),q=BigInt(qn),roots=[0n,D*p,D*q],op=jacobian(roots),reps=rows.filter(row=>row[2]+row[3]<row[4]),g=[],genSeen=new Set(),pool=new Map(),seedOrigins=[];
 if(2*reps.length!==rows.length)throw Error('torsion pairs');
 function putPoint(P){if(!P)return;const [n,y,z]=P;for(let t=-1;t<3;t++){const x=t<0?[n,z*z]:op.shift([n,z*z],t);if(!x||x[0]<=2n*D*q*x[1])continue;const[a,b]=rat(x[0],D*x[1]);if(q*(q-p)*b*b>=p*a)continue;pool.set(String([a,b]),[String(a),String(b)]);}}
 function canonical(P){if(!P)return null;const [n,y,z]=P;let xs=[rat(n,z*z)];for(let t=0;t<3;t++){const u=op.shift(xs[0],t);if(u)xs.push(rat(...u));}const key=xs.map(r=>String(r)).sort()[0];return key;}
 function storeGen(P){const k=canonical(P);if(!k||genSeen.has(k))return false;g.push(P);genSeen.add(k);return true;}
 for(const [a,b,A,B,C]of reps){
  const x=rat(D*p*BigInt(b),BigInt(b-a)),z=isqrt(x[1]),y2=roots.reduce((v,e)=>v*(x[0]-e*x[1]),1n),y=isqrt(y2);
  if(z*z!==x[1]||y*y!==y2)throw Error('twist origin');
  storeGen([x[0],y,z]);
 }
 for(const [a,b,A,B,C]of rows)seedOrigins.push([A,B,C,p*BigInt(b),BigInt(b-a)]);
 for(const [a,b,A,B,C,x]of extraMarked){const [n,d]=rat(D*p*BigInt(b)*(1n+BigInt(A)*BigInt(x)),BigInt(b-a)),z=isqrt(d),y2=roots.reduce((v,e)=>v*(n-e*d),1n),y=isqrt(y2);if(z*z!==d||y*y!==y2)throw Error('marked seed');storeGen([n,y,z]);}
 const originals=g.length;
 function half(P){if(!P)return null;const[x,y,z]=P,d=z*z,S=roots.map(e=>x-e*d);if(S.some(v=>v<0n))return null;const r=S.map(isqrt);if(r.some((v,i)=>v*v!==S[i]))return null;
  if(r[0]*r[1]*r[2]!==-y)r[0]=-r[0];const t=r[0]*r[1]+r[1]*r[2]+r[0]*r[2],X=x+t,Y=-y-(r[0]+r[1]+r[2])*t,G=gcd(X,d),u=isqrt(G);
  if(u*u!==G||Y%(u*G))throw Error('half reduction');const H=[X/G,Y/(u*G),z/u],v=op.add(H,H);
  if(!v||v[0]!==x||v[1]!==y||v[2]!==z)throw Error('halving check');return H;
 }
 if(allowHalves){const input=[];for(let i=0;i<originals;i++){input.push(g[i]);for(let j=0;j<i;j++)input.push(op.add(g[i],g[j]),op.add(g[i],[g[j][0],-g[j][1],g[j][2]]));}
  for(const P of input)if(P)for(let t=-1;t<3;t++){const u=t<0?P:op.add(P,[roots[t],0n,1n]);const H=half(u);if(H)storeGen(H);}
 }
 const powers=g.map(P=>{const z=[null];for(let i=1;i<=rad;i++)z.push(op.add(z.at(-1),P));return z;});let words=0;
 function walk(i,left,P){if(P)putPoint(P);for(let j=i;j<g.length;j++)for(let k=1;k<=left;k++)for(const sign of P?[1,-1]:[1]){words++;const v=powers[j][k];if(v)walk(j+1,left-k,op.add(P,sign===1?v:[v[0],-v[1],v[2]]));}}
 walk(0,rad,null);
 const eligible=[...pool.values()],charts=checkCharts({roots:[String(p),String(q)],eligible}),seedHits=[];
 for(const[A,B,C,s,e]of seedOrigins){const o=rat(s,e),marks=[];
  for(const [hn,hd]of eligible){const n=BigInt(hn),d=BigInt(hd),top=n*o[1]-d*o[0],bot=d*o[0]*BigInt(A);if(top<=0n||top%bot)continue;const x=top/bot,rad=[A,B,C].reduce((v,k)=>v*(1n+BigInt(k)*x),1n),y=isqrt(rad);if(y*y!==rad)throw Error('common twist normalization');marks.push([String(x),String(y)]);}
  if(marks.length)seedHits.push({abc:[A,B,C],marks});
 }
 return{D:d,origins:rows.length,originals,basisPool:g.length,radius:rad,words,eligible:eligible.length,compatible:charts.compatible,five:charts.five,seedHits};
}
function censusGroup({p,q,native,extra},max) {
 const {groups,total,sizes}=makeSeedPools(p,q,max);
 const result={p,q,max,native,total,sizes,alternates:0,words:0,eligible:0,addedHalfGenerators:0,pairs:0,triples:0,quadruples:0,quintuples:0,models:[]};
 for(const [d,rows] of groups) {
  if(d===native) continue;
  const n=rows.length;
  const radius=n===2?16:n===4?14:n<=10?10:n<=18?7:4;
  const w=twistCurve(p,q,d,rows,true,radius,extra[d]||[]);
  result.alternates++; result.words+=w.words; result.eligible+=w.eligible; result.addedHalfGenerators+=w.basisPool-w.originals;
  result.pairs+=w.compatible[2];result.triples+=w.compatible[3];result.quadruples+=w.compatible[4];result.quintuples+=w.compatible[5];
  if(w.five.length)result.models.push(...w.five);
 }
 return result;
}

export { tables, run, censusGroup };
