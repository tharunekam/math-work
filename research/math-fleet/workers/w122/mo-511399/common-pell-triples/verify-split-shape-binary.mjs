function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }


function gcdNum(a,b){while(b)[a,b]=[b,a%b];return a;}
function fibPrimes(){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 return ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;return {p,qr};});
}



function squareHeightShapes(limit) {
 const small=new Uint32Array(limit+2);
 for(let p=2;p<=limit+1;p++)if(!small[p])for(let q=p;q<=limit+1;q+=p)if(!small[q])small[q]=p;
 const rows=[],stats={heights:0,denominators:0,divisors:0,candidates:0};
 function factor(n){const f=new Map;while(n>1){const p=small[n];let e=0;do{n/=p;e++;}while(n%p===0);f.set(p,e);}return f;}
 function divisors(f){let out=[1];for(const [p,e] of f){const size=out.length;let m=1;for(let i=0;i<e;i++){m*=p;for(let i=0;i<size;i++)out.push(m*out[i]);}}return out;}
 for(let s=2;s<=limit;s++){const h=s*s-1,fs=factor(s),fv=new Map,fh=factor(s-1);for(const [p,e] of factor(s+1))fh.set(p,e+(fh.get(p)??0));for(const [p,e] of fh)if(e>=2)fv.set(p,Math.floor(e/2));
   for(const [p,e] of fs)fs.set(p,2*e);fs.set(2,(fs.get(2)??0)+2);
   const ds=divisors(fs);stats.heights++;
   for(const v of divisors(fv)){stats.denominators++;
     for(const d of ds){stats.divisors++;const u=Math.floor(Math.sqrt(d+v*v));if(u*u!==d+v*v||gcdNum(u,v)!==1)continue;
       const m=d/((u-v)%2?1:4);if((h+1)%m)continue;
       stats.candidates++;const b=BigInt(d)*BigInt(h/(v*v)),z2=1n+b*BigInt(h);
       if(!square(z2))continue;rows.push({s,u,v,h,B:String(b),z:String(isqrt(z2))});}
   }
 }
 return{limit,stats,rows};
}

function splitHeightShapes(limit) {
 const small=new Uint32Array(limit+2);
 for(let p=2;p<=limit+1;p++)if(!small[p])for(let q=p;q<=limit+1;q+=p)if(!small[q])small[q]=p;
 const out={limit,parameterPairs:0,integralCoefficient:0,rows:[]};
 for(let h=1;h<=limit;h++){
    let n=h+1,ds=[1];while(n>1){const p=small[n],size=ds.length;let m=1;do{m*=p;n/=p;for(let i=0;i<size;i++)ds.push(m*ds[i]);}while(n%p===0);}
    for(const r of ds){const s=(h+1)/r;if(r>=s)continue;out.parameterPairs++;
      const den=(s-r)**2,num=4*h*(h+1);if(num%den)continue;out.integralCoefficient++;const B=BigInt(num/den),H=BigInt(h);if(!square(1n+B*H))continue;
      const g=gcdNum(s+r,s-r),u=(s+r)/g,v=(s-r)/g;
      if(h%(v*v)||(h+1)%((u*u-v*v)/((u-v)%2?1:4)))throw Error('integrality');
      out.rows.push({h,r,s,u,v,B:String(B),z:String(isqrt(1n+B*H)),class:B===4n*(H+1n)?'Fibonacci':'other'});
    }
 }
 return out;
}


function binarySeeds(B,epsA,epsB){
 if(epsA**2n-B*epsB**2n!==1n)throw Error('unit');
 let n=B-1n,ds=[1n];for(let p=2n;p*p<=n;p++)if(n%p===0n){while(n%p===0n)n/=p;ds=ds.concat(ds.map(d=>d*p));}if(n>1n)ds=ds.concat(ds.map(d=>d*n));
 const seeds=[];
 for(const d of ds){const max=isqrt((B-1n)*(epsA+1n)/(2n*B*d));for(let p=1n;p<=max;p++){
   const q2=B*p*p-(B-1n)/d;if(q2<0n||!square(q2))continue;const q=isqrt(q2);
   seeds.push([Number(d),Number(p),Number(q)]);
 }}
 return seeds;
}


function exceptionalCharts(limit) {
 const [u,v,h]=[13n,8n,2624n],B=4305n,N=2n*h+1n,delta=u*u-v*v,models=[];
 function add(p,q,j){const w=(h+1n)*p*q/delta-N;if(w<=0n||w%h)return;
  const S=(p+q)/2n,C=(S*S-delta)/(v*v),a=(h+1n)*p*p/delta-1n,b=(h+1n)*q*q/delta-1n,m=[h,a,b,w/h];
  if(C<=B||m.some(x=>x<=0n)||new Set(m.map(String)).size!==4)return;
  if(!m.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('known input');
  models.push({abc:['1',String(B),String(C)],marks:m.map(String),src:[13,8,2624,j],par:[13,8,2624,j]});
 }
 for(let p=u-v,q=(4n*h+1n)*(u-v)-2n*v,j=0;j<=limit;j++,[p,q]=[q,2n*N*q-p])add(p,q,j);
 for(let p=u+v,q=u-v,j=-1;j>=-limit;j--,[p,q]=[2n*N*p-q,p])add(p,q,j);
 return models;
}
function binaryWindow(charts,cap){
 const seeds=binarySeeds(4305n,5249n,80n),primes=fibPrimes(),sieves=seeds.map(([d,p0,q0])=>primes.map(({p,qr})=>{
    const x=[];let a=p0%p,b=q0%p;do{x.push((d*a*a-1+p)%p);[a,b]=[(5249*a+80*b)%p,(344400*a+5249*b)%p];}while(a!==p0%p||b!==q0%p);
    return{p,qr,x};
 }));
 const out={models:charts.length,cap,seeds,positions:0,highestPrime:0,known:0,rows:[],extras:[]};
 for(const row of charts){
   const C=BigInt(row.abc[2]),j=row.src[3],old=new Set(['0',...row.marks]),known=[];
   for(let g=0;g<seeds.length;g++){const[d,p0,q0]=seeds[g],st=new Int32Array(2*cap+1);for(let i=0;i<st.length;i++)st[i]=i;
    let left=st.length,last=0;out.positions+=st.length;
    for(const {p,qr,x} of sieves[g]){
      const c=Number(C%BigInt(p)),l=x.length,oks=Uint8Array.from(x,b=>qr[(1+c*b)%p]);
      if(oks.every(Boolean))continue;
      let n=0;const offset=(l-cap%l)%l;for(let k=0;k<left;k++){const u=st[k];if(oks[(u+offset)%l])st[n++]=u;}left=n;last=p;
      if(left<=6&&st.subarray(0,left).every(t=>Math.abs(t-cap)<=2*Math.abs(j)+4))break;
    }
    out.highestPrime=Math.max(out.highestPrime,last);
    const wanted=new Set(Array.from(st.subarray(0,left),t=>t-cap)),K=wanted.size?Math.max(...[...wanted].map(Math.abs)):0;
    if(K>2000)throw Error('reconstruct via further good primes');
    for(const dir of [-1,1]){let a=BigInt(p0),b=BigInt(q0);for(let k=0;k<=K;k++){
        if((dir===1||k)&&wanted.has(dir*k)){const x=BigInt(d)*a*a-1n;
         if(square(1n+C*x)){if(!square((1n+x)*(1n+4305n*x)*(1n+C*x)))throw Error('original input');
           if(!old.has(String(x)))out.extras.push([j,g,dir*k,String(x)]);else{known.push([g,dir*k]);out.known++;}}
        }[a,b]=[5249n*a+BigInt(dir)*80n*b,BigInt(dir)*344400n*a+5249n*b];}
    }
   }
   out.rows.push({j,coefficientDigits:row.abc[2].length,known});
 }
 return out;
}

function shapeGroup(row,radius,half) {
 const [U,V,Ht,jj]=row.par,[u,v,h]=[U,V,Ht].map(BigInt),j=Number(jj),N=2n*h+1n,delta=u*u-v*v;
 const A=1n,E=BigInt(row.abc[1]),C=BigInt(row.abc[2]),D=E*C,B=E+C+D,F=1n+E+C;
 let pp=u-v,qq=(4n*h+1n)*pp-2n*v;for(let k=0;k<Math.abs(j);k++)[pp,qq]=j<0?[2n*N*pp-qq,pp]:[qq,2n*N*qq-pp];
 const X=(h+1n)*pp*pp/delta-1n,VV=(h+1n)*qq*qq/delta-1n,R=(C-E-1n)/E;
 const yy=x=>isqrt((1n+x)*(1n+E*x)*(1n+C*x)),raw=[0n,h,X,VV,R],Spts=raw.map(x=>[x,yy(x)]);
 if(Spts.some(([x,y])=>y*y!==(1n+x)*(1n+E*x)*(1n+C*x)))throw Error('marked source');
 let scale=1n,extra,twice;const chosen=half==='adjacent'?2:1,H0=Spts[chosen][0],yH=Spts[chosen][1];
 if(half){
   const roots=[1n,E,C].map(c=>isqrt(1n+c*H0));if(roots.some((s,i)=>s*s!==1n+[1n,E,C][i]*H0))throw Error('fixed half does not exist');
   scale=H0*roots.reduce((a,b)=>a/gcd(a,b)*b,1n);const slope=(yH-1n)*(scale/H0),GX=slope*slope-scale*scale*(B+D*H0),GY=-D*scale**3n-slope*GX;
   const r=[1n,E,C].map((k,i)=>(k*scale-slope)/roots[i]);if(r.some((q,i)=>q*roots[i]!==[1n,E,C][i]*scale-slope))throw Error('radical division');
   if(r.reduce((a,b)=>a*b,1n)!==-GY)r[0]=-r[0];if(r.reduce((a,b)=>a*b,1n)!==-GY)throw Error('radical sign');
   const[a,b,c]=r,t=a*b+a*c+b*c,XL=GX+t,YL=-GY-(a+b+c)*t;
   extra=[9n*XL+3n*B*scale**2n,27n*YL];twice=[9n*GX+3n*B*scale**2n,27n*GY];
 }
 const coeff=scale**4n*27n*(3n*D*F-B*B),cc=scale**6n*27n*(2n*B**3n-9n*B*D*F+27n*D*D);
 const points=Spts.slice(0,3).map(([x,y])=>[scale**2n*(9n*D*x+3n*B),scale**3n*27n*D*y]);if(extra)points[chosen]=extra;
 if(points.some(([x,y])=>y*y!==x*x*x+coeff*x+cc))throw Error('point verification');
 if(extra){const[x,y]=extra,[gx,gy]=twice,num=3n*x*x+coeff,den=2n*y;if(num*num!==den*den*(gx+2n*x)||num*(x-gx)!==den*(gy+y))throw Error('wrong rational half');}
 const seen=new Set(row.marks.map(BigInt));seen.add(0n);const hits=[];let words=0,tests=0,infinities=0;
  function add(J, point, sign) {
    const [x,y0]=point,y=sign*y0;
    if(!J)return[x,y,1n];
    const [X,Y,Z]=J,Z2=Z*Z,H=x*Z2-X,R=y*Z*Z2-Y;
    if(H===0n){
      if(R!==0n||Y===0n)return null;
      const yy=Y*Y,S=4n*X*yy,M=3n*X*X+coeff*Z2*Z2,X3=M*M-2n*S;
      return[X3,M*(S-X3)-8n*yy*yy,2n*Y*Z];
    }
    const HH=H*H,HHH=HH*H,V=X*HH,X3=R*R-HHH-2n*V;
    return[X3,R*(V-X3)-Y*HHH,Z*H];
  }
  function record(n,d,word,tr){tests++;if(!d||!n||(n<0n)!==(d<0n)||n%d!==0n)return;const x=n/d;if(seen.has(x))return;
    if(yy(x)**2n!==(1n+x)*(1n+E*x)*(1n+C*x))throw Error('group validation');seen.add(x);hits.push([String(x),word,tr]);}
  function visit(J,word,last,priorSign) {
    if(word.length){
      words++;
      if(J){
        const Z2=J[2]*J[2],n=J[0]-3n*B*scale**2n*Z2,d=9n*D*scale**2n*Z2;
        record(n,d,word,0);
        for(const [U,V,W,label] of [[A,E,C,1],[E,A,C,2],[C,A,E,3]])
          record((U-V-W)*d-V*W*n,V*W*(d+U*n),word,label);
      }else infinities++;
    }
    if(word.length===radius)return;
    for(let i=last;i<points.length;i++){
      const signs=word.length===0?[1n]:i===last?[priorSign]:[1n,-1n];
      for(const s of signs)visit(add(J,points[i],s),[...word,Number(s)*(i+1)],i,s);
    }
  }
  visit(null,[],0,1n);return {src:row.src,radius,half,words,tests,infinities,hits};
}
function groupSum(rows,radius,half){const stats={models:0,words:0,tests:0,infinities:0},hits=[];for(const r of rows){const s=shapeGroup(r,radius,half);stats.models++;for(const k of ['words','tests','infinities'])stats[k]+=s[k];if(s.hits.length)hits.push(s);}return{stats,hits};}

function completeGap(limit){
 const ps=fibPrimes().slice(0,32),out={limit,congruenceRows:0,positions:0,survived:0,rows:[]};
 for(let d=1;d<=limit;d++){
  const D=d*d,M=D/(d%2?1:4),ncap=Math.max(4*(d+1),Math.ceil(D*(3*D+16)/3)),cap=Math.floor((ncap-d)/2);
  const sieve=ps.filter(({p})=>d%p).map(({p,qr})=>{const ok=new Uint8Array(p),w=new Int32Array(p),step=M%p;
   for(let r=0;r<p;r++){const h=(r*((r+d)%p)+p-1)%p;ok[r]=qr[(D%p+4*h*h%p*(h+1))%p];}
   for(let r=0;r<p;r++){let a=r;for(let t=0;t<32;t++){if(ok[a])w[r]|=1<<t;a+=step;if(a>=p)a-=p;}}
   return{p,w,step:32*step%p};
  });
  for(let r0=1;r0<=M;r0++){
   const h0=((r0*r0%M+r0*d)%M+M-1)%M;if(h0*(h0+1)%M)continue;
   const count=Math.floor((cap-r0)/M)+1;if(count<=0)continue;out.congruenceRows++;out.positions+=count;
   const starts=Int32Array.from(sieve,({p})=>r0%p);
   for(let k=0;k<Math.ceil(count/32);k++){let bits=-1;for(let i=0;i<sieve.length&&bits;i++){const q=sieve[i];bits&=q.w[(starts[i]+k*q.step)%q.p];}
    while(bits){const bit=bits&-bits;bits^=bit;const idx=k*32+31-Math.clz32(bit);if(idx>=count)continue;
     out.survived++;const r=BigInt(r0+M*idx),s=r+BigInt(d),h=r*s-1n,B=4n*h*(h+1n)/BigInt(D);
     if(B*BigInt(D)!==4n*h*(h+1n))throw Error('sieve congruence');
     if(!square(1n+B*h))continue;const g=gcd(s+r,s-r),u=(s+r)/g,v=(s-r)/g;
     if(h%(v*v)||(h+1n)%((u*u-v*v)/((u-v)%2n?1n:4n)))throw Error('shape reconstruction');
     out.rows.push({r:String(r),s:String(s),d,h:String(h),u:String(u),v:String(v),B:String(B),z:String(isqrt(1n+B*h)),class:B===4n*(h+1n)?'Fibonacci':'other'});
    }}
  }
 }
 return out;
}
function traceGapChecks(){
 const H=2624n,B=4305n,M=1377280n;
 let nTests=0;const traces=[];
 function advance(x,y,n,A,B,C,D){for(let i=0;i<Math.abs(n);i++){
   const s=BigInt(Math.sign(n));[x,y]=[A*x+s*B*y,s*C*x+D*y];
 }return[x,y];}
 for(const [p0,q0] of [[1n,1n],[25n,1639n]])for(const s of [-1n,1n]){
  const e=[];for(const n of [-1,0,1]){const [t,z]=advance(13n,-8n,n,5249n,5250n,5248n,5249n);e.push(String(H*t*p0+s*40n*z*q0));}
  traces.push({p:Number(p0),sign:Number(s),values:e});
  for(let n=-12;n<=12;n++)for(let k=-12;k<=12;k++){
   const [t,z]=advance(13n,-8n,n,5249n,5250n,5248n,5249n),[p,q]=advance(p0,q0,k,5249n,80n,344400n,5249n);
   const E=H*t*p+s*40n*z*q,G=-s*40n*B*z*q-H*t*p,lambda=s<0n?n-k:n+k;
   const [t0,z0]=advance(13n,-8n,lambda,5249n,5250n,5248n,5249n);
   const lhs=(H*(B-1n))**2n*(64n+(t*t-105n)*(p*p-1n));
   if(E!==H*t0*p0+s*40n*z0*q0||lhs!==G*G+B*(M*M-E*E))throw Error('trace gap');
   nTests++;
  }
 }
 return{nTests,traces};
}

function fixedFactorControls(){
 let tests=0;
 for(let L=2n;L<=40n;L++){const U=[1n,2n*L],T=[1n,L];for(let i=2;i<=45;i++){U.push(2n*L*U.at(-1)-U.at(-2));T.push(2n*L*T.at(-1)-T.at(-2));}
 for(let m=1;m<=20;m++){const a=U[m-1],b=m===1?0n:U[m-2];
  if(U[2*m]+1n!==2n*T[m]*U[m]||U[2*m-1]+1n!==(U[m]+a)*(a-b)||(L+1n)*(a-b)**2n-(L-1n)*(a+b)**2n!==2n||gcd(U[m]+a,a-b)!==1n)throw Error('Chebyshev factors');
  if(m%2){const z=2n*L*L-1n;let u=1n,v=2n*z;for(let k=0;k<(m-1)/2;k++)[u,v]=[v,2n*z*v-u];if(U[m]!==2n*L*u||gcd(T[m],U[m])!==L)throw Error('Lucas factors');}
  tests++;
 }}return tests;
}
const receipt={fixedSquare:squareHeightShapes(1000000),adjacentSquare:splitHeightShapes(10000000),binary:binaryWindow(exceptionalCharts(1024),1000000),gap:completeGap(320),group:[],traces:traceGapChecks()};
for(const row of exceptionalCharts(26))receipt.group.push(shapeGroup(row,6,'adjacent'));
if(receipt.group.length!==1||receipt.group[0].hits.length||receipt.binary.extras.length||receipt.gap.rows.filter(r=>r.class==='other').length!==1)throw Error('unexpected exceptional shape');
receipt.fixedFactorControls=fixedFactorControls();console.log(JSON.stringify(receipt,null,2));
