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




function fastGap(limit){
 const primes=fibPrimes().slice(0,26);
 const out={limit,classes:0,short:0,long:0,filtered:0,exact:0,rows:[]};
 const mod=(x,m)=>(x%m+m)%m;
 function inv(a,m){let x=1,y=0,b=m;while(b){const k=Math.floor(a/b);[a,b]=[b,a-k*b];[x,y]=[y,x-k*y];}if(a!==1)throw Error('noncoprime');return mod(x,m);}
 function localClasses(d){
  let n=d,parts=[];
  for(let p=2;p<=n;p++)if(n%p===0){let t=0;while(n%p===0){n/=p;t++;}
   const e=2*t-(p===2?2:0);if(e<=0)continue;
   const complete=p**e,zero=p**(e/2);let roots=p===2?[1]:[1,p-1],m=p;
   for(let k=1;k<e;k++){const next=[];if(p===2){for(const r of roots)for(const s of [r,r+m])if((s*(s+d)-1)%(m*p)===0)next.push(s);}
     else{for(const r of roots){const z=(r*(r+d)-1)/m,tail=mod(-mod(z,p)*inv(mod(2*r+d,p),p),p);next.push(r+m*tail);}}
     roots=next;m*=p;}
   parts.push([[0,zero],...roots.map(r=>[r,complete])]);
  }
  let list=[[0,1]];for(const choices of parts){const next=[];for(const [r,l] of list)for(const [s,m] of choices){
    const v=mod(mod(s-r,m)*inv(l%m,m),m);next.push([r+l*v,l*m]);
  }list=next;}return list;
 }
 for(let d=1;d<=limit;d++){
   const D=d*d,A=D*(3*D+16),beta=3*D+8,cut=32*(D+1),maxK=Math.floor((3*D+16)/64),ShortCap=Math.floor((cut-d)/2);
   if(!Number.isSafeInteger(A)||!Number.isSafeInteger(D*D))throw Error('range');
   const masks=primes.map(({p,qr})=>{const a=new Uint8Array(p);for(let r=0;r<p;r++){const h=mod(r*(r+d)-1,p);a[r]=qr[(D%p+4*h*h%p*(h+1))%p];}return[p,a];});
   function test(r,kind){out[kind]++;for(const[p,a]of masks)if(!a[r%p])return;out.filtered++;
     const R=BigInt(r),S=R+BigInt(d),h=R*S-1n,num=4n*h*(h+1n);
     if(num%BigInt(D))throw Error('wrong congruence class');const B=num/BigInt(D);out.exact++;if(!square(1n+B*h))return;
     const g=gcd(S+R,S-R);out.rows.push({r:String(R),s:String(S),d,h:String(h),u:String((S+R)/g),v:String((S-R)/g),B:String(B),z:String(isqrt(1n+B*h)),class:B===4n*(h+1n)?'Fibonacci':'other'});
   }
   for(const [r0,L] of localClasses(d)){
    out.classes++;
    for(let r=r0||L;r<=ShortCap;r+=L)test(r,'short');
    const m=gcdNum(8*d,2*L),t=(2*r0+d)%m,k0=mod(-t*mod(2*t*t-beta,m),m);
    for(let k=k0||m;k<=maxK;k+=m){
       const n0=Math.floor(A/(4*k));for(const n of [n0,n0+1]){if(n<=cut||(n-d)%2)continue;
        const r=(n-d)/2;if(r%L!==r0)continue;test(r,'long');}
    }
   }
 }
 return out;
}


function minUnit(K){
 const k=Math.floor(Math.sqrt(K));if(k*k===K)return null;
 if(K<17){for(let y=1;y<10000;y++){const x=Math.floor(Math.sqrt(4+K*y*y));if(x*x===4+K*y*y)return [BigInt(x),BigInt(y)];}throw Error('small unit');}
 const KK=BigInt(K);let M=0,D=1,A=k,p0=0n,p1=1n,q0=1n,q1=0n,best=null;
 while(true){const P=BigInt(A)*p1+p0,Q=BigInt(A)*q1+q0;
   if(best&&Q>=best[1])break;
   const f=P*P-KK*Q*Q;if(f===4n)best=[P,Q];if(f===1n&&(!best||2n*Q<best[1]))best=[2n*P,2n*Q];
   [p0,p1]=[p1,P];[q0,q1]=[q1,Q];M=D*A-M;D=(K-M*M)/D;A=Math.floor((k+M)/D);
 }
 if(best[0]**2n-KK*best[1]**2n!==4n)throw Error('fundamental norm');
 return best;
}
function splitPellSearch(gMax,aMax,digits,lo=2,hi=gMax*gMax+aMax){
 const ps=fibPrimes().slice(0,30),bound=10n**BigInt(digits);
 const out={gMax,aMax,digits,lo,hi,fields:0,pairs:0,units:0,parameterTests:0,coprime:0,survivors:0,rows:[]};
 for(let K=lo;K<=hi;K++){
   const eligible=[];for(let g=1;g<=gMax;g++){const a=K-g*g;if(a<1||a>aMax||Number.isInteger(Math.sqrt(a)))continue;eligible.push({a,g});}
   if(!eligible.length)continue;
   const unit=minUnit(K);if(!unit)continue;out.fields++;out.pairs+=eligible.length;
   const[x1,y1]=unit,mods=ps.map(({p})=>Number(BigInt(p))),shifts=eligible.map(({a,g})=>ps.map(({p,qr})=>{
     const ok=new Uint8Array(p);for(let y=0;y<p;y++){const t=(a*y*y+2)%p;ok[y]=qr[((a*t*t+16*g*g-4*a)%p+p)%p];}return ok;
   }));
   const residues=new Int32Array(ps.length);
   for(let i=1,x=x1,y=y1,oldX=2n,oldY=0n;y<=bound;i++,[oldX,x]=[x,x1*x-oldX],[oldY,y]=[y,x1*y-oldY]){
     out.units++;for(let q=0;q<ps.length;q++)residues[q]=Number(y%BigInt(mods[q]));
     for(let j=0;j<eligible.length;j++){const {g,a}=eligible[j],G=BigInt(g),A=BigInt(a);out.parameterTests++;
       const m=Number(x%(4n*G));if(m%g)continue;const xt=m/g,yt=Number(y%4n);
       if((xt-yt)%2||(A*BigInt(yt*yt))%4n||((xt-yt)%4===0&&(xt+yt)%4===0))continue;
       if(x<=G*y)throw Error('not positive');out.coprime++;
       const sieve=shifts[j];let ok=true;for(let q=0;q<sieve.length;q++){if(!sieve[q][residues[q]]){ok=false;break;}}if(!ok)continue;
       out.survivors++;const R=(x/G-y)/2n,S=R+y;
       if(gcd(R,S)!==1n)throw Error('primitive pair');const h=A*y*y/4n,B=A*R*S;if(h!==G*G*R*S-1n)throw Error('wrong parameter');
       const z2=1n+B*h;if(!square(z2))continue;
       const r=G*R,s=G*S,dv=gcd(s+r,s-r),u=(s+r)/dv,v=(s-r)/dv;
       out.rows.push({g,a,K,i,r:String(r),s:String(s),h:String(h),u:String(u),v:String(v),B:String(B),z:String(isqrt(z2))});
     }
   }
 }
 return out;
}

function searchSplitCoefficients(K,cap){
 const ps=fibPrimes().slice(0,31),L=ps.map(({p,qr})=>Array.from({length:p},(_,r)=>{const words=new Int32Array(p);let y=1;for(let t=0;t<32*p;t++){y+=r;if(y>=p)y-=p;if(qr[y])words[t>>5]|=1<<(t%32);}return words;}));
 const vals=[],pool=new Set,out={K,cap,binaryInputs:0,positions:0,positiveControls:0,passed:0,extraEdges:0,coefficients:0,counts:{},three:[]};
 for(let i=0;i<2;i++)for(const sign of [-1,1]){
   let p=[1n,25n][i],q=[1n,1639n][i];for(let k=0;k<=K;k++){
    if((k||sign===1)&&p>1n){const x=p*p-1n;if(q*q!==1n+4305n*x)throw Error('Pell control');if(pool.has(x))throw Error('duplicate input');pool.add(x);vals.push({i,k:sign*k,x});}
    [p,q]=[5249n*p+BigInt(sign)*80n*q,BigInt(sign)*344400n*p+5249n*q];
   }
 }
 const records=new Map;for(const v of vals){
   const x=v.x,ms=ps.map(({p},i)=>L[i][Number(x%BigInt(p))]);out.binaryInputs++;out.positions+=cap;
   for(let k=0;k<Math.ceil(cap/32);k++){let b=-1;for(let i=0;i<ps.length&&b;i++)b&=ms[i][k%ps[i].p];
    while(b){let bit=b&-b;b^=bit;const c=32*k+32-Math.clz32(bit);if(c>cap)continue;out.passed++;
    if(c===1||c===4305){out.positiveControls++;continue;}if(!square(1n+BigInt(c)*x))continue;
    out.extraEdges++;if(!records.has(c))records.set(c,[]);records.get(c).push([v.i,v.k]);
   }}
 }for(const[c,m]of records){out.coefficients++;out.counts[m.length]=(out.counts[m.length]??0)+1;if(m.length>=3)out.three.push({c,m});}
 return out;
}

const gaps=fastGap(2800),pell=splitPellSearch(60,2500,750),coefficients=searchSplitCoefficients(256,262144);
if(gaps.rows.filter(r=>r.class==='other').length!==1||pell.rows.length!==1||coefficients.three.length)throw Error('unexpected new output');
console.log(JSON.stringify({gaps,pell,coefficients},null,2));
