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
function fibPrimes(){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 return ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;return {p,qr};});
}
const projectWideKernel=(()=>{function modpowBig(a,n,p){let r=1n;while(n){if(n%2n)r=r*a%p;a=a*a%p;n/=2n;}return r;}
function tonelliBig(a,p){if(!a)return 0n;if(modpowBig(a,(p-1n)/2n,p)!==1n)return null;if(p%4n===3n)return modpowBig(a,(p+1n)/4n,p);let s=0,q=p-1n;while(q%2n===0n){s++;q/=2n;}let b=2n;while(modpowBig(b,(p-1n)/2n,p)===1n)b++;let c=modpowBig(b,q,p),x=modpowBig(a,(q+1n)/2n,p),t=modpowBig(a,q,p);while(t!==1n){let v=t,i=0;while(v!==1n){v=v*v%p;i++;if(i>=s)throw Error('invalid local order')}let z=modpowBig(c,1n<<BigInt(s-i-1),p);x=x*z%p;c=z*z%p;t=t*c%p;s=i;}return x;}
function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function modBig(x,m){const r=x%m;return r<0n?r+m:r;}
function invBig(x,m){let k=m,p=1n,q=0n;while(k){const h=x/k;[x,k]=[k,x-h*k];[p,q]=[q,p-h*q];}if(x!==1n)throw Error("no inverse");return modBig(p,m);}
function rootPrime(n,p){if(p===2)return n%2;if(!n)return 0;if(power(n,(p-1)/2,p)!==1)return null;if(p%4===3)return power(n,(p+1)/4,p);let b=2;while(power(b,(p-1)/2,p)===1)b++;let t=p-1,s=0;while(t%2===0){t/=2;s++;}let x=power(n,(t+1)/2,p),v=power(n,t,p),c=power(b,t,p);
 while(v!==1){let z=v,i=0;while(z!==1){z=z*z%p;i++;}if(i>=s)throw Error("prime square");const w=power(c,2**(s-i-1),p);x=x*w%p;c=w*w%p;v=v*c%p;s=i;}return x;}
function exactRoots(D,h){if(h===1)return [0n];let roots=[0n],m=1n;
 for(const [p,e]of factors(h)){const P=BigInt(p),k=2*e;if(D%P===0n)return [];let local;
  if(p===2){local=[1n];let d=2n;for(let j=1;j<k;j++){const r=d*2n,ext=[];for(const x of local)for(const v of [x,x+d])if((v*v-D)%r===0n)ext.push(v);local=ext;d=r;}}
  else{const v=tonelliBig(D%P,P);if(v===null)return [];let x=v,d=P,inv=invBig(2n*x%P,P);
   for(let j=1;j<k;j++){x+=d*modBig(((D-x*x)/d)*inv,P);d*=P;}local=[x,d-x];}
  const n=P**BigInt(k),iv=invBig(m%n,n),out=[];for(const u of roots)for(const v of local)out.push(u+m*modBig((v-u)*iv,n));roots=out;m*=n;if(!roots.length)break;}
 return roots;}
function projectKernel(a0,b0,d,Xmax){
 const a=BigInt(a0),b=BigInt(b0),h=b-a,den=2n*a*b,off=a+b,Hmax=den*Xmax+off,sqMax=Hmax*Hmax,D0=[...factors(a0),...factors(b0)].reduce((u,[p,e])=>e%2?u*BigInt(p):u,1n),ss=gcd(D0,d),D=D0*d/(ss*ss),marks=new Set;
 function add(H){if(H<=off||H>Hmax||(H-off)%den)return;const x=(H-off)/den,P=(1n+a*x)*(1n+b*x);if(P%d===0n&&sqrt(P/d)**2n===P/d)marks.add(x);}
 if(D===1n){const ds=[1n];for(const [p,e]of factors(b0-a0)){const n=ds.length;let t=1n;for(let j=1;j<=2*e;j++){t*=BigInt(p);for(let z=0;z<n;z++)ds.push(ds[z]*t);}}for(const u of ds){const v=h*h/u;if(v<u)continue;if((u+v)%2n===0n)add((u+v)/2n);}return [...marks];}
 const ir=sqrt(D),divs=[1];for(const [p,e] of factors(b0-a0)){const len=divs.length;let t=1;for(let i=1;i<=e;i++){t*=p;for(let j=0;j<len;j++)divs.push(t*divs[j]);}}
 const floor=(x,y)=>{const z=x/y;return x%y!==0n&&(x<0n)!==(y<0n)?z-1n:z;};
 for(const gi of divs){const g=BigInt(gi),h0=(b0-a0)/gi,m=BigInt(h0)**2n;for(const r of exactRoots(D,h0)){let P=-r,Q=m,p0=0n,p1=1n,q0=1n,q1=0n;
  for(;;){const j=floor(P+ir+(Q<0n?1n:0n),Q),p=j*p1+p0,q=j*q1+q0,V=g*q;if(D*V*V>=sqMax)break;const H=g*(m*p+r*q);if(H>off&&H*H-D*V*V===h*h)add(H);[p0,p1]=[p1,p];[q0,q1]=[q1,q];P=j*Q-P;Q=(D-P*P)/Q;}
 }}return [...marks].sort((a,b)=>a<b?-1:1);}
return projectKernel})();function primeFactors(n){const ps=[];for(let p=2;p*p<=n;p+=(p===2?1:2))if(n%p===0){ps.push(p);while(n%p===0)n/=p;}if(n>1)ps.push(n);return ps;}
function coefficientPools(maxX,maxR,exp){const out=[];for(let x=1;x<=maxX;x++){let old=1n,L=4n*BigInt(x)+2n;for(let n=2;;n++){const Q=BigInt(x+1)*L*L,R=Q-1n;if(R>BigInt(maxR))break;const g=gcd(BigInt(x),R),a=Number(BigInt(x)/g),b=Number(R/g),ds=primeFactors(b-a).map(BigInt);const all=[];
 for(const z of projectWideKernel(a,b,1n,g*10n**BigInt(exp))){if(z%g)continue;const c=z/g;let f=1n+BigInt(x)*c,d=1n;for(const p of ds){let i=0;while(f%p===0n){f/=p;i++;}if(i%2)d*=p;}if(!square(f)||(1n+R*c)%d||!square((1n+R*c)/d))throw Error('label check');all.push([String(c),String(d)]);}
 if(!all.some(r=>r[0]==='1')||!all.some(r=>r[0]===String(4n*Q)))throw Error('missing controls');out.push({x,R:String(R),n,all});[old,L]=[L,(4n*BigInt(x)+2n)*L-old];}}return out;}
function makeModels(rows){const out=[];for(const r of rows){const labels=r.all.map(([a,d])=>[BigInt(a),BigInt(d)]).sort((a,b)=>a[0]<b[0]?-1:1);for(let i=0;i<labels.length;i++)for(let j=i+1;j<labels.length;j++){const [a,u]=labels[i],[b,v]=labels[j],g=gcd(u,v),need=u/g*(v/g);for(let k=j+1;k<labels.length;k++)if(labels[k][1]===need)out.push({src:[r.x,r.n],abc:[a,b,labels[k][0]].map(String),marks:[String(r.x),r.R]});}}return out;}
function scanModels(models,cap,normalize){const ps=fibPrimes().slice(0,27),L=ps.map(({p,qr})=>Array.from({length:p},(_,c)=>{let x=1;const a=new Int32Array(p),b=new Int32Array(p);for(let i=0;i<32*p;i++){x+=c;if(x>=p)x-=p;if(!x)b[i>>5]|=1<<(i%32);else if(!qr[x])a[i>>5]|=1<<(i%32);}return[a,b];}));const out={cap,models:0,positions:0,commonGcd:0,three:0,four:0,five:0,six:0,passed:0,smallExtra:0,regularOutside:0,rich:[]};const uniq=new Set;
 for(const r of models){let co=r.abc.map(BigInt),g=gcd(gcd(co[0],co[1]),co[2]);if(g>1n)out.commonGcd++;if(!normalize)g=1n;co=co.map(a=>a/g);const key=co.join(',');if(uniq.has(key))throw Error('duplicate indexed primitive or raw model');uniq.add(key);const base=new Set(r.marks.map(a=>String(BigInt(a)*g)));const masks=ps.map(({p},j)=>{const [a,b,c]=co.map(t=>L[j][Number(t%BigInt(p))]),s=new Int32Array(p);for(let i=0;i<p;i++)s[i]=~(a[0][i]^b[0][i]^c[0][i])|a[1][i]|b[1][i]|c[1][i];return s;});
 for(let k=0;k<Math.ceil(cap/32);k++){let bits=-1;for(let j=0;j<ps.length&&bits;j++)bits&=masks[j][k%ps[j].p];while(bits){const bit=bits&-bits;bits^=bit;const x=32*k+32-Math.clz32(bit);if(x>cap)continue;out.passed++;if(base.has(String(x)))continue;const X=BigInt(x),F=co.reduce((u,a)=>u*(1n+a*X),1n);if(square(F)){base.add(String(x));out.smallExtra++;}}}const[a,b,c]=co,delta=c-a-b;if(delta>0n&&delta%(a*b)===0n){const x=delta/(a*b);if(!square(co.reduce((u,a)=>u*(1n+a*x),1n)))throw Error('regular ordinate');if(!base.has(String(x))&&x>BigInt(cap))out.regularOutside++;base.add(String(x));}out.models++;out.positions+=cap;if(base.size>=3){out.three++;out.rich.push({src:r.src,abc:co.map(String),marks:[...base].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)});}if(base.size>=4)out.four++;if(base.size>=5)out.five++;if(base.size>=6)out.six++;}
 return out;}
function deepCharts(models,digits){const out=[];for(const r of models){const[A,B,C]=r.abc.map(BigInt);if(A!==1n||C>1000000000000n)throw Error('scope');const ps=[...new Set([...primeFactors(Number(C-A)),...primeFactors(Number(C-B))])].filter(v=>C%BigInt(v)),ds=[1n];for(const p of ps)ds.push(...ds.map(d=>d*BigInt(p)));const moduli=[8,9,5,7,11,13,16,17,19,23,25,27,29,31,37],tables=moduli.map(p=>{const a=Number(A%BigInt(p)),b=Number(B%BigInt(p)),c=Number(C%BigInt(p));return Array.from({length:p},(_,d)=>{const ok=new Uint8Array(p);for(let k=0;k<p;k++)ok[d*(k*k%p)%p]=1;for(let x=0;x<p;x++)if(ok[(1+c*x)%p]&&ok[(1+a*x)%p*((1+b*x)%p)%p])return 1;return 0;});});let local=0,projections=0;const points=new Set;for(const d of ds){if(moduli.some((m,i)=>!tables[i][Number(d%BigInt(m))]))continue;local++;const xs=projectWideKernel(1,Number(B),d,10n**BigInt(digits));projections+=xs.length;for(const x of xs)if(square((1n+A*x)*(1n+B*x)*(1n+C*x)))points.add(String(x));}if(r.marks.some(t=>!points.has(t)))throw Error('lost original input');out.push({abc:r.abc,marks:[...points].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),classes:ds.length,local,projections});}return out;}
function group(A,E,C,source,radius){const D=A*E*C,B=A*E+A*C+E*C,F=A+E+C;const raw=source.map(x=>{const z=(1n+A*x)*(1n+E*x)*(1n+C*x),y=isqrt(z);if(y*y!==z)throw Error('base');return [x,y];});  const coeff=27n*(3n*D*F-B*B), constant=27n*(2n*B**3n-9n*B*D*F+27n*D*D);
  const points=raw.map(([x,y])=>[9n*D*x+3n*B,27n*D*y]);
  for(const [x,y] of points)if(y*y!==x*x*x+coeff*x+constant)throw Error("short curve transformation");
  const seen=new Set(raw.map(([x])=>x)),hits=[];let words=0,tests=0,infinities=0;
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
  function record(n,d,word,translate) {
    tests++;
    if(d<0n){d=-d;n=-n}
    if(d<=0n||n<=0n||n%d!==0n)return;
    const x=n/d;
    if(!seen.has(x)){seen.add(x);hits.push({word:[...word],translate,x:x.toString()})}
  }
  function visit(J,word,last,priorSign) {
    if(word.length){
      words++;
      if(J){
        const Z2=J[2]*J[2],n=J[0]-3n*B*Z2,d=9n*D*Z2;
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
  visit(null,[],0,1n);
  for(const r of hits){const x=BigInt(r.x);if(!square((1n+A*x)*(1n+E*x)*(1n+C*x)))throw Error('ordinate');}return {radius,words,tests,hits};
}

function regularGroups(){const out=[];for(const row of coefficientPools(1,110841386111,700)){const R=BigInt(row.R),B=4n*(R+1n);for(const [c,d] of row.all){const C=BigInt(c);if(d!=='2'||C===1n||C===B||(C-1n-B)%B)continue;const r=group(1n,B,C,[0n,1n,R],c.length<=100?5:3),reg=(C-1n-B)/B;out.push({n:row.n,C:c,radius:r.radius,words:r.words,tests:r.tests,control:r.hits.some(h=>BigInt(h.x)===reg),extra:r.hits.filter(h=>BigInt(h.x)!==reg)});}}return out;}

const rows=coefficientPools(90,10000000,45),models=makeModels(rows),raw=scanModels(models,65536,false),primitive=scanModels(models,65536,true),deep=deepCharts(raw.rich.filter(r=>BigInt(r.abc[2])<=1000000000000n),1000),groups=regularGroups();
console.log(JSON.stringify({pairs:rows.length,coefficients:rows.reduce((a,b)=>a+b.all.length,0),raw,primitive,deep,groups},null,2));
