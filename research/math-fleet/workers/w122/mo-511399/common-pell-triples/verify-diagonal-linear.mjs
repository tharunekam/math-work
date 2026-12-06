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


function polyTrim(a){while(a.length&&a.at(-1)===0n)a.pop();return a;}
function polySum(a,b,s=1n){return polyTrim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+s*(b[i]??0n)));}
function polyTimes(a,b){const p=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)p[i+j]+=a[i]*b[j];return polyTrim(p);}
function polyEval(a,h){let y=0n;for(let k=a.length-1;k>=0;k--)y=y*h+a[k];return y;}
const absB=x=>x<0n?-x:x;
function rungeBound(f){const d=(f.length-1)/2,L=isqrt(f.at(-1));if(!Number.isInteger(d)||L*L!==f.at(-1))throw Error('leading term');let D=1n,P=Array(d+1).fill(0n);P[d]=L;
 for(let k=1;k<=d;k++){let num=(f[2*d-k]??0n)*D*D;for(let i=d-k+1;i<=d;i++){const z=2*d-k-i;if(z>=d-k+1&&z<=d)num-=P[i]*P[z];}
 const dv=2n*L*D*D,g=gcd(num,dv),lo=dv/g,den=D/gcd(D,lo)*lo;P=P.map(v=>v*(den/D));P[d-k]=(num/g)*(den/lo);D=den;}
 const R=polySum(f.map(v=>v*D*D),polyTimes(P,P),-1n);if(R.length>d)throw Error('degree bound');
 if(!R.length)return {identity:true};
 const norm=a=>a.reduce((v,q)=>v+absB(q),0n);const gap=(norm(P.slice(0,-1))+norm(R))/P.at(-1)+1n,root=1n+norm(R.slice(0,-1))/absB(R.at(-1));
 return{cap:gap>root?gap:root,den:D,residualDegree:R.length-1};
}
function diagonalCensus(maxLambda){const output=[];for(let l=3;l<=maxLambda;l+=2){const L=BigInt(l),mu=L*L-1n,j=l-1;let p=[L-1n],q=[L-3n,4n*(L-1n)];
 for(let i=0;i<j;i++)[p,q]=[q,polySum(polyTimes([2n,4n],q),p,-1n)];const S=polySum(p,q).map(x=>x/2n);
 for(const sign of [-1n,1n]){const mult=(L-sign)/2n,F=[1n,...polySum(S,[L+2n*sign],-1n).map(x=>x*mult)];
 const f=sign<0n?polyTimes(F,[1n,0n,mu]):F,bd=rungeBound(f);if(bd.identity){output.push({l,sign:Number(sign),identity:true});continue;}
 let checked=0,total=0;const hits=[];for(let k=1,h=1n,old=0n;h<=bd.cap;k++,[old,h]=[h,2n*L*h-old]){total++;if((h+1n)%(mu/4n))continue;checked++;
 const ss=polyEval(S,h),num=ss-L-2n*sign,den=2n*(L+sign);if(num<=0n||num%den)continue;const x=num/den;if(square(1n+mu*h*x))hits.push([k,String(h),String(x)]);}
 output.push({l,sign:Number(sign),degree:f.length-1,residualDegree:bd.residualDegree,cap:String(bd.cap),denominator:String(bd.den),total,checked,hits});}}
 return output;
}
function primeArray(n){const a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function diagTwo(M,P){const vals=Int32Array.from({length:M},(_,i)=>i).filter(i=>i%6===4||i%6===5);let n=vals.length;const used=[];
for(const p of primeArray(P)){const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;let a=0,b=1;const m=[];do{const z=((12*a%p*a%p*a+6*a*a-3*a+1)%p+p)%p;m.push(qr[z]);[a,b]=[b,(4*b-a+p)%p];}while(a!==0||b!==1);if(M%m.length)continue;let s=0;for(let i=0;i<n;i++)if(m[vals[i]%m.length])vals[s++]=vals[i];if(s!==n)used.push([p,m.length,s]);n=s;if(!n)break;}
return {M,P,n,used,sample:Array.from(vals.slice(0,Math.min(n,15)))};}
function controls() {
  let direct = 0;
  for (let l=3n; l<=35n; l+=2n) for(let h=0n; h<=18n; h++){
    const N=2n*h+1n,L=l-1n,j=Number(l-1n);
    let p=L,q=(4n*h+1n)*L-2n;
    for(let i=0;i<j;i++) [p,q]=[q,2n*N*q-p];
    const S=(p+q)/2n;
    let prev=0n,W=1n,ta=1n,tb=N;
    for(let k=0;k<j/2;k++) { [prev,W]=[W,2n*N*W-prev]; [ta,tb]=[tb,2n*N*tb-ta]; }
    W+=prev;
    if(4n+2n*L*h*(S-l-2n)!==(2n*L*h*W-ta)**2n+4n-ta**2n-4n*L*h)throw Error('square comparison');
    direct++;
  }
  return direct;
}
const rows=diagonalCensus(31),even=diagTwo(120,13);
if(rows.length!==30||rows.some(r=>r.identity||r.hits.length)||even.n!==0)throw Error('unexpected diagonal input');
const result={smallOdd:rows,lambdaTwo:even,directSquareComparisons:controls()};
console.log(JSON.stringify(result,null,2));
