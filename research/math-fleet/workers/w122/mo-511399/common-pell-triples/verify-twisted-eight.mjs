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

function affineExtra(A,B,s,branch){const Δ=B-A,ha=1n+A*s,hb=1n+B*s,J=branch===1?A*hb:B*ha,p=branch===1?-B*Δ:A*Δ,q=branch===1?-A*Δ:B*Δ,Aj=A*J,Bj=B*J,rows=[];for(const a of new Set([Aj,p,q]))for(const b of new Set([Bj,p,q])){if(a>=b)continue;const odd=new Set;for(const x of [a,b,p,q]){if(odd.has(x))odd.delete(x);else odd.add(x);}const E=A*a-B*b,K=J*A*B*(b-a);if(odd.size===0&&E*E===4n*Δ*K||odd.size===2&&(()=>{const[u,v]=odd;return E===-Δ*(u+v)&&K===Δ*u*v;})())rows.push({a:String(a),b:String(b),p:String(p),q:String(q),J:String(J),which:[a===Aj?'A':a===p?'p':'q',b===Bj?'B':b===p?'p':'q']});}return rows;}
function findAffineRows(AM,BM,sM){const good=[];for(let a=1;a<=AM;a++)for(let b=a+1;b<=BM;b++){const A=BigInt(a),B=BigInt(b);if(gcd(A,B)!==1n)continue;for(let s=1;s<=sM;s++)for(const branch of [1,-1]){const xs=affineExtra(A,B,BigInt(s),branch);for(const t of xs)good.push({a,b,s,branch,...t});}}return good;}
function pellEightModels(digits,extent){
  const max=10n**BigInt(digits),rows=[],stats={heights:0,testedIndices:0,valid:0},seen=new Set;
  for(let old=0n,h=1n;h.toString().length<=extent;[old,h]=[h,6n*h-old]){
    if(h===1n||h%2n===0n)continue;
    const B=8n*h,N=2n*h+1n,K=(h+1n)/2n;
    if(!square(1n+B*h))throw Error('Pell height');stats.heights++;
    function add(j,p,q,side){const X=K*p*p-1n,Y=K*q*q-1n,w=K*p*q-N,C=(p+q)**2n-8n;
      if(C>max)return false;stats.testedIndices++;
      if(w<=0n||w%h!==0n||X<=0n||Y<=0n)return true;
      if((BigInt(j)-2n)*(BigInt(j)+1n)%h!==0n)throw Error('divisibility');
      const R=w/h,marks=[h,X,Y,R];if(new Set(marks.map(String)).size<4)return true;
      if(C!==1n+B+8n*w||!marks.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('known mark');
      const key=[B,C].join(',');if(seen.has(key))return true;seen.add(key);stats.valid++;
      rows.push({abc:['1',String(B),String(C)],marks:marks.map(String),src:[String(h),j,side]});return true;}
    for(let j=0,p=1n,q=4n*h;add(j,p,q,1);j++,[p,q]=[q,2n*N*q-p]){}
    for(let j=-1,p=2n,q=1n;add(j,p,q,-1);j--,[p,q]=[2n*N*p-q,p]){}
  }return {digits,extent,stats,models:rows};
}
function fibPrimes(){
 const ps=[];for(let p=17;p<2000;p++)if(!Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))ps.push(p);
 return ps.map(p=>{const qr=new Uint8Array(p);for(let i=0;i<p;i++)qr[i*i%p]=1;return {p,qr};});
}

function scanModels(models,cap,normalize){const ps=fibPrimes().slice(0,27),L=ps.map(({p,qr})=>Array.from({length:p},(_,c)=>{let x=1;const a=new Int32Array(p),b=new Int32Array(p);for(let i=0;i<32*p;i++){x+=c;if(x>=p)x-=p;if(!x)b[i>>5]|=1<<(i%32);else if(!qr[x])a[i>>5]|=1<<(i%32);}return[a,b];}));const out={cap,models:0,positions:0,commonGcd:0,three:0,four:0,five:0,six:0,passed:0,smallExtra:0,regularOutside:0,rich:[]};const uniq=new Set;
 for(const r of models){let co=r.abc.map(BigInt),g=gcd(gcd(co[0],co[1]),co[2]);if(g>1n)out.commonGcd++;if(!normalize)g=1n;co=co.map(a=>a/g);const key=co.join(',');if(uniq.has(key))throw Error('duplicate indexed primitive or raw model');uniq.add(key);const base=new Set(r.marks.map(a=>String(BigInt(a)*g)));const masks=ps.map(({p},j)=>{const [a,b,c]=co.map(t=>L[j][Number(t%BigInt(p))]),s=new Int32Array(p);for(let i=0;i<p;i++)s[i]=~(a[0][i]^b[0][i]^c[0][i])|a[1][i]|b[1][i]|c[1][i];return s;});
 for(let k=0;k<Math.ceil(cap/32);k++){let bits=-1;for(let j=0;j<ps.length&&bits;j++)bits&=masks[j][k%ps[j].p];while(bits){const bit=bits&-bits;bits^=bit;const x=32*k+32-Math.clz32(bit);if(x>cap)continue;out.passed++;if(base.has(String(x)))continue;const X=BigInt(x),F=co.reduce((u,a)=>u*(1n+a*X),1n);if(square(F)){base.add(String(x));out.smallExtra++;}}}const[a,b,c]=co,delta=c-a-b;if(delta>0n&&delta%(a*b)===0n){const x=delta/(a*b);if(!square(co.reduce((u,a)=>u*(1n+a*x),1n)))throw Error('regular ordinate');if(!base.has(String(x))&&x>BigInt(cap))out.regularOutside++;base.add(String(x));}out.models++;out.positions+=cap;if(base.size>=3){out.three++;out.rich.push({src:r.src,abc:co.map(String),marks:[...base].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)});}if(base.size>=4)out.four++;if(base.size>=5)out.five++;if(base.size>=6)out.six++;}
 return out;}

const extras=findAffineRows(10,85,35);
if (extras.length) throw new Error("Unexpected twisted affine solution");
const corpus=pellEightModels(1200,120);
const box=scanModels(corpus.models,16777216,false);
delete box.rich;
console.log(JSON.stringify({affineExtras:extras.length, heights:corpus.stats, box},null,2));
