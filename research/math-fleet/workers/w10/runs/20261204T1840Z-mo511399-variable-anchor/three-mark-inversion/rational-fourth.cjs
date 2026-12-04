function abs(x){return x<0n?-x:x}
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function frac(a,b=1n){if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
function plus(a,b){let g=gcd(a[1],b[1]),d=b[1]/g,q=a[1]/g;return frac(a[0]*d+b[0]*q,a[1]*d)}
function neg(a){return [-a[0],a[1]]}
function minus(a,b){return plus(a,neg(b))}
function mult(a,b){let u=gcd(a[0],b[1]),v=gcd(b[0],a[1]);return [a[0]/u*(b[0]/v),a[1]/v*(b[1]/u)]}
function div(a,b){return mult(a,frac(b[1],b[0]))}
function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}
function int(a){return [BigInt(a),1n]}
function key(a){return a[0]+'/'+a[1]}
function isqrt(n){if(n<0n)throw Error('negative');if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let v=(x+n/x)/2n;if(v>=x)return x;x=v;}}
function normalizeFour(r0,x0,limit=100000){
 function cmp(a,b){let m=a[0]*b[1]-b[0]*a[1];return m<0n?-1:m>0n?1:0}
 function rgcd(a,b){return [gcd(a[0],b[0]),a[1]/gcd(a[1],b[1])*b[1]]}
 function rlcm(a,b){return [a[0]/gcd(a[0],b[0])*b[0],gcd(a[1],b[1])]}
 let models=[],capped=[],nrx=0,arith=0;
 for(let ip=-1;ip<3;ip++){
  const p=ip<0?null:r0[ip];if(p&&x0.some(x=>eq(x,p)))continue;
  const inv=x=>div(int(1),minus(x,p)),r=p?[int(0),...r0.filter((_,j)=>j!==ip).map(inv)]:r0,x=p?x0.map(inv):x0;
  for(let sg of [1,-1]){
    const orient=sg===1?a=>a:neg,rs=r.map(orient).sort(cmp),xs=x.map(orient).sort(cmp),l=rs[0],hi=rs[2],w=minus(hi,l);
    if(cmp(xs[0],hi)<=0)continue;
    const g=xs.map(v=>minus(v,l)).reduce(rgcd);
    const max=(g[0]*w[1]-1n)/(g[1]*w[0]);if(max<=0n)continue;
    if(max>BigInt(limit)){capped.push({pole:ip,sign:sg,g:key(g),max:String(max)});continue;}
    for(let i=1n;i<=max;i++){
     nrx++;let q=plus(l,div(g,int(i))),ds=rs.map(e=>minus(q,e)),d=ds.reduce(rlcm),marks=xs.map(x=>div(minus(x,q),d));if(marks.some(y=>y[1]!==1n||y[0]<=0n))continue;
     const abc=ds.map(e=>div(d,e));if(abc.some(y=>y[1]!==1n||y[0]<=0n))throw Error('normalization');
     let a=abc.map(c=>c[0]).sort((a,b)=>a<b?-1:1),xx=marks.map(c=>c[0]),ys=xx.map(v=>a.reduce((z,t)=>z*(1n+t*v),1n)),vv=ys.map(isqrt);arith++;
     if(vv.some((v,i)=>v*v!==ys[i]))continue;
     let dd=xx.map((v,i)=>xx.reduce((a,w,j)=>a*(j===i?1n:v-w),1n)),masks=[];
     for(let mask=0;mask<8;mask++){let z=int(0);for(let i=0;i<4;i++)z=plus(z,frac(vv[i]*(i===0||mask>>(i-1)&1?1n:-1n),dd[i]));if(z[0]===0n)masks.push(mask);}
     if(!masks.length)throw Error('quartet lost its signed parabola');
     models.push({abc:a.map(String),marks:xx.map(String),ys:vv.map(String),signs:masks,q:key(q),delta:key(d),pole:ip,sign:sg});
    }
  }
 }
 return {models,capped,nrx,arith};
}
function rationalFourth(models){
 let uniq=new Map(),stats={curves:0,signed:0,lines:0,repeated:0,root:0,already_known:0,rational_fourths:0,origins:0,integer_quads:0,new_models:0,capped:0},caps=[];
 for(const {abc,x}of models){
  stats.curves++;let a=abc.map(BigInt),xx=x.map(BigInt),y=xx.map(v=>{let n=a.reduce((z,i)=>z*(1n+v*i),1n),s=isqrt(n);if(s*s!==n)throw Error('input point');return s});
  const C=a.reduce((z,v)=>z*v,1n),r=a.map(v=>frac(-1n,v));
  for(let i=0;i<x.length;i++)for(let j=i+1;j<x.length;j++)for(let k=j+1;k<x.length;k++){
   let v=[xx[i],xx[j],xx[k]];
   for(let mask=0;mask<4;mask++){
    stats.signed++;let yy=[y[i],(mask&1)?-y[j]:y[j],(mask&2)?-y[k]:y[k]];
    let d=v.map((e,i)=>v.reduce((z,t,j)=>z*(i===j?1n:e-t),1n)),w=int(0),b=int(0),c=int(0);
    for(let i=0;i<3;i++){let s=frac(yy[i],d[i]),m=v[(i+1)%3],n=v[(i+2)%3];w=plus(w,s);b=minus(b,mult(s,int(m+n)));c=plus(c,mult(s,int(m*n)));}
    if(!w[0]){stats.lines++;continue;}
    let fourth=minus(div(minus(int(C),mult(int(2),mult(b,w))),mult(w,w)),int(v.reduce((j,z)=>j+z,0n)));
    if(v.some(t=>eq(int(t),fourth))){stats.repeated++;continue;}
    if(r.some(t=>eq(t,fourth))){stats.root++;continue;}
    let yp=plus(c,mult(fourth,plus(b,mult(w,fourth))));
    if(!eq(mult(yp,yp),a.reduce((acc,k)=>mult(acc,plus(int(1),mult(int(k),fourth))),int(1))))throw Error('fourth wrong');
    if(xx.some(t=>eq(int(t),fourth))){stats.already_known++;continue;}
    stats.rational_fourths++;let rpt=normalizeFour(r,[...v.map(int),fourth]);stats.capped+=rpt.capped.length;stats.origins+=rpt.nrx;stats.integer_quads+=rpt.arith;
    if(rpt.capped.length)caps.push({abc,marks:v.map(String),fourth:key(fourth),capped:rpt.capped});
    for(let z of rpt.models){const tag=z.abc.join(',')+':'+z.marks.join(',');if(!uniq.has(tag))uniq.set(tag,{source:{abc,marks:v.map(String),signs:mask,fourth:key(fourth)},...z});}
   }
  }
 }
 stats.new_models=uniq.size;
 return {stats,caps,models:[...uniq.values()]};
}
const fs=require('node:fs'),crypto=require('node:crypto');
const bytes=fs.readFileSync(process.argv[2]); const oid=crypto.createHash('sha1').update(Buffer.from('blob '+bytes.length+'\0')).update(bytes).digest('hex');
if(oid!=='61b22d59cf1900572d4f2afa631f3a21b516c45e')throw Error('unexpected catalog blob '+oid);
process.stdout.write(JSON.stringify(rationalFourth(JSON.parse(bytes.toString('utf8')).models))+'\n');
