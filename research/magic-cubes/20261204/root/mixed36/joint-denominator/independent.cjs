function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}

function nativeLocal(p,M){
 const n=p+1,mod=x=>(x%p+p)%p,inv=new Int32Array(p),cr=new Int32Array(p);inv[1]=1;
 for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
 for(let t=0;t<p;t++)cr[t*t%p*t%p]=t;
 const ps=[];let k=n;for(let l=2;l*l<=k;l++)if(k%l===0){ps.push(l);while(k%l===0)k/=l;}if(k>1)ps.push(k);
 function plus(U,V){if(!U)return V;if(!V)return U;let [x,y]=U,[z,w]=V;if(x===z&&mod(y+w)===0)return null;
  const s=x===z?mod(mod(3*x*x)*inv[mod(2*y)]):mod((w-y)*inv[mod(z-x)]),X=mod(s*s-x-z);return [X,mod(s*(x-X)-y)];}
 function mult(U,m){let R=null;for(;m;m=Math.floor(m/2)){if(m%2)R=plus(U,R);U=plus(U,U);}return R;}
 function primeAxis(d,old){
  const D=d%p,B=mod(-432*(D*D%p));let T=null;
  for(let u=p-1;u>=0&&!T;u--){const v=cr[(u*u%p*u+D)%p],invDiff=inv[mod(v-u)],P=[mod(12*D*invDiff),mod((36*D%p)*mod(v+u)*invDiff)];if(mod(P[1]*P[1]-P[0]*P[0]%p*P[0]-B))throw Error("wrong model");if(ps.every(ell=>mult(P,n/ell)))T=P;}
  if(!T||mult(T,n))throw Error("not a primitive point");
  const logs=new Int32Array(p);let R=T;for(let a=1;a<n;a++){let [x,y]=R;if(!x)throw Error("unexpected 3-torsion");const t=mod((y-36*D)*inv[6*x%p]);if(logs[t])throw Error("duplicate");logs[t]=a;R=plus(R,T);}if(R||logs.includes(0))throw Error("incomplete local group");
  const A=old.map(x=>logs[x%p]);const g=gcdNumber(gcdNumber(A[0],A[1]),n),q=gcdNumber(n/g,M);return {logs,g,q,A:A.map(v=>v/g)};
 }
 const axes=[primeAxis(721,[2,15]),primeAxis(35929,[2,15]),primeAxis(35208,[9,16])],q=axes.map(a=>a.q);
 const triples=new Set([0]),pairs=[new Set([0]),new Set([0])];
 for(let x=0;x<p;x++){let y=cr[(x*x%p*x+721)%p],z=cr[(x*x%p*x+35929)%p];if((z*z%p*z-y*y%p*y-35208)%p)throw Error("bad raw triple");
  const raw=axes.map((a,i)=>a.logs[i===2?y:x]);if(raw.some((v,j)=>v%axes[j].g))continue;
  const [a,b,c]=raw.map((v,i)=>v/axes[i].g%q[i]);triples.add(a+q[0]*(b+q[1]*c));pairs[0].add(a+q[0]*b);pairs[1].add(a+q[0]*c);
 }return {p,q,axes:axes.map(a=>a.A),triples,pairs};
}
function independentLifts(base,L,ps){
 const M=base*L,tables=ps.map(p=>nativeLocal(p,M)),result=[],steps=[];
 for(const [a0,b0] of (base===1?[[0,0]]:[[0,0],[1,0],[0,1]])){
  const opts=Array.from({length:L*L},(_,i)=>[a0+base*(i%L),b0+base*Math.floor(i/L)]),n=opts.length,words=Math.ceil(n/32);
  const local=tables.map(t=>({...t,images:t.axes.map(([a,b],j)=>opts.map(([x,y])=>(x*a+y*b)%t.q[j]))}));
  const fringe=[1,2].map(j=>{
   const bitmaps=local.map(t=>{const maps=Array.from({length:t.q[0]},()=>new Uint32Array(words));
    for(let m=0;m<n;m++){const b=t.images[j][m],mask=(1<<(m%32))>>>0;for(let a=0;a<t.q[0];a++)if(t.pairs[j-1].has(a+t.q[0]*b))maps[a][m>>>5]|=mask;}return maps;});
   const out=[];for(let i=0;i<n;i++){let right=[];for(let w=0;w<words;w++){let bits=0xffffffff;for(let t=0;t<local.length&&bits;t++)bits=(bits&bitmaps[t][local[t].images[0][i]][w])>>>0;
    while(bits){let j=31-Math.clz32(bits&-bits);right.push(w*32+j);bits=(bits&(bits-1))>>>0;}}out.push(right);}return out;
  });
  let examined=0,kept=0;for(let i=0;i<n;i++)for(const j of fringe[0][i])for(const k of fringe[1][i]){examined++;
   if(local.every(t=>t.triples.has(t.images[0][i]+t.q[0]*(t.images[1][j]+t.q[1]*t.images[2][k])))){kept++;result.push([...opts[i],...opts[j],...opts[k]]);}}
  steps.push({branch:[a0,b0],joined:examined,kept});
 }return {base,L,M,ps,steps,result};
}
function verifyInputs(inputs){
 const expected=primeList(97);const got=inputs.filter(t=>t.base===5).map(t=>t.L);
 if(inputs.length!==26||inputs[0].base!==1||inputs[0].L!==5||expected.join()!==got.join())throw Error("incomplete lifting list");
 for(const {primes} of inputs)for(const p of primes){if(!Number.isSafeInteger(p)||p<5||p%3!==2||912056515272n%BigInt(p)===0n)throw Error("bad characteristic");for(let j=2;j*j<=p;j++)if(p%j===0)throw Error("composite field");}
}
const inputs=require('./inputs.json');verifyInputs(inputs);console.log(JSON.stringify(inputs.map(a=>independentLifts(a.base,a.L,a.primes)),null,2));
