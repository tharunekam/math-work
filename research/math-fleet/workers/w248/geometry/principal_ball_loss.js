function integralModularLength(M) {
 const I=[1n,0n,0n,1n],S=[0n,-1n,1n,0n];
 const mm=([a,b,c,d],[x,y,z,w])=>[a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w],neg=x=>x.map(v=>-v);
 const [a0,b0,c0,d0]=M;if(a0*d0-b0*c0!==1n)throw Error("determinant");
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let sg of [1,-1]){
  let p=[...M];if(a)p=mm(S,p);if(b)p=mm(p,S);if(sg<0)p=neg(p);if(p.some(v=>v<0n))continue;
  let digits=[];while(p.join(",")!==I.join(",")){let [x,y,z,w]=p;
   if(y>=x&&w>=z){const ks=[];if(x>0n)ks.push(y/x);if(z>0n)ks.push(w/z);const k=ks.reduce((m,n)=>m<n?m:n);if(k<=0n)throw Error("L digit");digits.push([true,k]);p=[x,y-k*x,z,w-k*z];}
   else if(x>=y&&z>=w){const ks=[];if(y>0n)ks.push(x/y);if(w>0n)ks.push(z/w);const k=ks.reduce((m,n)=>m<n?m:n);if(k<=0n)throw Error("R digit");digits.push([false,k]);p=[x-k*y,y,z-k*w,w];}
   else throw Error("noncomparable columns outside identity");
  }
  digits.reverse();let q;
  if(!digits.length)q=BigInt((a+b)%2);
  else {let prev=!a;q=BigInt(a);for(const [sign,k] of digits){q+=k;if(prev&&!sign)q+=2n;prev=sign;}q+=BigInt(b)*(prev?1n:-1n);}
  let g=q;if(c0===0n&&a0===d0&&(a0===1n||a0===-1n)){const k=a0*b0;g=(k<0n?-k:k)+(a0===-1n?2n:0n);}
  return {projective:q,signed:g,prefix_s:a,suffix_s:b,runs:digits};
 }throw Error("missing positive chart");
}

function principalTraceClasses(n,ell) {
 const t=[2n,3n];while(t.length<=ell)t.push(3n*t.at(-1)+t.at(-2));
 const admit=x=>{const v=BigInt(x);return (v*v-2n)**2n-2n<=t[ell];};
 const records=new Map();let maxima=0,intervals=0,seenMatrices=0;
 function mod(a,p){return ((a%p)+p)%p;}
 function pow(a,k,p){let r=1;while(k){if(k%2)r=(r*a)%p;a=(a*a)%p;k=Math.floor(k/2);}return r;}
 function sqrtMod(a,p){if(!a)return 0;if(pow(a,(p-1)/2,p)!==1)return null;if(p%4===3)return pow(a,(p+1)/4,p);
  let q=p-1,s=0;while(!(q%2)){q/=2;s++;}let z=2;while(pow(z,(p-1)/2,p)===1)z++;
  let c=pow(z,q,p),x=pow(a,(q+1)/2,p),v=pow(a,q,p),m=s;while(v!==1){let i=1,V=v*v%p;while(V!==1){V=V*V%p;i++;if(i>=m)throw Error("Tonelli");}let b=pow(c,2**(m-i-1),p);x=x*b%p;c=b*b%p;v=v*c%p;m=i;}return x;}
 function cyc(A){let [a,b,c,d]=A,rr=[],cost=0;while(a!==1||b!==0||c!==0||d!==1){
    let k,sg;if(b>=a&&d>=c){k=Math.min(a?Math.floor(b/a):Infinity,c?Math.floor(d/c):Infinity);b-=k*a;d-=k*c;sg=1;}
    else {if(a<b||c<d)throw Error("positive chart");k=Math.min(b?Math.floor(a/b):Infinity,d?Math.floor(c/d):Infinity);a-=k*b;c-=k*d;sg=0;}
    if(k<1)throw Error("zero Euclidean quotient");cost+=k+1;if(cost>ell)return;rr.push([sg,k]);
  }rr.reverse();if(rr[0][0]!==1||rr.at(-1)[0]!==0)throw Error("orientation");let best=null,seq=null;for(let i=0;i<rr.length;i+=2){const v=[...rr.slice(i),...rr.slice(0,i)].map(x=>x[1]);const k=v.join(",");if(best===null||k<best){best=k;seq=v;}}records.set(best,{cost,runs:seq});}
 function stratum(K,e){const N=K*n,low=e<0?1:0,L=Math.max(low,Math.ceil(N/2)),H=N-low,F=Math.floor(Math.sqrt(Math.floor(N*N/4)+K));
  if(N*N>2**50)throw Error("use big-integer segmented factors for a larger input");const composite=new Uint8Array(F+1),roots=[];
  for(let p=2;p<=F;p++){if(composite[p])continue;for(let j=p*p;j<=F;j+=p)composite[j]=1;let v=[];
   if(p===2){for(let z=0;z<2;z++)if(mod(z*(N-z)+e*K,2)===0)v.push(z);}
   else{const d=sqrtMod(mod((N%p)**2+4*e*K,p),p);if(d!==null){const x=mod(N+d,p);v.push(x%2?(x+p)/2:x/2);if(d){const y=mod(N-d,p);v.push(y%2?(y+p)/2:y/2);}}}
   for(const x of v)roots.push([p,x]);}
  for(let lo=L;lo<=H;lo+=16384){const hi=Math.min(H,lo+16383),rem=[],all=[];for(let x=lo;x<=hi;x++){rem.push(x*(N-x)+e*K);all.push([]);}
   for(const [p,z] of roots)for(let x=lo+mod(z-lo,p);x<=hi;x+=p){const i=x-lo;if(rem[i]<=0)continue;let m=0;while(rem[i]%p===0){m++;rem[i]/=p;}if(m)all[i].push([p,m]);}
   for(let x=lo;x<=hi;x++){const i=x-lo,y=N-x,M=x*y+e*K;if(M<=0)continue;if(rem[i]>1)all[i].push([rem[i],1]);const div=[1];for(const [p,m]of all[i]){const sz=div.length;let v=1;for(let a=0;a<m;a++){v*=p;for(let j=0;j<sz;j++)div.push(div[j]*v);}}
    for(const q of div){const r=M/q,A=e+n*x,D=e+n*y;if(Math.max(q,r)*n>A||Math.min(q,r)*n<D)continue;seenMatrices++;cyc([A,n*q,n*r,D]);}}
  }intervals++;}
 for(let k=1;admit(k*n*n-2);k++){maxima=k;for(const e of[-1,1])if(k*n*n+2*e>2&&admit(k*n*n+2*e))stratum(k,e);}
 return{classes:[...records.values()],max_trace_multiplier:maxima,trace_intervals:intervals,positive_charts:seenMatrices};
}

function completePrincipalBallLoss(n,r,classes,integralModularLength) {
 if(n<=2*r)throw Error("parabolic check requires n>2r");
 const I=[1n,0n,0n,1n],S=[0n,-1n,1n,0n],T=[1n,1n,0n,1n],Ti=[1n,-1n,0n,1n],P=[1n,0n,1n,1n];
 const mul=([a,b,c,d],[x,y,z,w])=>[a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w], inv=([a,b,c,d])=>[d,-b,-c,a];
 const ca=x=>x.find(z=>z)!==undefined&&x.find(z=>z)>0n?x:x.map(v=>-v), key=x=>ca(x).join(","),vkey=x=>x.join(",");
 const len= x=>Number(integralModularLength(x).projective); const Hs=new Map();
 for(const {cost,runs}of classes){const original=runs.flatMap((v,i)=>Array(v).fill(i%2===0?1:0)),rot=new Map();
  for(let u=0;u<original.length;u++){const q=[...original.slice(u),...original.slice(0,u)];rot.set(q.join(""),q);}
  for(const base of rot.values())for(const a of[0,1])for(const b of[0,1]){
   const maxPrefix=a===b?0:Math.floor((2*r-cost+1)/2);for(let t=0;t<=maxPrefix;t++)for(let mask=0;mask<2**t;mask++){
    const add=Array.from({length:t},(_,i)=>(mask>>i)&1),d=1-base[0],seq=a===b?base:[...add,d,...base.slice(1),d,...add.toReversed().map(z=>1-z)];
    let alt=0;for(let i=1;i<seq.length;i++)if(seq[i]!==seq[i-1])alt++;
    const dl=seq.length+alt+(seq[0]?a:1-a)+(seq.at(-1)?b:1-b);if(dl>2*r)continue;
    const pref=[a?S:I];for(const s of seq)pref.push(mul(pref.at(-1),s?T:P));const H=b?mul(pref.at(-1),S):pref.at(-1);
    const modulus=BigInt(n),red=H.map(v=>(v%modulus+modulus)%modulus);if(red[1]||red[2]||red[0]!==red[3]||![1n,modulus-1n].includes(red[0])||len(H)!==dl)throw Error("kernel or distance");Hs.set(key(H),[H,dl,pref.slice(0,-1)]);
   }}}
 const HEX=[I,S,T,mul(T,S),P,mul(S,Ti)], offset=new Map(),cache=new Map();function cached(x){const k=key(x);if(!cache.has(k))cache.set(k,len(x));return cache.get(k);}
 function es(rad){if(offset.has(rad))return offset.get(rad);let ball=new Map([[key(I),I]]),front=[I];for(let i=0;i<rad;i++){const nx=[];for(const g of front)for(const st of[S,T,Ti]){const y=mul(g,st),k=key(y);if(ball.has(k))continue;ball.set(k,y);nx.push(y);}front=nx;}
  const of=new Map();for(const h of HEX)for(const b of ball.values()){const k=mul(h,b);of.set(key(k),k);}const ans=[...of.values()];offset.set(rad,ans);return ans;}
 const adjacency=new Map(),pairs=new Set(),project=(mat)=>{const N=BigInt(n),x=mat.map(v=>(v%N+N)%N),y=x.map(v=>(N-v)%N);return [vkey(x),vkey(y)].sort()[0];};let pure=0;const fiber=new Map(),hs={};
 for(const [H,dl,pref]of Hs.values()){hs[dl]=(hs[dl]||0)+1;const bd=Math.floor((2*r-dl+1)/2),v=es(bd),hi=inv(H);
  for(const p of pref){const pp=cached(p);if(pp<dl-r-(bd+3)||pp>r+(bd+3))continue;
   for(const e of v){const x=mul(p,e),dx=cached(x);if(dx>r||dx<dl-r)continue;const y=mul(hi,x);if(cached(y)>r)continue;
    const xk=key(x),yk=key(y);if(xk===yk||project(x)!==project(y)) throw Error("bad pair");pairs.add([xk,yk].sort().join("/"));
    for(const [a,b,m] of[[xk,yk,x],[yk,xk,y]]){if(!adjacency.has(a)){adjacency.set(a,new Set());if(!m[2]&&(m[0]===1n||m[0]===-1n)&&m[0]===m[3])pure++;const v=project(m);if(!fiber.has(v))fiber.set(v,new Set());fiber.get(v).add(a);}adjacency.get(a).add(b);}
   }}}
 const sz={};for(const g of fiber.values()){sz[g.size]=(sz[g.size]||0)+1;for(const a of g)if(adjacency.get(a).size!==g.size-1)throw Error("noncomplete fiber graph");}
 const proj=adjacency.size-fiber.size;
 return{n,r,hyperbolic_classes:classes.length,based_principal_by_length:hs,integral_collision_vertices:adjacency.size,unordered_pairs:pairs.size,projective_fibers_by_size:sz,pure_translation_endpoints:pure,projective_ball_loss:proj,signed_ball_loss_if_no_pure:pure?null:2*proj};
}
if (typeof process !== 'undefined' && require.main === module) {
 const args=process.argv.slice(2).map(Number);
 if(args.length!==2||args.some(x=>!Number.isSafeInteger(x))||args[0]<3||args[1]<1)
   throw Error('usage: node principal_ball_loss.js n radius');
 const [n,r]=args, sp=principalTraceClasses(n,2*r);
 const result=completePrincipalBallLoss(n,r,sp.classes,integralModularLength);
 console.log(JSON.stringify({...result,max_trace_multiplier:sp.max_trace_multiplier,positive_charts:sp.positive_charts,
                            cyclic_classes:sp.classes},null,2));
}
