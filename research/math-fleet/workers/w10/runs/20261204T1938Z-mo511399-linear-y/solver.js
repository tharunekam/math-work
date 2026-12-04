function sqrtExact(n){if(n<0n)return null;if(n<2n)return n;if(n<(1n<<104n)){let s=BigInt(Math.floor(Math.sqrt(Number(n))));while(s*s>n)s--;while((s+1n)*(s+1n)<=n)s++;return s*s===n?s:null;}let s=1n<<BigInt((n.toString(2).length+1)>>1);while(true){let q=(s+n/s)>>1n;if(q>=s)break;s=q;}return s*s===n?s:null;}
function candidate(xs,a){
 let e=[1n,0n,0n,0n,0n,0n,0n];for(const x0 of xs){const x=BigInt(x0);for(let j=6;j>0;j--)e[j]+=x*e[j-1];}
 const aa=BigInt(a),Rroot=sqrtExact(e[6]),T=sqrtExact(xs.reduce((p,x)=>p*(1n+aa*BigInt(x)),1n));
 if(Rroot===null||T===null)throw Error("squareclass sieve false positive");
 const hits=[],near=[];let split=0;
 for(const epsilon of [-1n,1n]){ const R=epsilon*Rroot;
 for(const sign of [-1n,1n]){
  const W=2n*R*(1n-aa**3n*R+sign*T)-aa*aa*e[5];
  const den=aa*e[5]*e[5]+4n*W*R*R-4n*aa*e[4]*R*R;
  if(den<=0n)continue;
  const nc=4n*R*(W+aa*R*e[1]);
  if(nc<aa*(aa+1n)*(aa+2n)*den||nc%den)continue;
  const na=4n*aa*R*R*(2n*R+e[3])-2n*W*e[5];if(na%den)continue;
  const C=nc/den,A=na/den;if(C%aa)continue;
  const sum=A-aa,prod=C/aa;if(sum<2n*aa+3n)continue;
  const d=sqrtExact(sum*sum-4n*prod);if(d===null||(sum-d)%2n)continue;
  const b=(sum-d)/2n,c=(sum+d)/2n;if(b<=aa||c<=b)continue;
  split++;if(sqrtExact(aa*den)===null){near.push({abc:[String(aa),String(b),String(c)],x:xs,den:String(den)});continue;}
  const y=xs.map(x=>sqrtExact((aa*BigInt(x)+1n)*(b*BigInt(x)+1n)*(c*BigInt(x)+1n)));
  if(y.some(t=>t===null))throw Error("not six squares");
  hits.push({abc:[String(aa),String(b),String(c)],x:xs,y:y.map(String),sign:String(sign),R0_sign:String(epsilon)});
 }
 }
 return {hits,near,split};
}
function scan(N,amin,amax){
 const composite=new Uint8Array(amax*N+2),primes=[],indices=new Map();
 for(let p=2;p<composite.length;p++)if(!composite[p]){indices.set(p,primes.length);primes.push(p);for(let k=p*p;k<composite.length;k+=p)composite[k]=1;}
 const shift=BigInt(primes.filter(p=>p<=N).length);
 function mask(n){let m=0n;for(const p of primes){if(p*p>n)break;let odd=false;while(n%p===0){n/=p;odd=!odd;}if(odd)m^=1n<<BigInt(indices.get(p));}if(n>1)m^=1n<<BigInt(indices.get(n));return m;}
 const xmask=Array.from({length:N+1},(_,x)=>x?mask(x):0n);
 const rows=[],hits=[],near=[];
 for(let a=amin;a<=amax;a++){
  const mm=Array.from({length:N+1},(_,x)=>x?xmask[x]^(mask(1+a*x)<<shift):0n),groups=new Map();
  for(let x=1;x<=N-2;x++)for(let y=x+1;y<=N-1;y++)for(let z=y+1;z<=N;z++){const k=(mm[x]^mm[y]^mm[z]).toString(16);if(!groups.has(k))groups.set(k,[]);groups.get(k).push([x,y,z]);}
  let sets=0,split=0;
  for(const g of groups.values())for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){
   if(g[i][2]>=g[j][0])continue;sets++;const r=candidate(g[i].concat(g[j]),a);split+=r.split;hits.push(...r.hits);near.push(...r.near);
  }
  rows.push({least_slope:a,six_sets:sets,sign_branches:4*sets,split});
 }
 return{chart:"P3(x)=x*y times rational normalization",input_bound:N,least_slope_min:amin,least_slope_max:amax,rows,hits,near};
}
return{candidate,scan};