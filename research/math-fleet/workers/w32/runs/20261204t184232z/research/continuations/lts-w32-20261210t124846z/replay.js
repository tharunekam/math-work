const fs=require('node:fs');
function replay(data){
let total={configurations:0,mixedPairs:0,targetPrimeEdges:0,pointResidueChecks:0,omittedErasures:0,witnessEdges:0,prothChecks:0,nonzeroTargets:0},results=[];
const B=BigInt,rem=(x,m)=>(x%m+m)%m,assert=(x,m)=>{if(!x)throw Error(m)};
function euclid(a,b){while(b){let t=a%b;a=b;b=t}return a<0n?-a:a}
function exp(a,n,p){let v=1n;for(let d of n.toString(2)){v=v*v%p;if(d==="1")v=v*a%p}return v}
function prime(p){if(p<2n)return false;for(let d=2n;d<=p/d;d++)if(p%d===0n)return false;return true}
function nrm(a){return a[0]*a[0]+a[1]*a[1]}
function label(a,b){return nrm(a)+nrm(b)+2n*(a[0]*b[0]+a[1]*b[1])}
for(let family=0;family<data.length;family++)for(let c of data[family]){
 let s=B(c.cert.p),r=B(c.r),q=B(c.q),Q=B(c.Q),ps=c.ps.map(B),ios=c.ios.map(B),delta=c.cert.pi.map(B),k=B(c.cert.k),t=1n<<B(c.cert.m);
 assert(k%2n===1n&&k<t&&s===k*t+1n&&exp(B(c.cert.a),(s-1n)/2n,s)===s-1n&&nrm(delta)===s,"Proth");total.prothChecks++;
 assert(ps.every(prime)&&prime(r)&&new Set(ps.map(String)).size===ps.length&&q===Q*r*s&&Q===ps.reduce((a,p)=>a*p,1n),"prime product");
 assert(ps.every((p,j)=>rem(ios[j]*ios[j],p)===p-1n),"roots");
 let A=c.A.map(a=>a.map(B)),baseline=c.control.map(a=>a.map(B)),words=c.words;
 let proj=Array.from({length:words[0].length},(_,j)=>new Set(words.map(w=>w[j])).size);
 if(family===1)assert(proj.every(x=>x===4),"full projections");
 for(let [kind,points,st] of [["constructed",A,c.stats],["control",baseline,c.controlStats]]){
   let S=new Set(points.map(a=>a.join(","))),N=points.length;assert(N===2*words.length&&S.size===N&&points.every(a=>!S.has(a.map(x=>-x).join(","))),"balance/disjoint");
   let palette=new Set(),maxFiber=0,minPin=N,def=0,G=0n,X=0n;
   let residues=points.map((a,i)=>ps.map((p,j)=>{
      let eps=words[i>>1][j>>2]===j%4, a0=rem(a[0]-ios[j]*a[1],p),a1=rem(a[0]+ios[j]*a[1],p);
      let d0=rem(delta[0]-ios[j]*delta[1],p),d1=rem(delta[0]+ios[j]*delta[1],p);
      assert(a0===rem(d0*(eps?-2n:0n),p)&&a1===rem(d1*(eps?1n:-1n),p),"target point residue");total.pointResidueChecks++;return [a0,a1,eps];
   }));
   for(let i=0;i<N;i++){
      let a=points[i],nn=nrm(a);assert(nn>0n,"point zero");if(nn>X)X=nn;
      assert((nn%r===0n)===(i%2===1)&&(nn%s===0n)===(i%2===0),"buffer status");
      let pin=new Map();
      for(let j=0;j<N;j++){
       let L=label(a,points[j]);assert(L>0n,"cross nonzero");palette.add(L);G=euclid(G,L);pin.set(L,(pin.get(L)||0)+1);total.mixedPairs++;
       for(let h=0;h<ps.length;h++){let p=ps[h],u=residues[i][h],v=residues[j][h];let c0=rem(u[0]+v[0],p),c1=rem(u[1]+v[1],p);assert(rem(L,p)===rem(c0*c1,p),"norm residue");assert((c0===0n)===(!u[2]&&!v[2])&&(c1===0n)===(u[2]!==v[2]),"full erasure");assert((L%p!==0n)===(u[2]&&v[2]),"nondividing fingerprint");total.targetPrimeEdges++;if(u[2]!==v[2])total.omittedErasures++;if(u[2]&&v[2])total.nonzeroTargets++}
      }
      minPin=Math.min(minPin,pin.size);def+=N-pin.size;for(let x of pin.values())maxFiber=Math.max(maxFiber,x)
   }
   assert(palette.size===st.K&&maxFiber===st.maxFiber&&def===st.pinDeficit&&minPin===st.minPin&&G===B(st.gcd)&&X===B(st.X)&&X<q*q,"palette statistics");
   if(family===1)assert(G===1n,"primitive");
   if(kind==="constructed")for(let w of c.witnesses){let pin=points[2*w.pin],L=s*B(w.L);assert(w.targets.length===2**c.b&&new Set(w.targets).size===w.targets.length,"witness size");for(let j of w.targets){assert(label(pin,points[2*j])===L,"witness");total.witnessEdges++}}
   total.configurations++;results.push({family,b:c.b,kind,N,K:palette.size,G:String(G),maxFiber,minPin,def,projection:proj,subperiod:true})
 }
}
return {total,results}}
console.log(JSON.stringify(replay(['rotation-products.json','rotated-stars.json'].map(f=>JSON.parse(fs.readFileSync(f,'utf8')))),null,2));
