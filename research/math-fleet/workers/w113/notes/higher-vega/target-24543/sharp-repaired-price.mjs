// Candidate generation only. The original verifyHardPricePacket checks every emitted selector.
import {LP,rationalPhysical} from '../target-22526/search-price-portfolios.mjs';
import {blocks} from '../capacity-price-cones/generate-price-forest.mjs';

function physicalTerm(policy, weight, V) {
  if (!policy.physical) return {kind:'greedy-pair', I:policy.I, J:policy.J, style:policy.style, weight:String(weight)};
  const n=V[0].length;
  const endpoint=V.map((v,i)=>{
    let full=0, pivot=n;
    for(let j=0;j<n;j++){
      const y=policy.Y[i*n+j];
      if(y===0)continue;
      if(y===2*v[j])full|=1<<j;
      else {if(pivot!==n)throw Error('two partial coordinates');pivot=j;}
    }
    return (n+1)*full+pivot;
  });
  return {kind:'physical',endpoint,weight:String(weight)};
}

function rationalGreedyPortfolio(V,S,pol,y,raw) {
 const terms=y.map(([k])=>pol[k]),K=y.length;if(!K)return null;
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a;};
 const frac=(a,b)=>{if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b;}let d=gcd(a,b);return [a/d,b/d];};
 const active=[];for(let i=0;i<V.length;i++)for(let j=0;j<=i;j++){const d=4*S[i]*S[j],g=y.map(([k])=>d-25*raw(i,j,k));if(g.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe raw price');const r=Math.abs(g.reduce((v,t,k)=>v+t*y[k][1],0)/d);if(r<1e-6&&g.some(x=>x!==0))active.push([r,g]);}
 active.sort((a,b)=>a[0]-b[0]);let echelon=[];
 function candidate(scale){const sol=y.map(([_,w])=>[BigInt(Math.round(w*scale)),1n]);for(let q=echelon.length-1;q>=0;q--){const [p,a]=echelon[q];let s=[0n,1n];for(let k=p+1;k<K;k++)if(a[k])s=frac(s[0]*sol[k][1]+a[k]*sol[k][0]*s[1],s[1]*sol[k][1]);sol[p]=frac(-s[0],s[1]*a[p]);}
 if(sol.some(([a])=>a<=0n))return null;const den=sol.reduce((t,[_,d])=>t/gcd(t,d)*d,1n),weights=sol.map(([n,d])=>n*(den/d)),total=weights.reduce((a,b)=>a+b);
 for(let i=0;i<V.length;i++)for(let j=0;j<=i;j++){let z=0n;for(let k=0;k<K;k++)z+=weights[k]*BigInt(raw(i,j,y[k][0]));if(25n*z>4n*total*BigInt(S[i])*BigInt(S[j]))return null;}
 const g=weights.reduce(gcd,0n);return {n:V.length,terms:terms.map((t,k)=>physicalTerm(t,weights[k]/g,V))};}
 for(const scale of [1000000,1000000000]){const c=candidate(scale);if(c)return c;}
 for(const [eps,g] of active){let a=g.map(BigInt);for(const [p,r] of echelon)if(a[p]){const aa=a[p],bb=r[p];a=a.map((x,k)=>bb*x-aa*r[k]);const div=a.reduce(gcd,0n);if(div>1n)a=a.map(x=>x/div);}
 const p=a.findIndex(v=>v!==0n);if(p<0)continue;echelon.push([p,a]);echelon.sort((a,b)=>a[0]-b[0]);if(echelon.length>=K)break;
 const c=candidate(1000000000);if(c)return c;}
 return null;
}

export function quickPriceCone(adj,poly,{extended=false,sharpPolicies=null,seedPolicies=null,onDual=null,activeColumnOracle=null,weightedSharpPolicies=null,portfolioMaster=null}={}) {
 const V=poly.vertices,N=V.length,n=poly.sites.length,idx=poly.sites.map((_,i)=>i),B=blocks(poly,adj),S=V.map(v=>v.reduce((s,x)=>s+x)),table=new Map();
 function mass(m){if(!table.has(m))table.set(m,Int32Array.from(V,v=>v.reduce((s,x,j)=>s+x*(m>>j&1),0)));return table.get(m);}
 const pol=[],signatures=new Set();
 function insert(I,J,style){const inds=idx.filter(i=>I>>i&1),js=idx.filter(j=>J>>j&1),M=js.map(j=>mass(B.nb[j]&I)),Deg=js.map(j=>mass(B.nb[j]));
 const Y=new Uint16Array(n*N),D=new Uint16Array(n*N);let h1=476721,h2=24073;
 for(let i=0;i<N;i++){const w=V[i],z=i*n;let left=S[i];for(const k of inds){Y[z+k]=2*w[k];left-=2*w[k];}
 const ord=js.map((_,k)=>k).sort((x,y)=>{const p=M[x][i]-M[y][i],d=Deg[x][i]-Deg[y][i],j=js[x]-js[y];return style===0?p||j:style===1?p||-j:style===2?p||d||j:style===3?p||-d||-j:style===4?4*p-d||p||j:style===5?4*p+d||p||-j:style===6?2*p-d||-d||j:style===7?2*p+d||d||j:style===8?p||((js[x]*7+3)%n)-((js[y]*7+3)%n)||j:8*p-d||p||-j;});
 for(const t of ord){const k=js[t],u=Math.min(left,2*w[k]);Y[z+k]=u;left-=u;}
 while(left>0){let v=-1,lo=Infinity;for(const j of idx)if(Y[z+j]<2*w[j]){let e=0;for(const k of idx)e+=Y[z+k]*(B.nb[j]>>k&1);if(e<lo||(e===lo&&(style%2?j>v:j<v))){lo=e;v=j;}}if(v<0)throw Error('short complement');const u=Math.min(left,2*w[v]-Y[z+v]);Y[z+v]+=u;left-=u;}
 for(let j=0;j<n;j++){let d=0;for(let k=0;k<n;k++)d+=Y[z+k]*(B.nb[j]>>k&1);D[z+j]=d;if(d!==D[z+j])throw Error('endpoint integer overflow');h1=Math.imul(h1^Y[z+j],16777619);h2=Math.imul(h2+Y[z+j],709607);}
 }
 const key=h1+','+h2;if(signatures.has(key))return;signatures.add(key);pol.push({I,J,style,Y,D});}
 if(seedPolicies){
   for(const [I,J,style] of seedPolicies)insert(I,J,style);
 }else{const pairs=[];for(const I of B.inds)for(const J of B.inds)if(!(I&J)&&S.every((s,h)=>2*(mass(I)[h]+mass(J)[h])>=s))pairs.push([I,J]);
 for(const [I,J] of pairs)insert(I,J,0);}
 function tryMaster(){
 if(portfolioMaster)return portfolioMaster({V,S,n,pol,physicalTerm,LP,activeColumnOracle,nb:B.nb,sharpPolicies,weightedSharpPolicies});
 const m=pol.length,cache=new Map(),rows=[],cols=[],rowSet=new Set(),colSet=new Set();function ar(i,j){if(i<j)[i,j]=[j,i];const r=i*N+j;if(!rowSet.has(r)){rowSet.add(r);rows.push(r);}}
 const ac=k=>{if(!colSet.has(k)){colSet.add(k);cols.push(k);}};
 const raw=(i,j,k)=>{const {Y,D}=pol[k],u=i*n,v=j*n;let z=0;for(let t=0;t<n;t++)z+=Y[u+t]*D[v+t];return z;};
 function price(r){if(!cache.has(r)){const i=Math.floor(r/N),j=r%N,den=4*S[i]*S[j];cache.set(r,Float64Array.from(pol,(_,k)=>25*raw(i,j,k)/den));}return cache.get(r);}
 for(let i=0;i<N;i+=Math.max(1,N/12|0))ar(i,i);for(let k=0;k<m;k+=Math.max(1,m/14|0))ac(k);
 let seq=546723;const random=()=>{seq=seq*16807%2147483647;return seq/2147483647;};
 for(let it=0;it<110;it++){const mat=rows.map(r=>cols.map(k=>price(r)[k])),z=LP(mat,rows.map(()=>1),cols.map(()=>1));if(z.s!==0)return {top:[]};
 const y=z.x.map((t,i)=>[cols[i],t/z.val]).filter(t=>t[1]>1e-9);
 if(1/z.val>1+1e-8){const ranking=pol.map((_,k)=>[k,rows.reduce((s,r,j)=>s+z.dual[j]*price(r)[k]/z.val,0)]).sort((a,b)=>a[1]-b[1]);
 const choices=ranking.filter(([k,c])=>!colSet.has(k)&&c<1/z.val-1e-8).slice(0,7);if(!choices.length){
   const dual=rows.flatMap((row,j)=>z.dual[j]>1e-8?[{i:Math.floor(row/N),j:row%N,weight:z.dual[j]/z.val}]:[]);
   if(onDual)onDual(dual);
   if(activeColumnOracle){
    const newPolicies=activeColumnOracle({V,S,nb:B.nb,pol,ranking,dual,dualValue:1/z.val,sharpPolicies,weightedSharpPolicies});
    if(newPolicies.length){for(const q of newPolicies){ac(pol.length);pol.push(q);}cache.clear();continue;}
   }
   return {top:ranking.slice(0,32).map(t=>pol[t[0]])};
 }for(const [k] of choices)ac(k);continue;}
 const bad=[];function test(i,j){let u=0;for(const [k,w] of y)u+=w*raw(i,j,k);const v=25*u/(4*S[i]*S[j]);if(v>1+1e-8&&(bad.length<7||v>bad.at(-1)[0])){bad.push([v,i,j]);bad.sort((a,b)=>b[0]-a[0]);if(bad.length>7)bad.pop();}}
 if(N>115){for(let i=0;i<N;i++)test(i,i);for(let q=0;q<2000;q++)test(random()*N|0,random()*N|0);}
 if(!bad.length)for(let i=0;i<N;i++)for(let j=0;j<=i;j++)test(i,j);
 if(bad.length){const old=rows.length;for(const [v,i,j] of bad)ar(i,j);if(rows.length===old)return {top:y.map(x=>pol[x[0]])};continue;}
 function validate(weights){if(weights.some(v=>v<=0))return false;const den=weights.reduce((s,x)=>s+x,0),lim=Math.max(...S);if(!Number.isSafeInteger(25*den*lim*lim))return false;
 for(let i=0;i<N;i++)for(let j=0;j<=i;j++){let u=0;for(let t=0;t<y.length;t++)u+=weights[t]*raw(i,j,y[t][0]);if(25*u>4*den*S[i]*S[j])return false;}return true;}
 for(const d of [100,1000,10000,100000,1000000,10000000]){const weights=y.map(([k,w])=>Math.round(w*d));if(validate(weights))return {proof:{n:N,terms:y.map(([k],t)=>physicalTerm(pol[k],weights[t],V))}};}
 const symbolic=rationalGreedyPortfolio(V,S,pol,y,raw);if(symbolic)return {proof:symbolic};if(n!==12)return {top:y.map(([k])=>pol[k])};
 const coded=y.map(([k,w])=>[V.map((v,i)=>{let mask=0,partial=n;for(let j=0;j<n;j++){const d=pol[k].Y[i*n+j];if(d&&d===2*v[j])mask|=1<<j;else if(d)partial=j;}return 13*mask+partial;}),w]);const rec=rationalPhysical(poly,adj,coded);if(rec.terms)return {proof:rec};return {top:y.map(x=>pol[x[0]])};
 }return {top:[]};}
 let res=tryMaster();if(res.proof||!extended)return res.proof||null;
 if(!seedPolicies)for(const t of res.top||[])if(!t.physical)for(let s=1;s<=9;s++)insert(t.I,t.J,s);
 if(!seedPolicies)for(const I of B.max)for(const J of B.inds)if(!(I&J)&&idx.every(k=>(I>>k&1)||(J>>k&1)||(J&B.nb[k]))){for(const s of [0,1,4,6,7,8,9])insert(I,J,s);}
 if(!seedPolicies)res=tryMaster();
 if(res.proof || (!sharpPolicies&&!weightedSharpPolicies))return res.proof||null;
 const tight=[];
 for(let i=0;i<N;i++){
   const fixed=weightedSharpPolicies?.[V[i].join(',')];
   if(fixed){tight.push([i,fixed,1]);continue;}
   const mask=V[i].reduce((m,x,k)=>m|((x>0)<<k),0);
   const menu=sharpPolicies?.[mask];
   if(!menu)continue;
   const positive=V[i].filter(x=>x>0);
   if(positive.length===5&&positive.every(x=>x===positive[0]))tight.push([i,menu,positive[0]]);
 }
 if(!tight.length)return null;
 const selected=new Set(res.top||[]);
 const stride=Math.max(1,Math.floor(pol.length/36));
 for(let k=0;k<pol.length;k+=stride)selected.add(pol[k]);
 const added=new Set();
 for(const base of selected)for(let label=0;label<2;label++){
   const Y=new Uint16Array(base.Y),D=new Uint16Array(base.D);
   let changed=false;
   for(const [i,menu,scale] of tight){
     const offset=i*n;
     for(let j=0;j<n;j++){const next=scale*menu[label][j];if(Y[offset+j]!==next)changed=true;Y[offset+j]=next;}
     for(let j=0;j<n;j++){let t=0;for(let k=0;k<n;k++)t+=((B.nb[j]>>k)&1)*Y[offset+k];D[offset+j]=t;}
   }
   if(!changed)continue;
   let h1=51613,h2=92407;for(const y of Y){h1=Math.imul(h1^y,16777619);h2=Math.imul(h2+y,709607);}
   const key=h1+','+h2;if(added.has(key))continue;added.add(key);
   pol.push({physical:true,Y,D});
 }
 res=tryMaster();return res.proof||null;
}
export function certifyBoxLottery(V,nb,choices){
  const n=nb.length,S=V.map(v=>v.reduce((a,b)=>a+b,0));
  const pol=choices.map(({half})=>{
    const Y=new Uint16Array(n*V.length),D=new Uint16Array(n*V.length);
    half.forEach((v,i)=>{for(let j=0;j<n;j++){
      Y[n*i+j]=v[j];if(Y[n*i+j]!==v[j])throw Error('endpoint overflow');
      const d=v.reduce((s,x,k)=>s+x*((nb[j]>>k)&1),0);
      D[n*i+j]=d;if(D[n*i+j]!==d)throw Error('neighbor overflow');
    }});
    return {physical:true,Y,D};
  });
  const raw=(i,j,k)=>{let v=0;for(let t=0;t<n;t++)v+=pol[k].Y[n*i+t]*pol[k].D[n*j+t];return v;};
  const active=choices.map((v,k)=>[k,v.weight]);
  return rationalGreedyPortfolio(V,S,pol,active,raw);
}
