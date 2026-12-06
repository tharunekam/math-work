// Run: node three-exception-seven.mjs
import {readFileSync} from 'node:fs';
function twoInjective(q,r){
 const bin=(n,k)=>{let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n+1-i)/BigInt(i);return z};
 const sub=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)-(b[i]??0n));
 function dick(k){let v=[2n],w=[0n,1n];for(let j=2;j<=q;j++){const t=sub([0n,...w],v.map(x=>x*k));v=w;w=t}return w}
 const P=dick(-5n),Q=dick(1n),indices=Array.from({length:q-r-1},(_,i)=>r+i+1),sets=[];
 function choose(a,k,left){if(!k){sets.push(a);return}for(let i=left;i+k<=indices.length;i++)choose([...a,indices[i]],k-1,i+1)}choose([],r+1,0);if(!sets.length)throw Error('inadequate moments');
 function det(rows){const a=rows.map(z=>z.slice());let pv=1n,sgn=1n;for(let k=0;k<a.length-1;k++){
 if(!a[k][k]){const l=a.findIndex((x,i)=>i>k&&x[k]);if(l<0)return 0n;[a[k],a[l]]=[a[l],a[k]];sgn=-sgn}
 for(let i=k+1;i<a.length;i++)for(let j=k+1;j<a.length;j++){const x=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(x%pv)throw Error('non-integral det');a[i][j]=x/pv}pv=a[k][k]}return a.at(-1).at(-1)*sgn}
 const deg=sets.map(ss=>ss.reduce((a,b)=>a+b,0)-r*(r+1)/2),vals=sets.map(()=>[]);
 for(let t=0;t<=Math.max(...deg);t++){const cr=BigInt(t),qty=[1n],L=[1n];for(let n=1;n<q;n++){
 let v=0n;for(let j=q-n;j<=q;j++)v+=(Q[j]??0n)*bin(j,q-n)*((-cr)**BigInt(j-q+n));qty.push(v);
 let z=P[q-n]??0n;for(let j=1;j<=n;j++)z-=qty[j]*L[n-j];L.push(z)}
 for(let i=0;i<sets.length;i++)if(t<=deg[i])vals[i].push(det(sets[i].map(n=>Array.from({length:r+1},(_,j)=>L[n-j]))))}
 function interpolate(v){const p=Array(v.length).fill(0n);let a=[1n],fk=1n;for(let k=0;v.length;k++){
 if(v[0]%fk)throw Error('interpolation not integral');for(let j=0;j<a.length;j++)p[j]+=a[j]*(v[0]/fk);v=v.slice(1).map((x,j)=>x-v[j]);a=sub([0n,...a],a.map(x=>BigInt(k)*x));fk*=BigInt(k+1)}return p}
 const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a};
 const pol=vals.map(v=>trim(interpolate(v)));return {q,r,sets,pol:pol.map(v=>v.map(String))}
}

function resultantBound(f){
 const G=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y)[x,y]=[y,x%y];return x};
 const L=f.pol.map(z=>z.map(BigInt)),C=L.map(z=>z[0]).reduce(G,0n);
 const b=L.map(z=>{let k=0;while(k<z.length&&!z[k])k++;for(let i=k+1;i<z.length;i+=2)if(z[i])throw Error('parity');return z.slice(k).filter((x,j)=>!(j%2))});
 function det(a){let pv=1n;for(let k=0;k<a.length-1;k++){if(!a[k][k]){const j=a.findIndex((r,i)=>i>k&&r[k]);if(j===-1)return 0n;[a[j],a[k]]=[a[k],a[j]]}
 for(let i=k+1;i<a.length;i++)for(let j=k+1;j<a.length;j++){const t=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(t%pv)throw Error('non-integral');a[i][j]=t/pv}pv=a[k][k]}return a.at(-1).at(-1)}
 function res(a,b){const d=a.length-1,e=b.length-1,N=d+e,rows=[];for(const [z,num] of [[a,e],[b,d]])for(let t=0;t<num;t++){const R=Array(N).fill(0n);for(let j=0;j<z.length;j++)R[t+j]=z[j];rows.push(R)}return det(rows)}
 function split(n){let g=n;const ds=[];for(let p=2n;p*p<=g&&p<=100000n;p++){let e=0;while(g%p===0n){g/=p;e++}if(e)ds.push([String(p),e])}return {factors:ds,remainder:String(g)}}
 let g=0n;const rr=[];for(let i=0;i<b.length;i++)for(let j=0;j<i;j++){const x=res(b[i],b[j]),v=G(g,x);if(v!==g)rr.push([i,j,String(x),String(v)]);g=v}return {zero:split(C),other:split(g),gcd0:String(C),gcd1:String(g),witnesses:rr}
}

function singleCenter(q,a,b,includeIdentity){
 const m=(q-1)/2,gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a},trim=p=>{while(p.length&&!p.at(-1))p.pop();return p};
 const sub=(u,v)=>trim(Array.from({length:Math.max(u.length,v.length)},(_,i)=>(u[i]??0n)-(v[i]??0n)));
 const D=[[2n],[0n,1n]];for(let i=2;i<=q;i++)D.push(sub([0n,...D[i-1]],D[i-2]));
 let cycl=Array(m+1).fill(0n);cycl[0]=1n;for(let i=1;i<=m;i++)for(let j=0;j<D[i].length;j++)cycl[j]+=D[i][j];if(includeIdentity)cycl=sub([0n,...cycl],cycl.map(x=>2n*x));
 const n=cycl.length-1;function red(z){const v=z.slice();for(let i=v.length-1;i>=n;i--){const x=v[i];for(let j=0;j<=n;j++)v[i-n+j]-=x*cycl[j]}return Array.from({length:n},(_,j)=>v[j]??0n)}
 const pw=[[1n]];for(let i=1;i<=q;i++)pw.push(red([0n,...pw[i-1]]));
 const rem=Array.from({length:n},()=>Array(q+1).fill(0n));a=BigInt(a);b=BigInt(b);
 for(let j=0;j<=m;j++){const t=q-2*j,co=D[q][t]*a**BigInt(j)*b**BigInt(m-j);let binom=1n;
 for(let v=0;v<=t;v++){const c=co*binom*(v%2?-1n:1n);for(let h=0;h<n;h++)rem[h][t-v]+=c*(pw[v][h]??0n);binom=binom*BigInt(t-v)/BigInt(v+1)}}
 const polys=rem.slice(1).map(trim),res=[];
 function det(a){const d=a.length;let prev=1n;for(let k=0;k<d-1;k++){if(!a[k][k]){const z=a.findIndex((r,i)=>i>k&&r[k]);if(z<0)return 0n;[a[k],a[z]]=[a[z],a[k]]}
 for(let i=k+1;i<d;i++)for(let j=k+1;j<d;j++){const x=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(x%prev)throw Error('Bareiss not integral');a[i][j]=x/prev}prev=a[k][k]}return a.at(-1).at(-1)}
 function resultant(P,Q){const d=P.length-1,e=Q.length-1,s=d+e,rows=[];for(const [n,l] of [[P,e],[Q,d]])for(let i=0;i<l;i++){const z=Array(s).fill(0n);for(let j=0;j<n.length;j++)z[i+j]=n[j];rows.push(z)}return det(rows)}
 let G=0n;for(let i=0;i<polys.length;i++)for(let j=0;j<i;j++){const r=resultant(polys[i],polys[j]);G=gcd(G,r);res.push([i+1,j+1,String(r)])}
 const factors=[];let g=G;if(g)for(let p=2n;p*p<=g&&p<=1000000n;p++){let e=0;while(g%p===0n){g/=p;e++}if(e)factors.push([String(p),e])}
 return {q,ratio:[String(a),String(b)],includeIdentity,remainder:polys.map(p=>p.map(String)),resultant_gcd:String(G),small_factors:factors,unfactored:String(g),pairwise_resultants:res}
}


function scan7(p){
 const q=7;let a=0,b=1,fs=[];do{fs.push(a);[a,b]=[b,(a+b)%p]}while(a!==0||b!==1);const T=fs.length;if(T%q)return {p,T,coordinate:false};
 let step=T/q;if(step%2)throw Error('period parity');const tset=new Map,xset=new Map;for(let s=0;s<step;s+=2){let x=[],y=[];for(let i=0;i<q;i++){const v=fs[s+i*step];x.push(v);y.push(v*v%p)}const pack=z=>z.sort((a,b)=>a-b).join(',');const X=pack(x),Y=pack(y);if(!xset.has(X))xset.set(X,{s,x});if(!tset.has(Y))tset.set(Y,{s,y})}
 let best=0;const bad=[],ct=new Uint8Array(p);let checked=0;for(const {s,x} of xset.values())for(const {s:t,y} of tset.values()){checked++;const changed=[];for(const i of x)for(const j of y){const v=(i+j)%p;if(!ct[v])changed.push(v);ct[v]++}
 for(const v of changed){if(ct[v]>best)best=ct[v];if(ct[v]>=6)bad.push([s,t,v,ct[v]]);ct[v]=0}}
 return {p,T,coordinate:true,xclasses:xset.size,yclasses:tset.size,checked,max:best,offenders:bad};
}

function verifySevenCertificates(dags){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a},pw=(a,n,p)=>{let r=1n;for(;n;a=a*a%p,n>>=1n)if(n&1n)r=r*a%p;return r},yes=new Set(['2']);
 function norm(t,k,n){const mul=(u,v)=>[(u[0]*v[0]-u[1]*v[1]+n*n)%n,(u[0]*v[1]+u[1]*v[0]+t*u[1]*v[1])%n];let a=[0n,1n],z=[1n,0n];for(;k;k>>=1n,a=mul(a,a))if(k&1n)z=mul(z,a);return z}
 for(const dag of dags){for(const z of dag.certificates){if(yes.has(z.p))continue;const n=BigInt(z.p),e=z.side,M=n+BigInt(e);if(e!==1&&e!==-1)throw Error('sign');let F=1n;const seen=new Set;
 for(const [s,v] of z.entries){if(!yes.has(s)||seen.has(s)||!Number.isInteger(v)||v<1)throw Error('bad earlier prime');seen.add(s);F*=BigInt(s)**BigInt(v)}
 if(M%F||(e===-1?F**2n<=n:(F-1n)**2n<=n))throw Error('insufficient certified order');
 if(e===-1){for(const [s,k,v] of z.entries){const a=BigInt(v);if(pw(a,M,n)!==1n||gcd(pw(a,M/BigInt(s),n)-1n,n)!==1n)throw Error('Pocklington')}}
 else{const t=BigInt(z.t),v=norm(t,M,n);if(gcd(t*t-4n,n)!==1n||v[0]!==1n||v[1]!==0n)throw Error('norm-one element');for(const [s] of z.entries){const [a,b]=norm(t,M/BigInt(s),n);if(gcd((a-1n)**2n+(a-1n)*b*t+b**2n,n)!==1n)throw Error('insufficient norm-one order')}}
 yes.add(z.p)}if(dag.roots.some(s=>!yes.has(s)))throw Error('root missing')}return yes
}
function repriceSeven(prior,dags){
 const yes=verifySevenCertificates(dags),S=1n<<72n,ceil=(a,b)=>(a+b-1n)/b,Q=343n;
 let lo=0n,hi=16n*S;while(hi-lo>1n){const x=(lo+hi)/2n;if(x**3n*Q**4n>=864n*S**3n)hi=x;else lo=x}
 // true earlier cost is at least its geometric part, as the 2/Q cap exceeds it
 if(hi>ceil(2n*S,Q))throw Error('linear cap');let surv=BigInt(prior.new_survival);
 const repriced=[];for(const [i,t] of [[0,686],[1,2058]]){const row=prior.rows.find(x=>x.D===t),old=row.info.find(x=>x.credited==='upper_slot_quota'),p=BigInt(old.p);
 if(old.p!==dags[i].roots[0]||!yes.has(old.p)||BigInt(row.saving)<=0n)throw Error('wrong prior fallback');
 const f=[0n,1n];for(let j=2;j<4116;j++)f.push((f[j-1]+f[j-2])%p);
 if(f[t]||f[t+1]!==1n||[2,3,7].some(v=>!(t%v)&&!f[t/v]&&f[t/v+1]===1n))throw Error('wrong period');
 const pk=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++){const x=Array.from({length:343},(_,i)=>f[2*h+12*i]),y=Array.from({length:343},(_,i)=>f[2*g+12*i]**2n%p),ct=new Map;let mx=0;
 for(const v of x)for(const w of y){let a=v+w;if(a>=p)a-=p;const c=(ct.get(a)??0)+1;ct.set(a,c);if(c>mx)mx=c}pk.push(mx)}
 const gain=BigInt(old.slots)*hi-ceil(BigInt(Math.max(...pk))*S,Q**2n);if(gain<0n)throw Error('negative gain');surv+=gain;repriced.push({T:t,prime:String(p),slots:old.slots,peaks:pk,saving:String(gain)})}
 if(49n*surv<=19n*S)throw Error('insufficient survival for three rows');return {verified_primes:yes.size,scale:String(S),prior:prior.new_survival,repriced,updated_survival:String(surv),three_row_threshold:'19/49'}
}

function sevenIncidence(center){
 const candidates=new Set,hs=twoInjective(7,1),hg=resultantBound(hs);
 if(hg.zero.remainder!=='1'||hg.other.remainder!=='1'||[...hg.zero.factors,...hg.other.factors].some(([p])=>![2,3,7].includes(Number(p))))throw Error('injective exceptions');
 const single=[];for(const [a,b] of [[-5,1],[-1,5]]){const z=singleCenter(7,a,b,false);single.push(z);for(const [p] of z.small_factors)candidates.add(Number(p));
 const n=Number(z.unfactored);if(!Number.isSafeInteger(n))throw Error('large terminal divisor');if(n>1){for(let k=2;k*k<=n;k++)if(!(n%k))throw Error('uncertified remaining divisor');candidates.add(n)}}
 const centered=center.find(z=>z.q===7);if(centered.uncollided>5)throw Error('center baseline');for(const a of centered.exceptional_fields)if(Math.max(...a.peaks)>5)candidates.add(Number(a.p));
 const fields=[];for(const p of [...candidates].filter(p=>p>5&&p!==7).sort((a,b)=>a-b)){const z=scan7(p);let d=z.T;for(const p of [2,3])if(!(z.T%p))d/=p;
 let u=d,v=0;while(!(u%2)){u/=2;v++}let n=u,distinct=0;for(let q=3;q*q<=n;q+=2)if(!(n%q)){distinct++;while(!(n%q))n/=q}if(n>1)distinct++;
 const regular=distinct===0||(distinct===1&&v<=1);fields.push({...z,d,regular})}
 const big=fields.filter(z=>z.coordinate&&!z.regular&&z.max>5).map(z=>[z.p,z.max]);if(JSON.stringify(big)!=='[[223,6],[281,8]]')throw Error('unresolved exceptional field');
 return {uncentered:hs,uncentered_gcd:hg,one_center:single,fields,large_exceptional_rows:big,three_row_peak_bound:19}
}
const load=n=>JSON.parse(readFileSync(n,'utf8'));
console.log(JSON.stringify({regular:repriceSeven(load('two-exceptions-seven.json'),[load('three-exception-seven-prime-686.json'),load('three-exception-seven-prime-2058.json')]),exceptional:sevenIncidence(load('three-exception-centered-traces.json'))},null,2));
