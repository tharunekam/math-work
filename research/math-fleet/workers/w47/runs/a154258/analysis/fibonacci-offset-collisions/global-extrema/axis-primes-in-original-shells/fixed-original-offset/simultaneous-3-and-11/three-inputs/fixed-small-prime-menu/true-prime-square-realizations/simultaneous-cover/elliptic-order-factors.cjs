function primeArithmetic(){
 function mod(a,n){return (a%n+n)%n}
 function pow(a,k,n){let r=1n;while(k){if(k&1n)r=r*a%n;a=a*a%n;k>>=1n}return r}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
 function inverse(a,n){let x=1n,y=0n,b=n;a=mod(a,n);while(b){const t=a/b;[a,b]=[b,a%b];[x,y]=[y,x-t*y]}if(a!==1n)return 0n;return mod(x,n)}
 function jac(a,n){let s=1;a=mod(a,n);while(a){while(!(a&1n)){a/=2n;if(n%8n===3n||n%8n===5n)s=-s}[a,n]=[n,a];if(a%4n===3n&&n%4n===3n)s=-s;a%=n}return n===1n?s:0}
 function strong(n,a){let e=n-1n,b=0;while(!(e&1n)){b++;e>>=1n}let x=pow(a,e,n);if(x===1n||x===n-1n)return true;for(let j=1;j<b;j++){x=x*x%n;if(x===n-1n)return true}return false}
 function primeSieve(lim){let m=new Uint8Array(lim+1),p=[];for(let q=2;q<=lim;q++)if(!m[q]){p.push(q);if(q*q<=lim)for(let i=q*q;i<=lim;i+=q)m[i]=1}return p}
 const small=primeSieve(1000).map(BigInt);
 function negative(n,depth=3){if(n<2n)return ["small",String(n)];for(const q of small){if(q*q>n)return null;if(n%q===0n)return ["factor",Number(q)]}for(let a of [2n,3n,5n,7n,11n,13n].slice(0,depth))if(!strong(n,a))return ["strong",Number(a)];return null}
 return {mod,pow,gcd,inverse,jac,strong,primeSieve,negative}
}
function screenTriple(m,centers,exceptions,ari){
 const f=[0n,1n],max=m*m+28n;while(f.at(-1)<max)f.push(f.at(-1)+f.at(-2));
 const shifts=new Set(exceptions.map(([x])=>String(x)));
 for(const [sq,c]of centers){for(let i=2;i<f.length;i++){if((i%3===0)!==(c%2===0))continue;let v=sq?f[i]*f[i]:f[i];const d=BigInt(c)-v;if(m*m+d>=3n&&d!==0n)shifts.add(String(d))}}
 let neg=[];for(const s of shifts){const d=BigInt(s),p=m*m+d;if(p<3n||!d)continue;let cert=ari.negative(p);if(!cert)return {accepted:false,first:s};neg.push([s,...cert])}return {accepted:true,rejections:neg}
}
function findTripleRoot(n,first,limit,count,gates,centers,ex){
 const ari=primeArithmetic(),pow2=2n**BigInt(n);let k=1n,M=2n;for(const g of gates){const q=BigInt(g.q),r=BigInt(g.m),want=ari.mod((r-1n)*ari.inverse(pow2,q),q);k+=M*ari.mod((want-k)*ari.inverse(M,q),q);M*=q}let roots=0,candidates=0,found=[];for(let t=first;t<first+limit;t++){const u=k+BigInt(t)*M;if(u>=pow2)break;const m=u*pow2+1n;if(ari.negative(m,1))continue;candidates++;let aa;for(let a of [3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n])if(ari.jac(a,m)===-1&&ari.pow(a,(m-1n)/2n,m)===m-1n){aa=a;break}if(!aa)continue;roots++;const z=screenTriple(m,centers,ex,ari);if(z.accepted){found.push({n,k:String(u),base:String(aa),m:String(m),t,rejections:z.rejections});if(found.length>=count)break}}
 return {n,first,limit,modulus:String(M),initial_k:String(k),proved_roots:roots,candidates,found}}

function pockEngine(ari,limit=30000){
 const small=ari.primeSieve(limit),proved=new Map,failed=new Set,stats={requests:0,rho:0,prime_tests:0,positive:0};
 const probable=n=>{if(n<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n]){if(n===p)return true;if(n%p===0n)return false}stats.prime_tests++;return [2n,3n,5n].every(a=>ari.strong(n,a))};
 function rho(n,tries){stats.rho++;for(let c of [1n,5n,13n]){let y=2n,r=1,g=1n,q=1n,x=0n,last=0n,it=0;while(g===1n&&it<tries){x=y;for(let j=0;j<r;j++){y=(y*y+c)%n;it++}for(let k=0;k<r&&g===1n;k+=64){last=y;q=1n;for(let j=0;j<Math.min(64,r-k);j++){y=(y*y+c)%n;let d=x>y?x-y:y-x;q=q*d%n;it++}g=ari.gcd(q,n)}r*=2}
 if(g===n){g=1n;for(let j=0;j<128&&g===1n;j++){last=(last*last+c)%n;g=ari.gcd(x-last,n)}}if(g>1n&&g<n)return g}return 0n}
 function proof(n,depth=0){const key=String(n);if(proved.has(key))return true;if(failed.has(key)||depth>60)return false;stats.requests++;
 if(n<100000000n){let N=Number(n);if(N<2)return false;for(let p of small){if(p*p>N)break;if(N%p===0){failed.add(key);return false}}proved.set(key,[key,"trial"]);return true}
 if(!probable(n)){failed.add(key);return false}for(const sign of [-1n,1n]){const nn=n+sign;let rem=nn;const facts=new Map;let F=1n;
 function enough(){return sign<0n?F*F>n:(F-1n)*(F-1n)>n}
 function add(v,e){facts.set(String(v),(facts.get(String(v))||0)+e);F*=v**BigInt(e)}
 for(let q of small){const p=BigInt(q);if(p*p>rem)break;if(rem%p===0n){let e=0;while(rem%p===0n){rem/=p;e++}if(!proof(p,depth+1))throw Error("sieve");add(p,e)}}
 function split(v,lev){if(v<=1n||enough())return;if(probable(v)){if(proof(v,depth+1))add(v,1);return}if(lev>=3)return;let d=rho(v,depth<2?25000:9000);if(!d)return;split(d,lev+1);split(v/d,lev+1)}
 if(rem>1n&&!enough())split(rem,0);if(!enough())continue;
 if(sign<0n){const checks=[];for(const [q,e]of facts){const z=BigInt(q);let base=null;for(let a=2n;a<=80n;a++){if(ari.pow(a,n-1n,n)!==1n){failed.add(key);return false}if(ari.gcd(ari.pow(a,(n-1n)/z,n)-1n,n)===1n){base=a;break}}if(base===null)break;checks.push([q,e,String(base)])}
 if(checks.length===facts.size){proved.set(key,[key,checks]);stats.positive++;return true}}
 else{for(let tr=3n;tr<=165n;tr++){const disc=tr*tr-4n;if(ari.jac(disc,n)!==-1)continue;
 function powerZ(k){let a=1n,b=0n;for(const bit of k.toString(2)){const A=ari.mod(a*a-b*b,n),B=ari.mod(2n*a*b+tr*b*b,n);if(bit==="1"){a=ari.mod(-B,n);b=(A+tr*B)%n}else{a=A;b=B}}return [a,b]}
 const [x,y]=powerZ(nn);if(x!==1n||y!==0n)continue;let ok=true;for(const [q]of facts){const [a,b]=powerZ(nn/BigInt(q));if(ari.gcd(ari.gcd(n,a-1n),b)!==1n){ok=false;break}}
 if(ok){proved.set(key,[key,{trace:String(tr),factors:[...facts]}]);stats.positive++;return true}}}}
 failed.add(key);return false}
 function extract(targets){const seen=new Set,records=[];function add(n){let s=String(n);if(seen.has(s))return;seen.add(s);let v=proved.get(s);if(!v)throw Error("unproved "+s);if(v[1]!=="trial")for(let a of (Array.isArray(v[1])?v[1]:v[1].factors))add(a[0]);records.push(v)}for(let n of targets)add(n);return records}return {proof,extract,stats}
}
function proveLargeTriple(rec,centers,exceptions,num){
 const ari=primeArithmetic(),engine=pockEngine(ari),m=BigInt(rec.m),f=[0n,1n];while(f.at(-1)<m*m+30n)f.push(f.at(-1)+f.at(-2));const usedI=new Set,usedJ=new Set,usedP=new Set,found=[];let tried=0;
 for(let h of [3,11,27]){let need=num,squares=[];for(let t=2;f[t]**2n<m*m+BigInt(h);t++)squares.push([t,f[t]**2n]);let cand=[];for(let i=2;i<f.length;i++){if(f[i]>m*m+BigInt(h))break;for(const [j,sq]of squares){const u=f[i]+sq,p=m*m+BigInt(h)-u;if(p<3n)break;if(p%2n!==1n||usedI.has(i)||usedJ.has(j)||p===m*m)continue;cand.push([i,j,p])}}
 // Spread both indices across the full positive domain and vary the p-1 factorization.
 let seed=Number(m%4294967296n);for(let j=cand.length-1;j>0;j--){seed=(Math.imul(seed,1664525)+1013904223)>>>0;let k=seed%(j+1);[cand[j],cand[k]]=[cand[k],cand[j]]}
 for(const [i,j,p]of cand){if(usedI.has(i)||usedJ.has(j)||usedP.has(String(p)))continue;if(ari.negative(p,2))continue;tried++;if(!engine.proof(p))continue;found.push({h,p:String(p),i,j});usedI.add(i);usedJ.add(j);usedP.add(String(p));if(--need===0)break}}
 return {m:rec.m,requested_per_input:num,witnesses:found,certificates:engine.extract(found.map(x=>x.p)),tried_probable:tried,stats:engine.stats}}

function possibleRepresentations(rec,ary,each){const m=BigInt(rec.m),f=[0n,1n];while(f.at(-1)<m*m+30n)f.push(f.at(-1)+f.at(-2));let hits=[],used=[new Set,new Set,new Set];for(const h of [3,11,27]){const threshold=m*m+BigInt(h),list=[];for(let j=2;f[j]*f[j]<threshold;j++)for(let i=2;f[i]+f[j]*f[j]<threshold;i++){let p=threshold-f[i]-f[j]*f[j];if(p>2n&&p%2n===1n&&p!==m*m)list.push([i,j,p])}
 let seed=Number(m%4294967296n);for(let j=list.length-1;j>0;j--){seed=(Math.imul(seed,1664525)+1013904223)>>>0;let k=seed%(j+1);[list[j],list[k]]=[list[k],list[j]]}
 let count=0;for(const [i,j,p]of list){if(used[0].has(i)||used[1].has(j)||used[2].has(String(p))||ary.negative(p,6))continue;used[0].add(i);used[1].add(j);used[2].add(String(p));hits.push({h,p:String(p),i,j});if(++count===each)break}if(count!==each)throw Error("too few probable candidates")}return {root:rec.m,certification:"pending",candidates:hits}}
function ellipticSearcher(ari,smallEngine,options={}){
 const {mod,pow,gcd,jac,inverse,strong}=ari,small=ari.primeSieve(options.trialLimit||50000).map(BigInt),proved=new Map,denied=new Set;
 const cm=[[3,0n],[4,1728n],[7,-3375n],[8,8000n],[11,-32768n],[12,54000n],[16,287496n],[19,-884736n],[27,-12288000n],[28,16581375n],[43,-884736000n],[67,-147197952000n],[163,-262537412640768000n]];
 const stats={search:0,cm_orders:0,prime_quotients:0,elliptic:0,minus:0,plus:0,small:0};
 function sqrtInt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
 function sqrtMod(a,n){a=mod(a,n);if(!a)return 0n;if(jac(a,n)!==1)return null;if(n%4n===3n)return pow(a,(n+1n)/4n,n);let s=0,u=n-1n;while(u%2n===0n){u/=2n;s++}let z=2n;while(jac(z,n)!==-1){if(z++>1000n)return null}let c=pow(z,u,n),t=pow(a,u,n),r=pow(a,(u+1n)/2n,n),m=s;while(t!==1n){let v=t,i=0;while(v!==1n&&i<m){v=v*v%n;i++}if(i===m)return null;const g=pow(c,1n<<BigInt(m-i-1),n);r=r*g%n;c=g*g%n;t=t*c%n;m=i}return r}
 function representation(n,d){const D=BigInt(d),sb=sqrtMod(-D,n);if(sb===null)return null;let b=sb;if((b+D)%2n)b+=n;let a=n,c=(b*b+D)/(4n*n),x=1n,y=0n;for(let iter=0;iter<2000;iter++){const den=2n*a,num=a-b;let k=num/den;if(num<0n&&num%den)k--;c+=b*k+a*k*k;b+=den*k;x-=k*y;if(a<=c){if(a!==1n)return null;const u=2n*x+b*y;return u*u+D*y*y===4n*n?[u<0n?-u:u,y<0n?-y:y]:null}[a,b,c]=[c,-b,a];[x,y]=[y,-x]}return null}
 function ords(n){let rows=[{m:n-1n,d:-1},{m:n+1n,d:1}];for(const [d,j]of cm){const rep=representation(n,d);if(!rep)continue;const [u,v]=rep;const traces=[u];if(d===3)traces.push((u+3n*v)/2n,(u-3n*v)/2n);if(d===4)traces.push(2n*v);for(const t of new Set(traces.flatMap(x=>[x,-x])))rows.push({m:n+1n-t,d,j})}return rows}
 function add(n,a,P,Q){if(P===null)return Q;if(Q===null)return P;const [x,y]=P,[u,v]=Q;let num,den;if(x===u){if((y+v)%n===0n)return null;if(y!==v)throw Error("non-field branch");num=3n*x*x+a;den=2n*y}else{num=v-y;den=u-x}const inv=inverse(den,n);if(!inv)throw Error("nonunit denominator");const m=mod(num*inv,n),z=mod(m*m-x-u,n);return[z,mod(m*(x-z)-y,n)]}
 function times(n,a,k,P){let Q=null;for(const bit of k.toString(2)){Q=add(n,a,Q,Q);if(bit==="1")Q=add(n,a,Q,P)}return Q}
 function curves(n,j){if(!j)return Array.from({length:20},(_,i)=>[0n,BigInt(i+1)]);if(j===1728n)return Array.from({length:14},(_,i)=>[BigInt(i+1),0n]);let t=2n;while(jac(t,n)!==-1)t++;const k=mod(j*inverse(1728n-j,n),n),a=3n*k%n,b=2n*k%n;return [[a,b],[a*t*t%n,b*t*t*t%n]]}
 function findPoint(n,row,q){for(const [a,b]of curves(n,row.j)){if(gcd(4n*a*a*a+27n*b*b,n)!==1n)continue;for(let x=1n;x<=18n;x++){const y=sqrtMod(x*x*x+a*x+b,n);if(y===null||!y)continue;const Q=times(n,a,row.m/q,[x,y]);if(Q!==null&&times(n,a,q,Q)===null)return{curve:[String(a),String(b),String(Q[0]),String(Q[1]),String(q)]};break}}return null}
 function certPlus(n,q){for(let t=3n;t<=65n;t++){if(jac(t*t-4n,n)!==-1)continue;function pw(e){let a=1n,b=0n;for(const c of e.toString(2)){let x=mod(a*a-b*b,n),y=mod(2n*a*b+t*b*b,n);if(c==="1"){a=mod(-y,n);b=(x+t*y)%n}else{a=x;b=y}}return[a,b]}const [x,y]=pw(n+1n),[a,b]=pw((n+1n)/q);if(x===1n&&!y&&gcd(gcd(n,a-1n),b)===1n)return{trace:String(t),factors:[[String(q),1]]}}return null}
 function secondaryFactor(n) {
   for(const seed of [1n,3n,17n]){let y=2n,r=1,g=1n,x=0n,ys=0n,remaining=60000;
     while(g===1n&&remaining>0){x=y;for(let i=0;i<r;i++)y=(y*y+seed)%n;for(let k=0;k<r&&g===1n;k+=64){ys=y;let product=1n;for(let i=0;i<Math.min(64,r-k);i++){y=(y*y+seed)%n;product=product*mod(x-y,n)%n}g=gcd(product,n)}remaining-=2*r;r*=2}
     if(g===n){for(let i=0;i<128;i++){ys=(ys*ys+seed)%n;g=gcd(x-ys,n);if(g>1n)break}}
     if(g>1n&&g<n)return g
   }return 0n
 }
 function largeFactor(n,cut){
   for(let i=0;i<4&&n>cut;i++){if(strong(n,2n)&&strong(n,3n))return n;const d=secondaryFactor(n);if(!d)return 0n;const e=n/d;n=e>d?e:d}return 0n
 }
 function find(n,depth=0){const s=String(n);if(proved.has(s))return true;if(denied.has(s)||depth>(options.depth||42))return false;stats.search++;
 if(n.toString().length<=(options.smallDigits||33)&&smallEngine.proof(n)){for(const row of smallEngine.extract([n]))proved.set(row[0],row);stats.small++;return true}
 if(!strong(n,2n)||!strong(n,3n))return false;
 let rows=ords(n);stats.cm_orders+=rows.length;const cut=(sqrtInt(sqrtInt(n))+2n)**2n,poss=[];for(const row of rows){let m=row.m;if(m<=0n)continue;for(const p of small){if(p*p>m)break;while(m%p===0n)m/=p}if(m<=cut)continue;if(!strong(m,2n)||!strong(m,3n))m=largeFactor(m,cut);if(m<=cut||m>=n)continue;stats.prime_quotients++;poss.push([m,row])}poss.sort((x,y)=>x[0]<y[0]?-1:x[0]>y[0]?1:x[1].d-y[1].d);
 for(const [q,row]of poss){if(!find(q,depth+1))continue;let cert;if(row.d===-1){for(let a=2n;a<30n;a++)if(pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/q,n)-1n,n)===1n){cert=[[String(q),1,String(a)]];break}if(cert)stats.minus++}else if(row.d===1){cert=certPlus(n,q);if(cert)stats.plus++}else{cert=findPoint(n,row,q);if(cert)stats.elliptic++}if(cert){proved.set(s,[s,cert]);return true}}
 denied.add(s);return false}
 function extract(targets){const done=new Set,rows=[];function rec(s){s=String(s);if(done.has(s))return;done.add(s);const row=proved.get(s);if(!row)throw Error("no proof for "+s);const c=row[1];if(c!=="trial"){if(c.curve)rec(c.curve[4]);else for(const [q]of (c.factors||c))rec(q)}rows.push(row)}for(const n of targets)rec(n);return rows}
 return {find,extract,stats,ords,representation,sqrtMod,times,sqrtInt}
}
module.exports={primeArithmetic,pockEngine,possibleRepresentations,ellipticSearcher};
