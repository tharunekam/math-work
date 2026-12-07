import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const packet=JSON.parse(readFileSync(new URL('certificate.json',import.meta.url),'utf8'));

function gusic(v0){
 const v=BigInt(v0),D=8n+10n*v-v*v,F=v**4n+76n*v*v+64n,G=5n*v*v-2n*v-40n,H=v*v-4n*v-8n;
 const vals=[-1n,2n,3n,D,v-4n,v+2n,F,v,G,H,v-6n,3n*v+4n];if(vals.some(x=>!x))return null;
 const groups=[[3,4,5,6,7,8],[3,4,5,6,9,10,11],[3,7,8,9,10,11]];
 const primes=[];for(let p=5;p<=500;p+=2){let isp=true;for(let k=3;k*k<=p;k+=2)if(p%k===0)isp=false;if(isp)primes.push(p);}
 const witnesses=groups.map(group=>{const columns=[0,1,2,...group],basis=[],w=[];
  for(const p of primes){const P=BigInt(p),sq=new Set;for(let a=1;a<p;a++)sq.add(a*a%p);let mask=0,ok=true;for(const[j,i]of columns.entries()){const t=Number((vals[i]%P+P)%P);if(!t){ok=false;break;}if(!sq.has(t))mask|=1<<j;}
   if(!ok)continue;let u=mask;for(let j=0;j<columns.length;j++)if(u>>j&1){if(basis[j])u^=basis[j];else{basis[j]=u;w.push([p,mask]);break;}}if(w.length===columns.length)break;
  }return w;
 });if(witnesses.some((w,i)=>w.length!==groups[i].length+3))return null;
 const P=6n*D*(v-4n)*(v+2n)*F,Q=4n*D*v*G*G,roots=[0n,P,Q].sort((a,b)=>a<b?-1:1);
 return {v:String(v),values:vals.map(String),witnesses,roots:[roots[1]-roots[0],roots[2]-roots[0]].map(String)};
}

function splitSelmer(P,Q) {
 const p=BigInt(P),q=BigInt(Q),roots=[0n,p,q],places=new Set([2n]);
 function factor(n){const f=[];for(let k=2n;k*k<=n;k+=k===2n?1n:2n){if(n%k)continue;let e=0;while(n%k===0n){n/=k;e++;}f.push([k,e]);}if(n>1n)f.push([n,1]);return f;}
 for(const v of [p,q,q-p])for(const[k]of factor(v))places.add(k);
 const primes=[...places].sort((a,b)=>a<b?-1:1),units=[-1n,...primes],n=units.length,global=[],cert=[],tors=[[p*q,-p],[p,p*(p-q)],[q,q-p]];
 function mod(x,m){x%=m;return x<0n?x+m:x;}
 function pow(a,k,m){a=mod(a,m);let v=1n;while(k){if(k%2n)v=v*a%m;a=a*a%m;k/=2n;}return v;}
 function push(basis,m){let u=m;while(u){const j=u.toString(2).length-1;if(!basis[j]){basis[j]=u;return true;}u^=basis[j];}return false;}
 function count(b){return b.filter(x=>x!==undefined).length;}
 for(const l of [0n,...primes]){
  const dim=l===0n?1:l===2n?3:2,max=l===0n?1:l===2n?3:2,local=[],witness=[],cache=new Map;
  function sign(x){if(!x)throw Error('zero loc');if(l===0n)return x<0n?1:0;let t=0;while(x%l===0n){x/=l;t^=1;}if(l===2n){const r=Number(mod(x,8n));return t+2*([0,0,0,3,0,2,0,1][r]);}const u=mod(x,l);let s=cache.get(u);if(s===undefined){s=pow(u,(l-1n)/2n,l)===1n?0:2;cache.set(u,s);}return t+s;}
  function insert(u,v,mark){if(push(local,BigInt(sign(u)+(sign(v)<<dim))))witness.push(mark);}
  for(let i=0;i<tors.length;i++)insert(...tors[i],['T',i]);if(l!==0n&&count(local)<max){
   search:for(let dPow=0;dPow<=2;dPow++){const d=l**BigInt(dPow);for(let e=0;e<=28;e++){const z=l**BigInt(e);for(let center=0;center<3;center++)for(let t=1;t<=50;t++)for(const s of [-1n,1n]){const x=roots[center]*d*d+s*BigInt(t)*z,ns=roots.map(r=>x-r*d*d);if(ns.some(u=>!u))continue;if((sign(ns[0])^sign(ns[1])^sign(ns[2]))!==0)continue;insert(ns[0],ns[1],[String(x),String(d)]);if(count(local)===max)break search;}}}
  }if(count(local)!==max)throw Error('local image '+l);
  const maps=units.map(sign);const ls=local.filter(x=>x!==undefined).map(Number);
  function par(x){let d=0;while(x){x&=x-1;d^=1;}return d;}
  for(let w=1;w<(1<<(2*dim));w++){if(ls.some(v=>par(w&v)))continue;let row=0n;for(let j=0;j<n;j++){if(par(w&maps[j]))row|=1n<<BigInt(j);if(par(w&(maps[j]<<dim)))row|=1n<<BigInt(j+n);}push(global,row);}
  cert.push({p:String(l),witness});
 }
 return {p:String(p),q:String(q),support:primes.map(String),constraints:count(global),rankUpper:2*n-count(global)-2,localWitnesses:cert};
}

function saddArithmetic(roots){
 function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
 function root(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}}
 function normal(x,y,z){if(z<0n){z=-z;y=-y;}const v=gcd(x,z*z),d=root(v);if(d*d!==v||y%(d*v))throw Error('cancellation');return [x/v,y/(d*v),z/d];}
 const [r,p,q]=roots,A=-p-q,B=p*q;
 function add(P,Q){if(!P||!Q)return P||Q;const[x,y,z]=P,[u,v,w]=Q,s=x*w*w,t=u*z*z,a=y*w**3n,b=v*z**3n;let n,h,Z,X,Y;if(s===t){if(a===-b)return null;n=3n*x*x+2n*A*x*z*z+B*z**4n;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z*z);Y=n*(x*h*h-X)-y*h**3n;}else{n=b-a;h=t-s;Z=h*z*w;X=n*n-h*h*(s+t+A*z*z*w*w);Y=n*(s*h*h-X)-a*h**3n;}return normal(X,Y,Z);}
 function shift(P,j){const e=roots[j];if(!P)return[e,1n];const[x,,z]=P,d=z*z,h=x-e*d;if(!h)return null;const n=e*h+d*(e-roots[(j+1)%3])*(e-roots[(j+2)%3]);return h>0n?[n,h]:[-n,-h];}
 return {gcd,root,add,shift};
}

function specHeights(data,arith){
 const p=BigInt(data.p),q=BigInt(data.q),g=data.gens.map(P=>P.map(BigInt)),roots=[0n,p,q],{gcd,add}=arith(roots),bits=n=>BigInt(n.toString(2).length),res=256n*(p*q*(q-p))**4n,Cm=bits(res)+2n*bits(q),Cp=bits((1n+p*q)**2n)+4n;
 function height(P){let N=P[0],d=P[2]**2n;for(let i=0;i<6;i++){const f=(N*N-p*q*d*d)**2n,h=4n*N*d*(N-p*d)*(N-q*d),v=gcd(f,h);N=f/v;d=h/v;if(d<0n){N=-N;d=-d;}}const a=N<0n?-N:N,b=bits(a>d?a:d),M=1000000n,E=100000000n;return [Number(((b-1n)*3n*69314718n-Cm*E)*M/(24576n*E)-1n),Number((b*3n*69314719n+Cp*E)*M/(24576n*E)+1n)];}
 const h=g.map(height),box=[];for(let i=0;i<g.length;i++)for(let j=i;j<g.length;j++){if(i===j){box.push([i,j,...h[i]]);continue;}const v=height(add(g[i],g[j]));box.push([i,j,Math.floor((v[0]-h[i][1]-h[j][1])/2)-1,Math.ceil((v[1]-h[i][0]-h[j][0])/2)+1]);}return{box,height};
}

function smallFactors(){return {factor(n){const f=new Map();for(let d=2n;d*d<=n;d+=d===2n?1n:2n){let e=0;while(n%d===0n){e++;n/=d;}if(e)f.set(d,e);}if(n>1n)f.set(n,1);return f;}};}

function minSpec(data,arith,factory){
 const p=BigInt(data.p),q=BigInt(data.q),K=2n**6n*3n**4n*37n**6n*73n**4n,{root,gcd}=arith([0n,p,q]),gap=q-p,engine=factory();
 const max=2n**35n*K*q*q/(gap*gap);
 let top=1n<<BigInt(Math.ceil(max.toString(2).length/3));for(;;){const s=(2n*top+max/(top*top))/3n;if(s>=top)break;top=s;}while((top+1n)**3n<=max)top++;while(top**3n>max)top--;
 const Dmax=root(top/q),hits=[],gf=engine.factor(gap);let count=0;for(let D=1n;D<=Dmax;D++){const facts=new Map(gf);for(const[l,e]of engine.factor(D))facts.set(l,(facts.get(l)||0)+2*e);const ds=[1n];for(const[l,e]of facts){const n=ds.length;let v=1n;for(let i=0;i<e;i++){v*=l;for(let j=0;j<n;j++)ds.push(ds[j]*v);}}const val=gap*D*D;for(const u of ds){const v=val/u;if(v<u)continue;count++;if((v-u)%2n)continue;const c=(v-u)/2n,N=q*D*D+c*c;if(N>top)continue;const z=root(N);if(z*z===N&&gcd(z,D)===1n)hits.push([String(N),String(D)]);}}
 return{K:String(K),maxN:String(top),maxD:String(Dmax),count,hits};
}

function oddSaturation(data){
 const {p:p0,q:q0}=data,gens=data.gens.map(p=>p.map(BigInt)),P=BigInt(p0),Q=BigInt(q0),out={};for(const ell of[3,5,7]){const basis=[],rows=[];for(let l=5;l<=4000&&rows.length<3;l+=2){let prime=true;for(let d=3;d*d<=l;d+=2)if(l%d===0)prime=false;if(!prime||l===ell)continue;const pp=Number(P%BigInt(l)),qq=Number(Q%BigInt(l));if(!pp||!qq||pp===qq)continue;
   const mod=(x,m)=>((x%m)+m)%m;function inv(a,p){let v=1,n=p-2;while(n){if(n%2)v=v*a%p;a=a*a%p;n=Math.floor(n/2);}return v;}
   const squares=new Uint16Array(l);for(let a=0;a<l;a++)squares[a*a%l]++;let order=1;for(let x=0;x<l;x++)order+=squares[mod(x*(x-pp)%l*(x-qq),l)];if(order%ell||order%(ell*ell)===0)continue;
   function add(a,b){if(!a||!b)return a||b;const[x,y]=a,[u,v]=b;if(x===u&&mod(y+v,l)===0)return null;const m=x===u?mod((3*x*x-2*(pp+qq)*x+pp*qq)*inv(2*y%l,l),l):mod((v-y)*inv(mod(u-x,l),l),l);const z=mod(m*m+pp+qq-x-u,l);return[z,mod(m*(x-z)-y,l)];}
   function mult(n,P){let R=null;while(n){if(n%2)R=add(R,P);P=add(P,P);n=Math.floor(n/2);}return R;}
   const flags=gens.map(([x,y,z])=>{const iz=inv(Number(z%BigInt(l)),l),xx=mod(Number(x%BigInt(l))*iz%l*iz,l),yy=mod(Number(y%BigInt(l))*iz%l*iz%l*iz,l);return mult(order/ell,[xx,yy]);});
   const first=flags.find(v=>v);if(!first)continue;const log=new Map([['O',0]]);let R=null;for(let j=1;j<ell;j++){R=add(R,first);log.set(R.join('/'),j);}const v=flags.map(P=>log.get(P?.join('/')||'O'));if(v.some(w=>w===undefined))continue;const w=v.slice();for(const r of basis){const u=w[r.j];for(let i=0;i<3;i++)w[i]=mod(w[i]-u*r.v[i],ell);}const j=w.findIndex(u=>u!==0);if(j<0)continue;const iz=inv(w[j],ell);basis.push({j,v:w.map(x=>x*iz%ell)});rows.push({reductionPrime:l,order,row:v});
  }if(rows.length!==3)throw Error('odd reduction unresolved '+ell);out[ell]=rows;}return out;
}

function kummerWitness(p,q,gs){const pairs=[[p*q,-p],[p,p*(p-q)],...gs.map(([x,,z])=>[x,x-p*z*z])];const basis=[],ww=[];for(let l=5;l<8000&&ww.length<pairs.length;l+=2){let prime=true;for(let k=3;k*k<=l;k+=2)if(l%k===0)prime=false;if(!prime)continue;const sq=new Set;for(let i=1;i<l;i++)sq.add(i*i%l);for(let j=0;j<2;j++){let v=0,valid=true;for(const[i,uv]of pairs.entries()){const n=Number((uv[j]%BigInt(l)+BigInt(l))%BigInt(l));if(!n){valid=false;break;}if(!sq.has(n))v|=1<<i;}if(!valid)continue;const orig=v;for(let k=0;k<pairs.length;k++)if(v>>k&1){if(basis[k])v^=basis[k];else{basis[k]=v;ww.push([l,j,orig]);break;}}}}return ww;}
function evaluation(coefficients,v){return coefficients.reduceRight((u,c)=>u*v+BigInt(c),0n);}
for(let n=-14;n<=14;n++) {
  const v=BigInt(n), D=8n+10n*v-v*v, N=v*v-6n*v-8n;
  const G=5n*v*v-2n*v-40n,F=v**4n+76n*v*v+64n,H=v*v-4n*v-8n;
  const p=6n*D*(v-4n)*(v+2n)*F,q=4n*D*v*G*G;
  assert.equal(q-p,2n*D*D*H*(v-6n)*(3n*v+4n));
  assert.equal(4n*(v*v+8n)**2n,33n*N*N+46n*N*D+17n*D*D);
  const sections=[[0n,D**3n],[v*v+2n*v-56n,evaluation([18432,-7680,4224,-288,-336,48],v)],[4n*N+D,4n*(2n*N+D)*(3n*N+D)*(4n*N+3n*D)]];
  for(const [x,y]of sections) assert.equal(y*y,(D+x)*(D*D+G*x)*(D**3n+F*x));
  if(n===-7) {
    const specialized=sections.map(([x,y])=>[String((G*F*(D+x)-p)/9n),String(G*F*y/27n),'1']);
    assert.deepEqual(specialized,packet.specialization.gens);
  }
}

const sg=packet.specialization;
const [p,q]=[sg.p,sg.q].map(BigInt),gs=sg.gens.map(P=>P.map(BigInt));
const sample=gusic(-7);
assert.deepEqual(sample,packet.vectors);
assert.deepEqual(sample.roots.map(r=>String(BigInt(r)/9n)),[sg.p,sg.q]);
for(const [x,y,z]of gs) assert.equal(y*y,x*(x-p*z*z)*(x-q*z*z));
assert.deepEqual(splitSelmer(p,q),packet.selmer);
assert.equal(packet.selmer.rankUpper,3);
assert.deepEqual(kummerWitness(p,q,gs),packet.even);
assert.equal(packet.even.length,5);
const heights=specHeights(sg,saddArithmetic);
assert.deepEqual(heights.box,packet.gram);
assert.deepEqual(minSpec(sg,saddArithmetic,smallFactors),packet.minimum);
assert.deepEqual(packet.minimum.hits,[['203718529','2']]);
const N=203718529n,d=2n,{root}=saddArithmetic([0n,p,q]);
const y=root(N*(N-p*d*d)*(N-q*d*d));
assert.equal(y*y,N*(N-p*d*d)*(N-q*d*d));
assert.deepEqual(heights.height([N,y,d]),packet.doubleHeight);
assert.ok(packet.doubleHeight[0]>4000000);
const diag=heights.box.filter(z=>z[0]===z[1]).map(z=>BigInt(z[3]));
assert.ok(36n*10000n*diag.reduce((a,b)=>a*b)<64n*314n*314n*10n**18n);
assert.deepEqual(oddSaturation(sg),packet.odd);
console.log(JSON.stringify({parameter:-7,rank:3,maximumIndex:7,minimumGreaterThan:1,oddPrimes:[3,5,7],numberOfRationalTorsionPoints:4}));
