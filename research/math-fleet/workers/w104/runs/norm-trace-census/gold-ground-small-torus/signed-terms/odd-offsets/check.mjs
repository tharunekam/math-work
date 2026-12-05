import fs from 'node:fs';
import assert from 'node:assert/strict';
const read=name=>fs.readFileSync(new URL(name,import.meta.url),'utf8');
function rationalPencil(j,k,pm,tau,delta,curved){
 const fm=(a,b)=>((b&1)?a:0)^((b&2)?[0,2,3,1][a]:0);
 const tbl=Array.from({length:64},()=>new Uint8Array(64));
 for(let a=0;a<64;a++)for(let b=0;b<64;b++){let c=[0,0,0,0,0];for(let i=0;i<3;i++)for(let l=0;l<3;l++)c[i+l]^=fm((a>>(2*i))&3,(b>>(2*l))&3);for(let e=4;e>=3;e--)c[e-3]^=fm(c[e],2);tbl[a][b]=c[0]+4*c[1]+16*c[2]}
 const mt=(a,b)=>tbl[a][b],exp=Array.from({length:64},()=>new Uint8Array(64));for(let a=0;a<64;a++){exp[a][0]=1;for(let e=1;e<64;e++)exp[a][e]=mt(a,exp[a][e-1]);if(a&&exp[a][63]!==1)throw Error('GF64')}
 const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a};const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)^(b[i]||0)));
 const sc=(c,a)=>trim(a.map(e=>mt(e,c)));function mul(a,b){let v=Array(a.length+b.length).fill(0);for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)if(b[j])v[i+j]^=mt(a[i],b[j]);return trim(v)}
 const sq=a=>{let v=[];for(let i=0;i<a.length;i++){v.push(mt(a[i],a[i]));if(i<a.length-1)v.push(0)}return trim(v)};
 function pow(a,e){let r=[1];while(e){if(e%2)r=mul(r,a);a=sq(a);e=Math.floor(e/2)}return r}
 function div(a,b){let r=a.slice(),v=[],u=exp[b.at(-1)][62];while(r.length>=b.length){let k=r.length-b.length,z=mt(r.at(-1),u);v[k]=z;for(let i=0;i<b.length;i++)r[k+i]^=mt(z,b[i]);trim(r)}return Array.from({length:v.length},(_,i)=>v[i]||0)}
 function translate(p,x){let z=Array(p.length).fill(0);for(let h=0;h<p.length;h++)if(p[h]){for(let e=h;;e=(e-1)&h){let n=h-e,t=n===0?1:x?exp[x][n%63]:0;z[e]^=mt(p[h],t);if(e===0)break}}return trim(z)}
 const conj=a=>a.map(x=>mt(x,x));const w=[2,1];let t=curved?add(pow(w,3),[2]):w,g=conj(t);const H=2**(k+1),z=pow(t,4),cc=pm===1?2:3;
 let B=curved?[tau^cc^1^delta,1]:[tau^cc^delta];B=add(add(B,t),sq(t));for(let h=1;h<=H;h*=2)B=add(B,pow(g,h));
 let h0=[],h1=[1];for(let a=1;a<j;a++){let u=add(h1,mul(z,h0));h0=h1;h1=u}
 let P=add(mul(z,h0),mul(B,h1)),D=pow(g,H);
 if(j<=5)P=mul(P,pow(t,2*(5-j)));else D=mul(D,pow(t,2*(j-5)));
 const poly=div(P,D),pc=conj(poly),Pd=conj(P),Dd=conj(D);
 function principal(P,D,x){let b=translate(D,x),e=0;while(e<b.length&&!b[e])e++;if(!e)return [];if(e===b.length)throw Error('zero denominator');let n=translate(P,x),ans=[],iv=exp[b[e]][62];for(let i=0;i<e;i++){let t=n[i]||0;for(let h=1;h<=i;h++)t^=mt(b[e+h]||0,ans[i-h]);ans[i]=mt(iv,t)}return [0,...ans.reverse()]}
 let pools=[];for(let x=0;x<64;x++){let a=principal(P,D,x),b=principal(Pd,Dd,x);if(a.length||b.length)pools.push([a,b])}
 function reduce(v){let r=v.slice();for(let i=r.length-1;i>0;i--)if(r[i]&&i%2===0){r[i/2]=(r[i/2]||0)^exp[r[i]][32];r[i]=0}return trim(r)}
 let A=0,rank=0,E=0,phases=[];for(let ep=0;ep<2;ep++)for(let lam=0;lam<4;lam++){const bar=mt(lam,lam);let q=add(sc(lam,poly),sc(bar,pc));if(ep)q=add(q,curved?[0,0,0,1]:[0,1]);let rr=reduce(q);const constant=rr[0]||0;if(constant>1)throw Error('not binary');if(rr.length)rr[0]=0;trim(rr);let inf=rr.length?rr.length-1:0,poles=[];if(inf)poles.push(inf);
 for(let [p1,p2] of pools){let r=reduce(add(sc(lam,p1),sc(bar,p2)));if(r.length)poles.push(r.length-1)}
 let sign=ep*tau^(lam>=2?1:0)^constant;if(!poles.length)A+=sign?-1:1;else{rank+=poles.reduce((a,b)=>a+b+1,0)-2;E+=inf?0:1}phases.push([ep,lam,poles,sign])}
 return {j,k,pm,tau,delta,curved,A,rank,E,phases}
}
const selected=JSON.parse(read('pencil-bounds.json'));let counted=0;
for(let u=1;u<=63;u+=2){const chosen=selected[u],L=Math.ceil(Math.log2(6*(Math.max(u,5)+1)));assert.equal(chosen.length,4*(L+1));
 for(let k=-1;k<L;k++)for(const pm of [1,3])for(const delta of [0,1]){
  const row=chosen.find(r=>r.k===k&&r.pm===pm&&r.side===delta);assert(row);const x=rationalPencil(u,k,pm,row.tau,delta,row.curved);
  assert.deepEqual([x.A,x.rank,x.E],[row.A,row.B,row.E]);assert(x.A>=1&&x.rank<=1530*x.A&&x.E<=3);counted++;
 }}
assert.equal(counted,1136);
function verifyField(meta){
 const p=meta.p,m=p*2,B=2**p,mask=B-1,Q=1n<<BigInt(m),M=Q-1n,sh=BigInt(p),b=BigInt(B),bm=b-1n;
 const exp=new Uint32Array(2*mask),lg=new Uint32Array(B);
 let v=1;for(let i=0;i<mask;i++){if(i&&v===1)throw Error('short field cycle');exp[i]=exp[i+mask]=v;lg[v]=i;v*=2;if(v>=B)v^=meta.base_polynomial}assert.equal(v,1);
 const sm=(a,b)=>a&&b?exp[lg[a]+lg[b]]:0;
 function km(x,y){const a=Number(x&bm),b=Number(x>>sh),c=Number(y&bm),d=Number(y>>sh);return BigInt(sm(a,c)^sm(b,d))|(BigInt(sm(a,d)^sm(b,c)^sm(b,d))<<sh)}
 function lm(x,y){const a=x&M,e=x/Q,c=y&M,d=y/Q,f=km(e,d);return (km(a,c)^km(b,f))|(Q*(km(a,d)^km(e,c)^f))}
 function power(x,n){let r=1n;while(n){if(n&1n)r=lm(r,x);x=lm(x,x);n>>=1n}return r}
 const gcd=(a,b)=>b?gcd(b,a%b):a,rows=new Map();
 for(const line of read('p'+p+'.csv').trim().split('\n').slice(1)){const [d,y,...xs]=line.split(',').map(BigInt);
 assert(!rows.has(d));assert.equal(new Set(xs).size,6);assert(xs.every(x=>x>=0n&&x<Q*Q&&(power(x,d)^power(x^1n,d))===y));rows.set(d,true)}
 let used=new Set(),stat={nonunit:0,dyadic:0,nine:0,positive:0,physical:0};
 for(let u=1;u<=63;u+=2)for(let s=0;s<m;s++)for(let sign of [-1,1]){
  const r=(1n<<BigInt(s))+BigInt(sign*u),rb=(r%(Q+1n)+Q+1n)%(Q+1n);
  if(gcd(rb,Q+1n)!==1n){stat.nonunit++;continue}
  if(rb===9n||rb===Q+1n-9n){stat.nine++;continue}
  let rot=-1;for(let i=0;i<m;i++){const h=1n<<BigInt(i);if(rb===h||rb===Q+1n-h){rot=i;break}}
  if(rot>=0){const implicit=5n*(1n<<BigInt((m-rot)%m))%M;if(implicit===(1n+(1n<<BigInt(p+1)))%M){assert.equal(p,3);assert(rb===4n||rb===Q+1n-4n);stat.positive++}else stat.dyadic++;continue}
  const d=5n+M*((((r-5n)*(Q/2n))%(Q+1n)+Q+1n)%(Q+1n));assert(rows.has(d));used.add(d);stat.physical++;
 }
 assert.equal(used.size,rows.size);return stat;
}
let totals={nonunit:0,dyadic:0,nine:0,positive:0,physical:0};
for(const model of JSON.parse(read('models.json'))){const counts=verifyField(model);for(const k of Object.keys(totals))totals[k]+=counts[k]}
assert.deepEqual(totals,{nonunit:3798,dyadic:262,nine:111,positive:11,physical:11178});console.log(counted,totals);
