'use strict';
const {model,plus,minus,mul,scale,eq,sign,words,h,matmul,S,Si,T,I,matrix,directShares}=require('./signed-transport-arithmetic.cjs');
const read=p=>JSON.parse(require('node:fs').readFileSync(require('node:path').join(__dirname,p),'utf8'));
function calibrated(k,small,cert) {
 const F=[0n,1n];while(F.length<=k+3)F.push(F.at(-1)+F.at(-2));
 if(k<=6){const row=cert.small[k-1];return {n:F[k+2],m:F[k+3],units:BigInt(row.den),get:w=>[BigInt(row.shares[w]),0n]};}
 const raw=directShares(k,small),V=cert.contexts,den=BigInt(cert.den),unit=[raw.units*den,0n];
 const base=w=>plus(scale(raw.get(w),den),[raw.units*BigInt(cert.matrix[V.indexOf(w.slice(0,4))][V.indexOf(w.slice(-4))]),0n]);
 const B=minus(unit,base('1'+'0'.repeat(k)));
 return {n:raw.n,m:raw.m,units:unit[0],get:w=>w.split('1').length===2?plus(base(w),B):base(w)};
}
function checkOrders(k,small,cert){
 const a=calibrated(k,small,cert),unit=[a.units,0n],V=words(k),E=words(k+1),load=new Map(V.map(w=>[w,[0n,0n]])),z='0'.repeat(k);
 const av=a.get(z+'1');if(!eq(a.get('1'+z),unit)||!eq(scale(av,a.n),scale(unit,a.m-a.n)))throw Error('forced axis endpoints');
 for(const w of E){const v=a.get(w),p=w.slice(0,-1),s=w.slice(1);
 if(sign(v)<0||sign(minus(unit,v))<0)throw Error('base capacity '+k+' '+w);
 if(w.split('1').length===2&&sign(minus(v,av))<0)throw Error('lower single-rotation bound');
 if(w.startsWith('00')&&!/^0*$|^0*1$/.test(w)&&sign(minus(a.get('1'+s),v))<0)throw Error('incoming order');
 load.set(p,plus(load.get(p),v));load.set(s,plus(load.get(s),minus(unit,v)));
 }
 if(![...load.values()].every(x=>eq(scale(x,a.n),scale(unit,a.m))))throw Error('unbalanced');
 return E.length;
}function certifyLimit(cert) {
 const D=10n**12n;
 const divLo=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),divHi=(a,b)=>-divLo(-a,b);
 const rat=(a,b=1)=>[divLo(BigInt(a)*D,BigInt(b)),divHi(BigInt(a)*D,BigInt(b))];
 const add=([a,b],[c,d])=>[a+c,b+d],neg=([a,b])=>[-b,-a],sub=(x,y)=>add(x,neg(y));
 const prod=([a,b],[c,d])=>{const t=[a*c,a*d,b*c,b*d].sort((x,y)=>x<y?-1:x>y?1:0);return [divLo(t[0],D),divHi(t[3],D)];};
 const pow=(x,n)=>{let z=rat(1);for(let i=0;i<n;i++)z=prod(z,x);return z;};
 const q=[618033988749n,618033988750n],I=rat(1),Z=rat(0),
 th=sub(I,q),ph=add(I,q),eta=neg(th),c=rat(7,20),U=prod(rat(1,5),add(I,prod(rat(2),q))),
 b=sub(sub(I,c),prod(q,U)),H=x=>x==='0'?ph:I,invH=x=>x==='0'?q:I;
 if(q[0]*q[0]+D*q[0]>=D*D||q[1]*q[1]+D*q[1]<=D*D)throw Error('q enclosure');
 const E=prod(rat(20),pow(rat(5,8),37));if(E[1]>=rat(1,100000)[0]||pow(th,17)[1]>=rat(1,100000)[0])throw Error('analytic errors');
 const V=cert.contexts,C=cert.matrix,get=(p,t)=>rat(C[V.indexOf(p)][V.indexOf(t)],cert.den),cw=w=>get(w.slice(0,4),w.slice(-4));
 let min=D,cases=0;const check=(v,label)=>{cases++;if(v[0]<=rat(1,1000)[1])throw Error('insufficient analytic margin '+label+' '+v);if(v[0]<min)min=v[0];};
 const hi=get('1000','0000');if(C[V.indexOf('1000')][V.indexOf('0000')]!==C[V.indexOf('0000')][V.indexOf('0001')])throw Error('pure circulation mismatch');
 check(sub(b,hi),'remaining shift');
 for(const p of V)for(const t of V){
  let row=0,col=0;
  for(const x of ['0','1'])if(t.at(-1)!=='1'||x!=='1')row+=C[V.indexOf(p)][V.indexOf(t.slice(1)+x)];
  for(const x of ['0','1'])if(p[0]!=='1'||x!=='1')col+=C[V.indexOf(x+p.slice(0,-1))][V.indexOf(t)];
  if(row!==col)throw Error('context circulation');
  let W=[0n,D];for(const x of t.slice(0,-1))W=sub(invH(x),prod(th,W));
  let z=prod(prod(q,H(t.at(-1))),add(prod(c,H(p[0])),prod(p[0]==='0'?neg(th):q,W)));
  z=add(z,get(p,t));check(z,'base lower');check(sub(I,z),'base upper');
  if(p[0]==='0'){
   const gap=prod(prod(q,H(t.at(-1))),sub(W,prod(c,q)));
   check(add(gap,sub(get('1'+p.slice(0,-1),t),get('0'+p.slice(0,-1),t))),'generic incoming');
  }
 }
 for(let i=1;i<=4;i++)for(let t=0;t<=8;t++){
  if(i<4&&t<8)continue;
  const w='0'.repeat(i)+'1'+'0'.repeat(t+1),rad=pow(th,8)[1];
  const v=add(U,prod(th,t===8?[-rad,rad]:pow(eta,t)));
  const z=sub(prod(c,ph),prod(th,v)),l=add(add(z,cw(w)),sub(b,hi));
  check(sub(l,q),'single lower');check(sub(I,l),'single upper');
  if(i>=2){
   const gap=sub(v,prod(c,q));
   check(sub(add(gap,sub(cw('1'+w.slice(1)),cw(w))),sub(b,hi)),'single incoming');
  }
 }
 return {cases,minMarginNumerator:min.toString(),scale:D.toString()};
}function actual(n,small,cert){
 const positive=model(n,'p'),negative=model(n,'m'),signed=model(n,'p',true),pref={p:positive,m:negative};
 const mod=x=>(x%n+n)%n,sk=x=>signed.key(x.map(mod));
 const rank=x=>signed.seen.get(sk(x)).length,far=x=>rank(matmul(Si,x)),m=n/2;
 let A=-1;for(let j=0;j<=m;j++){if(rank(T(j).map(v=>-v))!==j+2)break;A=j;}
 const physical=Array.from({length:signed.queue.at(-1).w.length+2},()=>new Set());
 for(const {m:x,w} of signed.queue)if(far(x)===w.length+1)physical[w.length].add(sk(x));
 const maxD=Math.max(...signed.queue.slice(-20).map(v=>v.w.length)),results=[];
 for(let d=3;d<=maxD;d++){
   const k=d-2,shares=d<=A+1?calibrated(k,small,cert):directShares(k,small),unit=[shares.units,0n],a=shares.get('0'.repeat(k)+'1');
   const child=new Map(),parent=new Map();
   const give=(x,y,z,mu)=>{
    if(sign(z)<0)throw Error('negative');if(!sign(z))return;
    const ix=sk(x),iy=sk(y);
    if(!physical[d].has(ix)||!physical[d-1].has(iy))throw Error('nonphysical '+[n,d,ix,iy]);
    const steps=[S,Si,T(1),T(-1)],neighbors=steps.flatMap(j=>[sk(matmul(j,y)),sk(matmul(y,j)),sk(matmul(matmul(matmul(S,j),Si),y))]);
    if(!neighbors.includes(ix))throw Error('illegal physical incidence '+[n,d,ix,iy]);
    const v=scale(z,BigInt(2/mu));child.set(ix,plus(child.get(ix)||[0n,0n],v));parent.set(iy,plus(parent.get(iy)||[0n,0n],v));
   };
   if(d<=A)for(const e of [1,-1])give(T(e*d),T(e*(d-1)),unit,d===m?2:1);
   if(d-1<=A)for(const e of [1,-1])give(matmul(Si,T(e*(d-1))),matmul(Si,T(e*(d-2))),unit,d-1===m?2:1);
   for(const e of [1,-1]){const letter=e===1?'p':'m';
    for(const {m:mat,w} of pref[letter].queue){
     if(w.length!==d||w[0]!==letter||!w.includes('s'))continue;
     const id=positive.key(mat),mu=Number(positive.seen.get(id)[0]==='p')+Number(negative.seen.get(id)[0]==='m');
     const bits=[...w.slice(1)].map(c=>c==='s'?'1':'0'),cnt=bits.filter(x=>x==='1').length;
     for(const sig of [1,-1]){
      const x=matrix(bits,e,sig);
      const share=shares.get(bits.join(''));
      const wgt=d<=A+1&&cnt===1&&sig===-1?minus(share,a):share;
      const pr=bits.at(-1)==='1'&&cnt===1?T(e*(d-1)):matrix(bits.slice(0,-1),e,sig);
      give(x,pr,wgt,mu);
      const y=bits[0]==='0'||(d<=A+1&&cnt===1&&sig===-1)?matmul(T(-e),x):matmul(matmul(matmul(S,T(e)),Si),x);
      give(x,y,minus(unit,wgt),mu);
     }
    }
   }
   if(child.size!==physical[d].size||![...child.values()].every(v=>eq(v,scale(unit,2n))))throw Error('not a unit allocation on every child '+[n,d,A,child.size,physical[d].size]);
   for(const [key,v] of parent)if(sign(minus(scale(v,shares.n),scale(unit,2n*shares.m)))>0)throw Error('overcapacity '+[n,d,A,key]);
   results.push([d,child.size,parent.size]);
 }
 return {n,A,layers:results.length,children:results.reduce((t,v)=>t+v[1],0),antipode:A===m};
}

const small=read('small-allocations.json'), cert=read('signed-context-certificate.json');
console.log(JSON.stringify(certifyLimit(cert)));
for(let k=1;k<=17;k++)checkOrders(k,small,cert);
const levels=process.argv.slice(2).map(Number);
for(const n of levels.length?levels:Array.from({length:31},(_,i)=>2*i+4))console.log(JSON.stringify(actual(n,small,cert)));
