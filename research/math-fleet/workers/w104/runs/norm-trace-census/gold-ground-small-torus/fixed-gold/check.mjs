function goldPencil(b,r){
 if(!Number.isSafeInteger(b)||!Number.isSafeInteger(r)||r<1||!(r%2))throw Error('fixed exponents');
 let a=new Set(),h=new Set([0]);const toggle=(s,e)=>s.has(e)?s.delete(e):s.add(e);
 for(let j=1;j<r;j++){let t=new Set(h);for(let e of a)toggle(t,e+1);a=h;h=t}
 const odd=b%2!==0;let ex=[...h].map(i=>odd?(b-r)/2+i:b-r+2*i);
 const tr4=x=>(x===2||x===3)?1:0,square4=x=>[0,1,3,2][x];
 let kernel=[],poles=[],main=0,rank=0,missing=0;
 for(let eps=0;eps<2;eps++)for(let l=0;l<4;l++){let coeff=new Map();function add(e,c){let v=(coeff.get(e)||0)^c;if(v)coeff.set(e,v);else coeff.delete(e)}
 add(1,eps);for(let e of ex){let c=l;while(e!==0&&e%2===0){c=square4(c);e/=2}add(e,c)}
 let constant=coeff.get(0)||0;coeff.delete(0);let sign=(eps^tr4(l)^tr4(constant))?-1:1;
 let high=Math.max(0,...coeff.keys()),low=-Math.min(0,...coeff.keys());
 if(!coeff.size){kernel.push({eps,lambda:l,sign});main+=sign;continue}
 let n=(high?1:0)+(low?1:0),weight=high+low+n-2;
 rank+=weight;missing+=2-n;poles.push([eps,l,low,high,weight]);
 }
 return {b,r,main,kernel,rank,missing,poles}
}
function goldTraceTests(m,b,R){
 const q=2**m,M=q-1;let logs=new Uint32Array(q),exps=new Uint32Array(2*M),mod;
 for(mod=q+1;mod<2*q;mod+=2){let x=1,k=0;do{logs[x]=k;exps[k]=exps[k+M]=x;k++;x*=2;if(x>=q)x^=mod}while(x!==1&&k<M);if(k===M&&x===1)break}
 const mul=(x,y)=>x&&y?exps[logs[x]+logs[y]]:0,sq=x=>mul(x,x);const tr=x=>{let t=0;for(let i=0;i<m;i+=2){t^=x;x=sq(sq(x))}return t};
 const gcd=(a,b)=>b?gcd(b,a%b):a;let units=[];for(let r=1;r<=R;r+=2)if(gcd(r,q+1)===1)units.push(r);let open=new Set(units),resolved=[];
 for(let n=1;n<q&&open.size;n++){let a=tr(n);if((a^sq(a))!==1)continue;let hs=new Uint32Array(R+1);hs[1]=1;for(let r=2;r<=R;r++)hs[r]=hs[r-1]^mul(n,hs[r-2]);
  for(let r of open){let h=((b-r)*(q/2))%M;if(h<0)h+=M;let y=mul(exps[logs[n]*h%M],hs[r]);if(tr(y)===1){resolved.push([r,n,y]);open.delete(r)}}
 }
 return {m,b,R,mod,units:units.length,resolved,pending:[...open]}
}
function physicalTrace(t){
 const {m,mod,b}=t,q=2**m,M=q-1,exp=new Uint32Array(2*M),log=new Uint32Array(q);let u=1;
 for(let k=0;k<M;k++){log[u]=k;exp[k]=exp[k+M]=u;u*=2;if(u>=q)u^=mod}
 if(u!==1)throw Error('primitive modulus');const mul=(a,c)=>a&&c?exp[log[a]+log[c]]:0,sq=x=>mul(x,x);
 const as=new Int32Array(q),four=new Int32Array(q);as.fill(-1);four.fill(-1);let ker=[];
 for(let v=0;v<q;v++){let a=sq(v)^v,z=v;for(let j=0;j<Math.log2(b-1);j++)z=sq(z);z^=v;as[a]=v;four[z]=v;if(!z)ker.push(v)}
 const eta=as.findIndex(a=>a<0);if(ker.length!==4||eta<=0)throw Error('field kernels');
 function add(x,y){return ((x%q)^(y%q))+q*(Math.floor(x/q)^Math.floor(y/q))}
 function prod(x,y){let a=x%q,bb=Math.floor(x/q),c=y%q,e=Math.floor(y/q),ac=mul(a,c),vv=mul(bb,e);return (ac^mul(eta,vv))+q*(mul(a^bb,c^e)^ac)}
 function power(x,e){let y=1;while(e){if(e%2)y=prod(y,x);x=prod(x,x);e=Math.floor(e/2)}return y}
 return {m,mod,eta,rows:t.resolved.map(([r,n,y])=>{let rt=as[n^eta],w=four[y^1];if(rt<0||w<0)throw Error('lifting');let d=b+(q-1)*((((r-b)*(q/2))%(q+1)+q+1)%(q+1));
 const xs=[...ker.map(v=>w^v),q+rt,q+(rt^1)];if(new Set(xs).size!==6||xs.some(x=>add(power(x,d),power(add(x,1),d))!==y))throw Error('physical derivative');return [r,d,n,y,...xs]})}
}
function smallGold(m,b,rs){const q=2**m,Q=q*q,M=Q-1,log=new Uint32Array(Q),exp=new Uint32Array(2*M);let mod;for(mod=Q+1;mod<2*Q;mod+=2){let x=1,j=0;do{log[x]=j;exp[j]=exp[j+M]=x;j++;x*=2;if(x>=Q)x^=mod}while(x!==1&&j<M);if(x===1&&j===M)break}let uniq=[...new Set(rs.map(r=>r%(q+1)))].sort((a,b)=>a-b),rr=[];for(let r of uniq){let d=(b+(q-1)*((((r-b)*(q/2))%(q+1)+q+1)%(q+1)))%M,pow=x=>x?exp[log[x]*d%M]:0;let count=new Uint32Array(Q),best=0,y=0;for(let x=0;x<Q;x+=2){let u=pow(x)^pow(x+1);count[u]+=2;if(count[u]>best){best=count[u];y=u}}let xs=[];for(let x=0;x<Q;x++)if((pow(x)^pow(x^1))===y)xs.push(x);if(xs.length!==best)throw Error('peak count');rr.push({r,d,maximum:best,y,inputs:xs})}return {m,b,mod,rows:rr}}
const plan=[[17,[6,10,14,18]],[65,[10,14]],[257,[6,10,14,18]]];const scan=plan.flatMap(([b,ms])=>ms.map(m=>goldTraceTests(m,b,511)));const checked=scan.map(physicalTrace);const pencils=plan.map(([b])=>Array.from({length:256},(_,i)=>goldPencil(b,2*i+1)));console.log(JSON.stringify({counts:scan.map(t=>[t.b,t.m,t.units,t.resolved.length,t.pending]),physical:6*checked.reduce((s,t)=>s+t.rows.length,0),bounds:pencils.map(a=>[a[0].b,Math.max(...a.map(x=>x.rank)),Math.max(...a.map(x=>x.missing)),a.filter(x=>x.main===0).map(x=>x.r)]),residual:scan.filter(t=>t.m===6).map(t=>smallGold(t.m,t.b,t.pending))},null,2));