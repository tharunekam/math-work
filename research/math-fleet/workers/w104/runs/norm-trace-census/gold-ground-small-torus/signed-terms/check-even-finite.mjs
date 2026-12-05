function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}

function evenFinite(a0,c,p){
 const m=2*p,n=4*p,B=2**p,sh=BigInt(p),bb=BigInt(B),Q=bb*bb,mask=Q-1n,M=Q*Q-1n,mod=primitive(p),b=(1n<<BigInt(a0))+(1n<<BigInt(c));
 const gcd=(x,y)=>y?gcd(y,x%y):x;if(gcd(c-a0,m)!==2)return {a0,c,p,reason:'ground derivative kernel',ground_uniformity:String(1n<<BigInt(gcd(c-a0,m)))};
 let log=null,exp=null;if(p<=15){log=new Uint32Array(B);exp=new Uint32Array(2*(B-1));let x=1;for(let j=0;j<B-1;j++){exp[j]=exp[j+B-1]=x;log[x]=j;x*=2;if(x>=B)x^=mod}}
 function sm(a,b){if(log)return a&&b?exp[log[a]+log[b]]:0;let r=0;while(b){if(b&1)r^=a;b>>>=1;a*=2;if(a>=B)a^=mod}return r}
 function km(x,y){let a=Number(x&(bb-1n)),b=Number(x>>sh),d=Number(y&(bb-1n)),e=Number(y>>sh),ac=sm(a,d);return BigInt(ac^sm(b,e))+(BigInt(sm(a^b,d^e)^ac)<<sh)}
 function kp(x,e){let u=1n;while(e){if(e&1n)u=km(u,x);x=km(x,x);e>>=1n}return u}
 function fr(x,e){for(let i=0;i<e;i++)x=km(x,x);return x}
 function trace(x){let t=0;for(let i=0;i<p;i++){t^=x;x=sm(x,x)}return t}
 function rel(x){return BigInt(trace(Number(x%(bb))))+bb*BigInt(trace(Number(x>>sh)))}
 function lin(map){const piv=[],pre=[];function red(x,a){while(x){let k=x.toString(2).length-1;if(!piv[k])break;x^=piv[k];a^=pre[k]}return [x,a]}
   for(let i=0;i<m;i++){let e=1n<<BigInt(i),[x,a]=red(map(e),e);if(x){let k=x.toString(2).length-1;piv[k]=x;pre[k]=a}}return t=>{let [x,a]=red(t,0n);if(x)throw Error('unsolvable');return a}}
 const sec=lin(x=>km(x,x)^x),ground=lin(x=>fr(x,c)^fr(x,a0));
 function lm(x,y){let a=x&mask,b=x/Q,u=y&mask,v=y/Q,ac=km(a,u),bd=km(b,v);return (ac^km(bb,bd))+Q*(km(a^b,u^v)^ac)}
 function lp(x,e){let u=1n;while(e){if(e&1n)u=lm(u,x);x=lm(x,x);e>>=1n}return u}
 let rows=[];let rand=(159731+p*1909+c*31)>>>0;const random=()=>{rand^=rand<<13;rand^=rand>>>17;rand^=rand<<5;return (rand>>>0)%B};
 for(let s=0;s<m;s++)for(let delta=0;delta<2;delta++){
   let r=(1n<<BigInt(s))+(delta?1n:-1n),d=(b%mask)+mask*((((r-b%mask)*(Q/2n))%(Q+1n)+Q+1n)%(Q+1n));let row={s,delta,r:String(r),d:String(d)};rows.push(row);
   if(gcd(r,Q+1n)!==1n){row.reason='nonunit';continue}
   let rb=r%(Q+1n),rotation=-1;for(let j=0;j<m;j++){let u=1n<<BigInt(j);if(rb===u||rb===Q+1n-u){rotation=j;break}}
   if(rotation>=0){const bg=b*(1n<<BigInt((m-rotation)%m))%mask,bl=(1n+(1n<<BigInt(p+1)))%mask;row.reason=bg===bl?'Bracken-Leander':'other dyadic ground';continue}
   let know=false;for(let i=0;i<6000;i++){let lo=random(),hi=i<200?1:random();if(trace(hi)!==1)continue;let z=BigInt(lo)+bb*BigInt(hi),S=0n,t=z,last=0n;
     for(let j=0;j<s;j++){S^=t;last=t;t=km(t,t)}
     const yy=km(kp(z,b-1n),km(km(S^BigInt(delta),S^BigInt(delta)),kp(t,Q-2n)));if(rel(yy)!==1n)continue;const y=fr(yy,m-1);
     const a=ground(y^1n),v=sec(z^bb),xs=[a,a^1n,a^bb,a^bb^1n,Q+v,Q+(v^1n)];
     if(new Set(xs).size!==6||xs.some(x=>(lp(x,d)^lp(x^1n,d))!==y))throw Error('physical input');
     Object.assign(row,{z:String(z),y:String(y),inputs:xs.map(String)});know=true;break
   }
   if(!know)row.reason='unresolved';
 }
 return {a0,c,p,m,n,base_polynomial:mod,quadratic_coefficient:String(bb),rows}
}
function smallGold(m,b,rs){const q=2**m,Q=q*q,M=Q-1,log=new Uint32Array(Q),exp=new Uint32Array(2*M);let mod;for(mod=Q+1;mod<2*Q;mod+=2){let x=1,j=0;do{log[x]=j;exp[j]=exp[j+M]=x;j++;x*=2;if(x>=Q)x^=mod}while(x!==1&&j<M);if(x===1&&j===M)break}let uniq=[...new Set(rs.map(r=>r%(q+1)))].sort((a,b)=>a-b),rr=[];for(let r of uniq){let d=(b+(q-1)*((((r-b)*(q/2))%(q+1)+q+1)%(q+1)))%M,pow=x=>x?exp[log[x]*d%M]:0;let count=new Uint32Array(Q),best=0,y=0;for(let x=0;x<Q;x+=2){let u=pow(x)^pow(x+1);count[u]+=2;if(count[u]>best){best=count[u];y=u}}let xs=[];for(let x=0;x<Q;x++)if((pow(x)^pow(x^1))===y)xs.push(x);if(xs.length!==best)throw Error('peak count');rr.push({r,d,maximum:best,y,inputs:xs})}return {m,b,mod,rows:rr}}
const groups=[[1,3,19],[2,4,21],[1,5,23],[3,5,23],[2,6,25],[1,7,27]];for(const [a,c,top] of groups){let points=0,full=[],survivors=[];for(let p=3;p<=top;p+=2){const field=evenFinite(a,c,p);for(const r of field.rows||[]){if(r.inputs)points+=r.inputs.length;if(r.reason==='Bracken-Leander')survivors.push([p,r.r]);if(r.reason==='unresolved'){if(p!==3)throw Error('unexpected residual degree');const t=smallGold(2*p,2**a+2**c,[Number(r.r)]).rows[0];if(t.maximum<=4)throw Error('nonexcluded');full.push([r.r,t.maximum])}}}console.log(JSON.stringify({b:2**a+2**c,points,survivors,full}))}
