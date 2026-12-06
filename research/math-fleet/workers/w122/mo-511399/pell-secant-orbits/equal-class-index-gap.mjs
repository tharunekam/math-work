function isqrt(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function chooseDen(P){let a=1n,b=2n,den=2n;for(let j=2;j<=P+1;j++){a*=BigInt(2*j-3);b*=BigInt(2*j);const g=gcd(a,b);a/=g;b/=g;if(j<=P)den=den/gcd(den,b)*b;}return den;}
function boundX(K,k){let lo=0,hi=1;const ok=n=>(2n*BigInt(n))**BigInt(k)<=K;while(ok(hi))hi*=2;while(hi>lo+1){const m=Math.floor((hi+lo)/2);if(ok(m))lo=m;else hi=m;}return lo;}
function primes(n){const a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function pair(k,l,xCap){const filters=[];
 for(const p of primes(251).filter(p=>p>=3)){const squares=new Uint8Array(p),ok=new Uint8Array(p);for(let j=0;j<p;j++)squares[j*j%p]=1;
  let tot=0;for(let x=0;x<p;x++){let prev=1,cur=x,u=cur;for(let j=2;j<=l;j++){[prev,cur]=[cur,(2*x*cur+prev)%p];if(j===k)u=cur;}ok[x]=squares[(1+u*cur)%p];tot+=ok[x];}
  if(tot===p)continue;let v=0;for(let j=0;j<32;j++)v|=ok[j%p]<<j;const words=new Uint32Array(p);for(let j=0;j<p;j++){words[j]=v;v=(v>>>1)|(ok[(j+32)%p]<<31);}filters.push({p,tot,words});
 }
 filters.sort((a,b)=>a.tot*b.p-b.tot*a.p);let exact=0;const hits=[];
 for(let low=0;low<=xCap;low+=32768){const size=Math.min(1024,1+Math.floor((xCap-low)/32)),ix=Uint16Array.from({length:size},(_,i)=>i),buf=new Uint32Array(size).fill(0xffffffff);let n=size;
  for(const f of filters){let m=0;for(let j=0;j<n;j++){const id=ix[j],v=buf[id]&f.words[(low+32*id)%f.p];if(v){buf[id]=v;ix[m++]=id;}}n=m;if(!n)break;}
  for(let j=0;j<n;j++){const i=ix[j];let v=buf[i];while(v){const bit=v&-v,x=low+32*i+31-Math.clz32(bit);v^=bit;if(!x||x>xCap)continue;exact++;const X=BigInt(x);let prv=1n,cur=X,u=X;for(let z=2;z<=l;z++){[prv,cur]=[cur,2n*X*cur+prv];if(z===k)u=cur;}const F=1n+u*cur,z=isqrt(F);if(z*z===F)hits.push({x,k,l,u:String(u),v:String(cur),root:String(z)});}
  }
 }
 return {exact,hits};}
function scan(P,kStart=1,kStop=99){if(P<2||P>12)throw Error('supported P=2..12');const d=chooseDen(P),K=48n*d*d,K1=6n*d>500n?6n*d:500n,totals={P,ratio:4*P-1,denominator:String(d),bound:String(K),k1Bound:String(K1),indexPairs:0,parameters:0,exact:0,hits:[],rows:[]};
 for(let k=kStart;k<=kStop&&(2n**BigInt(k))<=K;k+=2){const maxX=boundX(k===1?K1:K,k);let pairs=0,exact=0;if(maxX<=2048){const last=(4*P-1)*k;pairs=(last-7*k)/2;
  for(let x=1;x<=maxX;x++){const xx=2n*BigInt(x),a=[1n,BigInt(x)];for(let t=2;t<=last;t++)a.push(xx*a[t-1]+a[t-2]);for(let l=7*k+2;l<=last;l+=2){const F=1n+a[k]*a[l];exact++;const rt=isqrt(F);if(rt*rt===F)totals.hits.push({x,k,l,u:String(a[k]),v:String(a[l]),root:String(rt)});}}
 }else for(let l=7*k+2;l<=(4*P-1)*k;l+=2){pairs++;const row=pair(k,l,maxX);exact+=row.exact;totals.hits.push(...row.hits);}totals.indexPairs+=pairs;totals.parameters+=pairs*maxX;totals.exact+=exact;totals.rows.push({k,maxX,pairs,exact});}
 return totals;}
function controls(){let a=1n,b=2n;const c=[[1n,1n],[a,b]];
 for(let j=2;j<=13;j++){a*=BigInt(2*j-3);b*=BigInt(2*j);const g=gcd(a,b);a/=g;b/=g;c.push([a,b]);}
 for(let j=2;j<=12;j++){const [p,h]=c[j-1],[q,s]=c[j+1];if(250000n*(p*s-q*h)<=6n*h*s)throw Error('central leading gap');if(j===12)continue;const [z,v]=c[j];if(250000n*(z*s-q*v)<=12n*v*s||250000n*q<=12n*s)throw Error('middle leading gap');}
 if(chooseDen(12)!==4194304n)throw Error('common denominator');
 let pairs=0,positive=0,direct=0;for(let k=1;k<=7;k++)for(let l=k+1;l<=15;l++){const r=pair(k,l,512),h=[];
  for(let x=1;x<=512;x++){let t=1n,y=BigInt(x),u=y;for(let i=2;i<=l;i++){[t,y]=[y,2n*BigInt(x)*y+t];if(i===k)u=y;}const F=1n+u*y,z=isqrt(F);if(z*z===F)h.push(x);direct++;}
  if(h.join()!==r.hits.map(z=>z.x).join())throw Error('independent small positive comparisons');pairs++;positive+=h.length;
 }return {pairs,direct,positive};}
if(process.argv[2]==="controls")console.log(JSON.stringify(controls()));else{const [p,k,l]=process.argv.slice(2).map(Number);console.log(JSON.stringify(scan(p,k||1,l||99)));}