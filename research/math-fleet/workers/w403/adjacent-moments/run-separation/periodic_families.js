/* Exact quadratic-digit certificate for the indicated infinite families. Run with Node. */
function gcd(a,b){if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r}return a}
function inverse(a,m){let p=m,q=(a%m+m)%m,u=0n,v=1n;while(q){const k=p/q;[p,q]=[q,p-k*q];[u,v]=[v,u-k*v]}if(p!==1n)throw Error("nonunit");return (u%m+m)%m}
function count(x){let s=0;while(x){x&=x-1n;s++}return s}
function analyze(a,l){
  const k=l+1,B=1n<<BigInt(k),T=B*B,X=1n<<BigInt(a),D0=3n*(B-1n)**2n*(B+1n);
  let K=-16n*(B-1n)**2n*(B+1n)+18n*X*(B*B-1n)-3n*X*X*(B-1n)-9n*X*X*(B+1n);
  const h=gcd(K,D0),D=D0/h;K/=h;
  const L=Number((B-1n)/gcd(3n,B-1n)),iv=inverse(D,T),seen=new Map(),digits=[];
  while(!seen.has(K)){seen.set(K,digits.length);const d=(K*iv%T+T)%T;digits.push(d);K=(K-D*d)/T}
  const pre=seen.get(K),period=digits.length-pre;if(period!==L)throw Error("state period");
  const cyc=digits.slice(pre),pop=cyc.reduce((s,d)=>s+count(d),0);if(pop<=2*period)throw Error("density");
  const lower=[],pops=[0];for(const d of digits)pops.push(pops.at(-1)+count(d));
  const get=(n)=>{let j=Math.floor(n/(2*k)),rest=n%(2*k),ones,idx;
    if(j<pre){ones=pops[j];idx=j}else {const rep=Math.floor((j-pre)/period),r=(j-pre)%period;ones=pops[pre]+rep*pop+pops[pre+r]-pops[pre];idx=pre+r}
    return ones+count(digits[idx]&((1n<<BigInt(rest))-1n))};
  const first=Math.max(1,Math.ceil((2*k*pre-a)/k)),skip=2*period,extra=pop-skip;
  for(let q=1;q<first;q++){if(get(a+k*q)<q)lower.push(q)}
  for(let q=first;q<first+skip;q++){
    const gap=q-get(a+k*q);for(let u=0;u*extra<gap;u++)lower.push(q+u*skip);
  }
  lower.sort((x,y)=>x-y);
  return {a,l,k,preperiod_blocks:pre,period_blocks:period,period_ones:pop,initial_failures:lower};
}
function minPop(k){
  const B=2**k,T=B*B,L=(B-1)/(k%2===0?3:1);
  let step=1;while(step*L%T!==1)step+=2;
  const ones=new Uint8Array(T);for(let i=1;i<T;i++)ones[i]=ones[i>>1]+(i&1);
  let best=Infinity;
  for(let offset=0;offset<T;offset++){let sum=0;for(let j=0;j<L;j++)sum+=ones[(offset+j*step)%T];best=Math.min(best,sum)}
  return best;
}
for(const [k,limit] of [[3,18],[4,16],[6,120]])if(minPop(k)!==limit)throw Error("short period test");

const rows=[];
for(let a=2;a<=32;a++)for(let l=2;l<=11;l++)rows.push(analyze(a,l));
process.stdout.write(JSON.stringify(rows,null,2)+"\n");
