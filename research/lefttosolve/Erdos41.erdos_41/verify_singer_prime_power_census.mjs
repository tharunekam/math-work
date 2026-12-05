function factorEngine(){
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a;};
  const pow=(a,n,m)=>{let y=1n;a%=m;while(n){if(n&1n)y=y*a%m;a=a*a%m;n>>=1n;}return y;};
  const probable=n=>{
    if(n<2n)return false;
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n])if(n%p===0n)return n===p;
    let d=n-1n,k=0;while(!(d&1n)){d/=2n;k++}
    for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n,41n,43n,47n,53n,59n,61n]){
      if(a%n===0n)continue;let y=pow(a,d,n);
      if(y===1n||y===n-1n)continue;
      let ok=false;for(let j=1;j<k;j++){y=y*y%n;if(y===n-1n){ok=true;break}}
      if(!ok)return false;
    }return true;
  };
  const small=[];for(let i=2;i<2000;i++)if(!small.some(p=>p*p<=i&&i%p===0))small.push(i);
  const rho=n=>{for(let c=1n;;c++){
    const next=x=>(x*x+c)%n;let y=2n,r=1n,g=1n,x=0n,ys=0n;
    while(g===1n){
      x=y;for(let i=0n;i<r;i++)y=next(y);
      for(let i=0n;i<r&&g===1n;i+=64n){ys=y;let pr=1n;for(let k=0n;k<64n&&i+k<r;k++){y=next(y);pr=pr*(x>y?x-y:y-x)%n;}g=gcd(pr,n);}
      r*=2n;
    }
    if(g===n){do{ys=next(ys);g=gcd(x>ys?x-ys:ys-x,n)}while(g===1n);}
    if(g!==n)return g;
  }};
  const factors=n=>{const out=[];for(const i of small){let p=BigInt(i);while(n%p===0n){out.push(p);n/=p;}}const visit=x=>{if(x===1n)return;if(probable(x)){out.push(x);return;}const y=rho(x);visit(y);visit(x/y);};visit(n);out.sort((a,b)=>a<b?-1:a>b?1:0);return out;};
  const proofs=new Map();
  function prove(p){
    const name=String(p);if(proofs.has(name))return;
    if(p===2n){proofs.set(name,{p:name,minus_one_factors:[],witness:'1'});return;}
    const fac=factors(p-1n);for(const q of new Set(fac))prove(q);
    if(fac.reduce((a,b)=>a*b,1n)!==p-1n)throw Error('bad factorization');
    for(let a=2n;a<p;a++){
      if(pow(a,p-1n,p)===1n&&[...new Set(fac)].every(q=>gcd(pow(a,(p-1n)/q,p)-1n,p)===1n)){
        proofs.set(name,{p:name,minus_one_factors:fac.map(String),witness:String(a)});return;
      }
    }
    throw Error('primality certificate failed for '+p);
  }
  return {gcd,pow,probable,factors,prove,proofs};
}

function polynomialEngine(p){
  const mod=x=>(x%p+p)%p;
  const ipow=(x,n)=>{let a=1n;for(x=mod(x);n;n>>=1n){if(n&1n)a=a*x%p;x=x*x%p;}return a;};
  const trim=v=>{const a=v.map(mod);while(a.length&&a[a.length-1]===0n)a.pop();return a;};
  const plus=(v,w,sg=1n)=>trim(Array.from({length:Math.max(v.length,w.length)},(_,i)=>(v[i]??0n)+sg*(w[i]??0n)));
  const times=(v,w)=>{const a=Array(v.length+w.length).fill(0n);for(let i=0;i<v.length;i++)for(let j=0;j<w.length;j++)a[i+j]+=v[i]*w[j];return trim(a);};
  const div=(v,w)=>{const den=trim(w);if(!den.length)throw Error('polynomial division by zero');let a=trim(v),q=Array(Math.max(0,a.length-den.length+1)).fill(0n);const inv=ipow(den.at(-1),p-2n);while(a.length>=den.length){const k=a.length-den.length,c=a.at(-1)*inv%p;q[k]=c;for(let j=0;j<den.length;j++)a[j+k]=mod(a[j+k]-c*den[j]);while(a.length&&a.at(-1)===0n)a.pop();}return [trim(q),a];};
  const rem=(v,w)=>div(v,w)[1];
  const monic=v=>{const a=trim(v);return a.length?a.map(x=>x*ipow(a.at(-1),p-2n)%p):[];};
  const gcd=(v,w)=>{v=trim(v);w=trim(w);while(w.length){[v,w]=[w,rem(v,w)];}return monic(v);};
  const pow=(v,n,m)=>{let u=[1n];v=rem(v,m);while(n){if(n&1n)u=rem(times(u,v),m);v=rem(times(v,v),m);n>>=1n;}return u;};
  const X=[0n,1n];
  function factors(input){
    const output=[];let remaining=monic(input);
    if(!remaining.length)throw Error('zero polynomial');
    let seed=314159265n;
    const rng=()=>{seed=(6364136223846793005n*seed+1442695040888963407n)%18446744073709551557n;return seed%p;};
    function split(poly,d){
      if(poly.length===d+1){output.push(monic(poly));return;}
      for(let i=0;i<5000;i++){
        const a=trim(Array.from({length:poly.length-1},rng));
        let z=[];
        if(p===2n){let b=a;for(let k=0;k<d;k++){z=plus(z,b);b=rem(times(b,b),poly);}}
        else z=plus(pow(a,(p**BigInt(d)-1n)/2n,poly),[1n],-1n);
        const g=gcd(z,poly);if(g.length<=1||g.length===poly.length)continue;
        split(g,d);split(div(poly,g)[0],d);return;
      }throw Error('equal-degree split exhausted');
    }
    for(let d=1;remaining.length>1&&d<input.length;d++){
      const z=plus(pow(X,p**BigInt(d),remaining),X,-1n),block=gcd(remaining,z);
      if(block.length<=1)continue;
      const at=output.length;split(block,d);
      for(const f of output.slice(at))while(remaining.length>=f.length&&!rem(remaining,f).length)remaining=div(remaining,f)[0];
    }
    if(remaining.length>1)throw Error('unfactored polynomial');
    for(const f of output){const d=f.length-1;if(rem(plus(pow(X,p**BigInt(d),f),X,-1n),f).length)throw Error('Frobenius end');
      for(let k=1;k<d;k++)if(d%k===0&&gcd(plus(pow(X,p**BigInt(k),f),X,-1n),f).length>1)throw Error('reducible output');}
    return output.sort((x,y)=>x.length-y.length||x.toString().localeCompare(y.toString()));
  }
  return {mod,ipow,trim,plus,times,div,rem,monic,gcd,pow,factors,X};
}

function primePowerCharts(p,d,minSeed=5,stopRank=21) {
  const q=p**d,v=q**3+q*q+q+1,size=q**4,deg=4*d;
  const F=polynomialEngine(BigInt(p)),P=factorEngine(),X=F.X,ord=BigInt(size-1),factors=[...new Set(P.factors(ord))];
  let poly,code;
  for(let id=1;id<size;id++){
    if(id%p===0)continue;let k=id;const f=[];
    for(let j=0;j<deg;j++){f.push(BigInt(k%p));k=Math.floor(k/p);}f.push(1n);
    const isOne=n=>{const a=F.pow(X,n,f);return a.length===1&&a[0]===1n;};
    if(isOne(ord)&&factors.every(r=>!isOne(ord/r))){poly=f.map(Number);code=id;break;}
  }
  if(!poly)throw Error('no primitive quartic-extension generator');
  const place=Array.from({length:deg},(_,j)=>p**j),low=size/p;
  const digits=(x,y)=>{let t=0;for(let i=0;i<deg&&(x||y);i++){t+=((x%p+y%p)%p)*place[i];x=Math.floor(x/p);y=Math.floor(y/p);}return t;};
  const fix=Array.from({length:p},(_,h)=>poly.slice(0,-1).reduce((t,c,i)=>t+((p-(h*c)%p)%p)*place[i],0));
  const add=p===2?((x,y)=>x^y):digits;
  const step=p===2?(x=>((x<<1)&(size-1))^(x>=low?code:0)):(x=>{const t=Math.floor(x/low),s=(x-t*low)*p;return t?digits(s,fix[t]):s;});
  const logs=new Int32Array(size);logs.fill(-1);
  const sub=[0];let a=1;
  for(let i=0;i<size-1;i++){if(!a||logs[a]>=0)throw Error('primitive orbit');logs[a]=i;if(i%v===0)sub.push(a);a=step(a);}
  if(a!==1||sub.length!==q)throw Error('base subfield');
  const part=Array.from({length:4},()=>new Map());for(const c of sub){let z=c;for(let j=0;j<4;j++){part[j].set(c,z);z=step(z);}}
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const inv=(a,m)=>{let r=a,s=m,x=1,y=0;while(s){const k=Math.floor(r/s);[r,s]=[s,r-k*s];[x,y]=[y,x-k*y];}if(r!==1)throw Error('inverse');return (x%m+m)%m;};
  let units=0;for(let a=1;a<v;a++)if(gcd(a,v)===1)units++;
  const hist=Array(Math.min(stopRank,q+1)+1).fill(0),seeds=new Map();let lines=0,second=0;
  for(const a of sub)for(const b of sub)for(const c of sub){
    if((a||b||c)!==1)continue;
    const z=add(add(part[1].get(a),part[2].get(b)),part[3].get(c));
    if(logs[z]%(q*q+1)===0)continue;lines++;
    const base=[0,...sub.map(y=>logs[add(z,y)]%v)];
    if(new Set(base).size!==q+1)throw Error('line size');
    const eligible=new Set();for(const r of base){if(!r)continue;const g=gcd(r,v);if(g>8)continue;const m=v/g,e=inv(r/g,m);
      for(let t=g;t<=8;t+=g){const start=(t/g)*e%m;for(let i=0;i<g;i++){const u=start+i*m;if(gcd(u,v)===1)eligible.add(u);}}}
    second+=eligible.size;hist[1]+=units-eligible.size;
    for(const u of eligible){const row=base.map(x=>x*u%v).sort((x,y)=>x-y);let n=0;while(n<Math.min(stopRank,q+1)&&row[n]<=(n+1)**3)n++;hist[n]++;
      if(n>=minSeed){const seed=row.slice(0,n),k=seed.join(',');if(!seeds.has(k))seeds.set(k,{row:seed,line_coefficients:[a,b,c],multiplier:u});}}
  }
  if(lines!==q*(q+1)||hist.reduce((a,b)=>a+b,0)!==lines*units)throw Error('incomplete enumeration');
  return {p,degree:d,q,primitive_polynomial:poly,period:v,lines,units,presentations:lines*units,second_rank_candidates:second,histogram:hist,seeds:[...seeds.values()]};
}

const input=[[2,2],[2,3],[3,2],[2,4],[5,2],[3,3],[2,5],[7,2],[2,6],[3,4]];
console.log(JSON.stringify(input.map(([p,d])=>primePowerCharts(p,d)),null,2));