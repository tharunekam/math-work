function sqrt(n){if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(s+n/s)>>1n;if(z>=s)return s;s=z;}}
function primes(n){let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);for(let j=i*i;j<=n;j+=i)a[j]=1;}return p;}
function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let q=1,e=0;while(n%p===0){q*=p;e++;n/=p;}out.push([p,e,q]);}if(n>1)out.push([n,1,n]);return out;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function eg(a,m){let n=m,v=0,s=1;while(a){let q=Math.floor(n/a);[n,a]=[a,n-q*a];[v,s]=[s,v-q*s];}return n===1?(v%m+m)%m:null;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n%2)r=r*a%p;a=a*a%p;}return r;}
const mod=(a,p)=>(a%p+p)%p;

function seriesFor(a,b,mMax,cMax){
  const series=[];
  for(let m=2;m<=mMax;m++){
    const w=m*m-1;if(w%a)continue;
    const x=w/a;let d=1,u=1;
    for(const [p,e] of factors(1+b*x)){if(e%2)d*=p;u*=p**Math.floor(e/2);}
    let roots=[0],modulus=1;
    for(const [p,e,q] of factors(x)){
      const local=q===2?[1]:p===2&&e>=3?[1,q-1,q/2-1,q/2+1]:[1,q-1];
      const inv=eg(modulus%q,q),next=[];
      for(const t of roots)for(const r of local)next.push(t+modulus*(mod(r-t,q)*inv%q));
      roots=next;modulus*=q;
    }
    for(const z of roots){
      const r=u*z%x,c0=Number((BigInt(d)*BigInt(r)*BigInt(r)-1n)/BigInt(x));
      if(c0<=cMax)series.push({m,x,d,r,c0});
    }
  }
  return series;
}
function squareRows(a,b,mMax,cMax){
  const series=seriesFor(a,b,mMax,cMax),rows=[];let incidences=0;
  for(let h=0;h*h<=cMax;h+=25000){
    const lo=Math.max(b+1,h*h),hi=Math.min(cMax,(h+25000)**2-1),seen=new Map,multi=new Map;
    for(const {x,d,r,c0} of series){if(c0>hi)continue;
      let j=Math.max(0,Math.ceil((Math.sqrt((lo*x+1)/d)-r)/x)),s=r+j*x,c=c0+d*j*(2*r+x*j);
      while(j&&c-d*(2*s-x)>=lo){c-=d*(2*s-x);s-=x;j--;}
      while(c<lo){c+=d*(2*s+x);s+=x;}
      while(c<=hi){incidences++;const old=seen.get(c);if(old===undefined)seen.set(c,x);else{if(!multi.has(c))multi.set(c,[old]);multi.get(c).push(x);}
        c+=d*(2*s+x);s+=x;if(!Number.isSafeInteger(c))throw Error("integer range");
      }
    }
    for(const [c,marks] of multi){for(const z of marks){const x=BigInt(z),F=(1n+BigInt(a)*x)*(1n+BigInt(b)*x)*(1n+BigInt(c)*x);if(sqrt(F)**2n!==F)throw Error("root");}rows.push({a,b,c:String(c),marks});}
  }
  return {incidences,rows};
}
function positiveInputs(abc,seed,height){
  const co=abc.map(BigInt),[A,B,C]=co,marks=new Set(seed.map(String));
  if((C-A-B)%(A*B)===0n&&(C-A-B)/(A*B)>0n)marks.add(String((C-A-B)/(A*B)));
  const filters=[];
  for(const p of primes(173).filter(p=>p>=5)){
    const abc=co.map(v=>Number(v%BigInt(p))),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;
    const ok=Array.from({length:p},(_,j)=>sq[abc.reduce((s,a)=>s*(1+a*j)%p,1)]),sum=ok.reduce((s,v)=>s+v,0);if(sum===p)continue;
    const words=new Uint32Array(p);let w=0;for(let j=0;j<32;j++)w|=ok[j%p]<<j;
    for(let j=0;j<p;j++){words[j]=w;w=(w>>>1)|(ok[(j+32)%p]<<31);}filters.push({p,sum,words});
  }
  filters.sort((a,b)=>a.sum*b.p-b.sum*a.p);
  const size=Math.floor(height/32)+1,live=Uint32Array.from({length:size},(_,i)=>i),words=new Uint32Array(size).fill(0xffffffff);let n=size;
  for(const f of filters){let k=0;for(let j=0;j<n;j++){const i=live[j],w=words[i]&f.words[32*i%f.p];if(w){words[i]=w;live[k++]=i;}}n=k;if(!n)break;}
  const prod=x=>co.reduce((s,a)=>s*(1n+a*x),1n);
  for(let j=0;j<n;j++){const i=live[j];let w=words[i];while(w){const bit=w&-w,t=32*i+31-Math.clz32(bit);w^=bit;if(t<1||t>height)continue;const F=prod(BigInt(t));if(sqrt(F)**2n===F)marks.add(String(t));}}
  for(const t of marks){const F=prod(BigInt(t));if(sqrt(F)**2n!==F)throw Error("false input");}
  return [...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
}
function survey(block,expected){
  const all=new Map;let incidences=0,occurrences=0;
  for(const [a,first,last,mMax,cMax]of block)for(let b=first;b<=last;b++){
    const z=squareRows(a,b,mMax,cMax);incidences+=z.incidences;occurrences+=z.rows.length;
    for(const row of z.rows){const x=BigInt(a),y=BigInt(b),c=BigInt(row.c),g=gcd(x,gcd(y,c)),abc=[x/g,y/g,c/g].map(String),key=abc.join();if(!all.has(key))all.set(key,{abc,marks:new Set});for(const u of row.marks)all.get(key).marks.add(String(g*BigInt(u)));}
  }
  const histogram={},high=[];for(const {abc,marks}of all.values()){
    const z=positiveInputs(abc,[...marks],1000000);histogram[z.length]=(histogram[z.length]||0)+1;if(z.length>=4)high.push({abc,marks:z});}
  if(JSON.stringify(histogram)!==JSON.stringify(expected))throw Error("input histogram");
  return {incidences,occurrences,primitive:all.size,histogram,high};
}
const mode=process.argv[2]||"controls";
if(mode==="controls"){
 const q=squareRows(1,2,15,200),by=[];
 for(let c=3;c<=200;c++){let ms=[];for(let m=2;m<=15;m++){const x=BigInt(m*m-1),F=(1n+2n*x)*(1n+BigInt(c)*x);if(sqrt(F)**2n===F)ms.push(Number(x));}if(ms.length>=2)by.push([String(c),ms]);}
 if(JSON.stringify(q.rows.map(s=>[s.c,s.marks]).sort())!==JSON.stringify(by.sort()))throw Error("direct control");
 const models=[[[1,2,542089],[3,80,3363],["3","80","3363","271043"]],[[2,11,802001],[4,12,39480],["4","12","36454","39480"]],[[3,4,216319],[1,8,2408],["1","8","2408","18026"]],[[1,4,731089],[15,35],["15","35","191","182771"]],[[1,5,2372741],[3,355],["3","355","54288","474547"]]];
 for(const [abc,seed,expect] of models)if(JSON.stringify(positiveInputs(abc,seed,1000000))!==JSON.stringify(expect))throw Error("marked model");
 console.log("Five exact models and direct coefficient control passed.");
}else if(mode==="unit-first")console.log(JSON.stringify(survey([[1,2,16,512,1e12]],{2:1200,3:1036,4:19,5:2})));
else if(mode==="small")console.log(JSON.stringify(survey(Array.from({length:9},(_,i)=>[i+2,i+3,i+22,320,3e10]),{2:3492,3:1313,4:19,5:3})));
else if(mode==="wide")console.log(JSON.stringify(survey([2,3,5,7,11].map(a=>[a,a+21,a+100,360,1e11]),{2:5584,3:1165,4:22,5:2})));
else throw Error("Choose controls, unit-first, small or wide.");
