function scan(n, firstV, lastV, maxDen, fixedU=null) {
  const target=24n*BigInt(n), abs=x=>x<0n?-x:x;
  if(target===0n||maxDen<1n)throw Error('target and denominator bound must be nonzero');
  const divisors=[];
  let odd=abs(target);while(odd%2n===0n)odd/=2n;
  for(let d=1n;d*d<=odd;d+=2n)if(odd%d===0n){divisors.push(d);if(d*d!==odd)divisors.push(odd/d);}
  divisors.sort((a,b)=>a<b?-1:1);
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function cubeRoot(x){
    if(x<1n)return x;
    let r=1n<<BigInt(Math.ceil(x.toString(2).length/3));
    for(;;){const t=(2n*r+x/(r*r))/3n;if(t>=r)return r;r=t;}
  }
  const out={target:String(target),firstV,lastV,maxDen:String(maxDen),fixedU,
    oddDivisors:divisors.map(String),primitiveRatios:0,convergents:0,bothOdd:0,
    testedScales:0,precisionDoublings:0,witnesses:[]};
  function ratio(u,v){
    const U=BigInt(u),V=BigInt(v),C=U**3n+V**3n;
    const r=cubeRoot(C);if(r**3n===C)throw Error('positive cube sum is a cube');
    let bits=2*maxDen.toString(2).length+40;
    for(;;){
      const den=1n<<BigInt(bits),lo=cubeRoot(C*den**3n);
      if(lo**3n>=C*den**3n||(lo+1n)**3n<=C*den**3n)throw Error('root bracket');
      let x=lo,y=den,X=lo+1n,Y=den,a0=0n,a1=1n,b0=1n,b1=0n;
      const at=[];
      while(y&&Y){
        const q=x/y;if(q!==X/Y)break;
        const A=q*a1+a0,B=q*b1+b0;
        if(B>maxDen)return accept(at);
        at.push([A,B]);[a0,a1]=[a1,A];[b0,b1]=[b1,B];
        [x,y]=[y,x%y];[X,Y]=[Y,X%Y];
      }
      bits*=2;out.precisionDoublings++;
    }
    function accept(at){
      out.primitiveRatios++;out.convergents+=at.length;
      for(const [A,B] of at){
        if(!(A%2n&&B%2n))continue;
        out.bothOdd++;
        const cubic=C*B**3n-A**3n,linear=A-B*(U+V);
        for(const h of divisors){
          out.testedScales++;
          const delta=h*(h*h*cubic+linear);
          if(abs(delta)!==abs(target))continue;
          const sign=delta===target?1n:-1n;
          const xyz=[sign*h*B*U,sign*h*B*V,-sign*h*A];
          const args=xyz.map(x=>(x-1n)/2n);
          const pyr=x=>x*(x+1n)*(2n*x+1n)/6n;
          if(args.reduce((a,b)=>a+pyr(b),0n)!==BigInt(n))throw Error('false witness');
          out.witnesses.push({u,v,h:String(h),A:String(A),B:String(B),
            oddCoordinates:xyz.map(String),arguments:args.map(String)});
        }
      }
    }
  }
  if(!Number.isSafeInteger(firstV)||!Number.isSafeInteger(lastV)||firstV<1||lastV<firstV)throw Error('bad v band');
  if(fixedU!==null&&(!Number.isSafeInteger(fixedU)||fixedU<1||fixedU%2===0))throw Error('bad u');
  for(let v=firstV;v<=lastV;v++)if(v%2){
    for(let u=fixedU??1;u<=v;u+=2){
      if(gcd(u,v)===1)ratio(u,v);
      if(fixedU!==null)break;
    }
  }
  return out;
}

function positiveInteger(s){
  if(!/^[1-9][0-9]*$/.test(s))throw Error('a positive integer is required');
  const n=Number(s);
  if(!Number.isSafeInteger(n)||n>100000000)throw Error('input beyond the supported small numerator range');
  return n;
}
function allSmall(u,upper,digits) {
  const bound=10n**BigInt(digits),limit=Math.min(8192,2*upper);
  const flags=new Uint8Array(upper+u+1);flags.fill(1);
  for(let m=2;m<=limit;m++) {
    if(!flags[m])continue;
    let soluble=false;
    for(let r=0;r<m;r++)if((r*r%m*r-r-210768)%m===0){soluble=true;break;}
    if(!soluble)for(let i=m;i<flags.length;i+=m)flags[i]=0;
  }
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const z={u,range:[u,upper],bound:'10^'+digits,total:0,localRejected:0,ratios:0,
      convergents:0,bothOdd:0,testedScales:0,precisionDoublings:0,witnesses:[]};
  for(let v=u;v<=upper;v+=2){
    if(gcd(u,v)!==1)continue;
    z.total++;
    if(!flags[v+u]){z.localRejected++;continue;}
    const x=scan(8782,v,v,bound,u);
    z.ratios++;
    for(const k of ['convergents','bothOdd','testedScales','precisionDoublings'])z[k]+=x[k];
    z.witnesses.push(...x.witnesses);
  }
  return z;
}
if(process.argv[2]==='--control'){
  const p=scan(3,1381,1381,100n,757),q=scan(-64,1,1,100000n,1);
  if(!p.witnesses.some(z=>z.arguments.join(',')==='378,690,-727')||
     !q.witnesses.some(z=>z.arguments.join(',')==='34,34,-44'&&z.h==='3'&&z.B==='23'))throw Error('known witness lost');
  console.log(JSON.stringify({positive:p,negative:q},null,2));
}else{
  if(process.argv.length!==5)throw Error('usage: node finite.mjs U MAX_V DENOMINATOR_DIGITS');
  const [u,v,digits]=process.argv.slice(2).map(positiveInteger);
  if(u%2!==1||u>v||digits>2000)throw Error('invalid fixed-u test domain');
  console.log(JSON.stringify(allSmall(u,v,digits),null,2));
}
