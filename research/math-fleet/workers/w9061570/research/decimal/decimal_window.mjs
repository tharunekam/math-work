import { existsSync, readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";

export function fixedDigits(D, firstLow=2, firstHigh=100000000, threshold=8, firstExponentLow=1, firstExponentHigh=199) {
  if(D<2||D>21||threshold<0)throw Error("bad decimal range");
  const pow10=Array.from({length:D+2},(_,i)=>10n**BigInt(i));
  const limit=pow10[D]-1n;
  const numDigits=x=>String(x).length;
  // A repeated block costs at least one extra factor of the first prime.
  // If all primes have at least d digits, there are at most D/(d+1) blocks.
  let rootBound=0;
  for(let d=1;d<=D;d++){
    const blocks=Math.floor(D/(d+1));if(blocks<2)continue;
    const m=100n**BigInt(blocks)-1n;
    const lower=pow10[d-1],upper=pow10[d]-1n;
    if(m>=lower)rootBound=Math.max(rootBound,Number(m<upper?m:upper));
  }
  let cq=1;while(BigInt(cq)**3n<=limit)cq*=2;
  let lo=1,hi=cq;while(lo+1<hi){const m=Math.floor((lo+hi)/2);if(BigInt(m)**3n<=limit)lo=m;else hi=m;}
  const bound=Math.max(lo,D<4?0:Math.min(9999999,10**Math.floor((D-4)/2)-1));
  const comp=new Uint8Array(bound+1),primes=[];
  for(let p=2;p<=bound;p++)if(!comp[p]){primes.push(p);for(let i=p*p;i<=bound;i+=p)comp[i]=1;}
  function prime(n){if(n<2n)return false;for(const p of primes){const z=BigInt(p);if(z*z>n)return true;if(n%z===0n)return n===z;}
    for(let p=BigInt(primes.at(-1)??1)+1n;p*p<=n;p++)if(n%p===0n)return false;return true;}
  const out={digits:D,firstLow,firstHigh,threshold,nodes:0,windows_empty:0,windows_short:0,integer_cofactors:0,
    prefix_prunes:0,terminal_tests:0,exact_integer_roots:0,fixed:[]};
  if(D===21)Object.assign(out,{firstExponentLow,firstExponentHigh});
  function parse(s,at,left,previous,blocks){
    if(at===s.length)return left===1n?blocks:null;
    if(s[at]==="0"||left<=1n)return null;
    let p=0n;
    for(let j=at;j+1<s.length;j++){
      p=p*10n+BigInt(s.charCodeAt(j)-48);if(p>left)break;
      if(p<=previous||left%p||s[j+1]==="0")continue;
      let q=left,e=0;while(q%p===0n){q/=p;e++;}
      const es=String(e);if(!s.startsWith(es,j+1)||!prime(p))continue;
      const f=parse(s,j+1+es.length,q,p,[...blocks,[String(p),e]]);
      if(f)return f;
    }
    return null;
  }
  function terminal(F,C,width,last,depth,rep,single){
    const min=BigInt(last+1),od=D-width-1;if(od<=0)return;
    const b=pow10[od],l=min>b/10n?min:b/10n,r=b-1n;if(l>r)return;
    if(F>10n&&F%2n&&F%5n&&rep){
      const num=10n*C*b+1n,den=F-10n;
      if(10n*C<den&&den<=100n*C&&num%den===0n){const q=num/den;
        if(l<=q&&q<=r){out.exact_integer_roots++;if(prime(q))record(F*q);}}
    }
    // Proven global low-arity exclusions and terminal-rank bound leave
    // only one-digit terminal exponents for the supported D<=20.
    if(!single||depth<4)return;
    for(let e=2;e<=depth-1;e++){
      if((F%2n===0n&&e%2)||(F%5n===0n&&e%5))continue;
      const offset=10n*C*b+BigInt(e),ee=BigInt(e);
      const gap=q=>F*q**ee-(offset+10n*q);
      if(gap(l)>0||gap(r)<0)continue;
      out.terminal_tests++;
      let x=l,y=r;while(x<y){const m=(x+y)/2n;if(gap(m)>=0n)y=m;else x=m+1n;}
      if(gap(x)===0n){out.exact_integer_roots++;if(prime(x))record(F*x**ee);}
    }
  }
  function record(N){const blocks=parse(String(N),0,N,1n,[]);if(!blocks)throw Error("integer root failed full factor check");out.fixed.push([String(N),blocks]);}
  function visit(F,C,w,start,last,depth,rep,single){
    out.nodes++;
    const room=D-w;
    const scale=pow10[room];
    const lower=depth===0?pow10[D-1]:C*scale,upper=depth===0?limit:(C+1n)*scale-1n;
    if(upper<F*BigInt(last+1)){out.windows_empty++;return;}
    if(upper-lower+1n<F*BigInt(threshold+1)){
      const low=(lower+F-1n)/F,high=upper/F;
      if(low>high||high<=BigInt(last)){out.windows_empty++;return;}
      if(high-low<BigInt(threshold)){
      out.windows_short++;
      for(let g=low;g<=high;g++){
        out.integer_cofactors++;
        const N=F*g,word=String(N);
        if(word.length!==D||depth>0&&!word.startsWith(String(C)))throw Error("window");
        const more=parse(word,w,g,BigInt(last),[]);
        if(more)record(N);
      }return;
      }
    }
    if(depth>0)terminal(F,C,w,last,depth,rep,single);
    for(let j=start;j<primes.length;j++){
      const p=primes[j];if(!depth&&p<firstLow)continue;
      if(!depth&&p>Math.min(rootBound,firstHigh))break;
      const x=BigInt(p),dw=numDigits(p);
      if(2*(dw+1)>room||F*x*(x+1n)>upper)break;
      const maxBlocks=Math.floor(room/(dw+1)),maxR=depth+maxBlocks;
      const required=(F%2n===0n?2:1)*(F%5n===0n?5:1);
      if(required>1&&(maxR<5||maxR-2<required))break;
      if(!rep&&F*x>=(C+1n)*pow10[2*maxBlocks])break;
      if(F<=100n*(C+1n)&&F*x*x*(x+1n)>upper)break;
      if(required>1&&F*x*(x+1n)**BigInt(required)>upper)break;
      const pref=C*pow10[dw]+x;
      let newF=F;
      for(let e=1;;e++){
        newF*=x;const ed=numDigits(e),ww=w+dw+ed;
        if(ww+numDigits(p+1)+1>D||newF*(x+1n)>upper)break;
        if(!depth&&(e<firstExponentLow||e>firstExponentHigh))continue;
        const nextRequired=(newF%2n===0n?2:1)*(newF%5n===0n?5:1);
        if(nextRequired>1&&newF*(x+1n)**BigInt(nextRequired)>upper)break;
        const newC=pref*pow10[ed]+BigInt(e);
        if(newF<=10n*newC&&newF*(x+1n)*(x+1n)>upper){out.prefix_prunes++;continue;}
        visit(newF,newC,ww,j+1,p,depth+1,rep||e>1,single||e===1);
      }
    }
  }
  visit(1n,0n,0,0,1,0,false,false);
  if(D===20){
    out.large_middle_tests=0;out.large_middle_integer_roots=0;
    // Any omitted nonterminal prime is at least 10^7. The whole decimal
    // length forces exactly one preceding 2-digit block and one following
    // 9-digit block. Both large exponents must be 1 by the numeric bound.
    // Consequently the first prime is 3 or 7 and its exponent is one digit.
    const y=10n**8n,A=100n*y;
    for(const p0 of [3,7])if(firstLow<=p0&&p0<=firstHigh)for(let e=1;e<=9;e++){
      const P=BigInt(p0)**BigInt(e),C=10n*BigInt(p0)+BigInt(e);
      if(P<=100n*C||P>=10000n*(C+1n))continue;
      const B=100n*C*y*y+10n*y+1n;
      const limit=100000000n;
      // q=(A*p+B)/(P*p−10). Its positive rational value decreases in p.
      if(P*limit<=A)continue;
      let lower=(B+10n*limit)/(P*limit-A)+1n;
      if(lower<10000000n)lower=10000000n;
      if(lower%2n===0n)lower++;
      const K=P*B+10n*A;
      for(let p=lower;p<limit;p+=2n){
        const denom=P*p-10n;
        if(p*denom>=A*p+B)break;
        if(p%5n===0n)continue;
        out.large_middle_tests++;
        if(K%denom!==0n)continue;
        const num=A*p+B;if(num%denom!==0n)continue;
        const q=num/denom;if(!(p<q&&q<limit))throw Error("eight-digit crossing");
        out.large_middle_integer_roots++;
        if(prime(p)&&prime(q))record(P*p*q);
      }
    }
  }

  if(D===21){
    out.large_middle_primes=0;out.large_middle_integer_roots=0;
    const odd=new Uint8Array(50000000);
    for(let v=3;v*v<100000000;v+=2)if(!odd[v>>1])
      for(let j=v*v;j<100000000;j+=2*v)odd[j>>1]=1;
    for(let p0=3;p0<100;p0+=2){
      if(p0===5||odd[p0>>1]||p0<firstLow||p0>firstHigh)continue;
      for(let e=firstExponentLow;e<=Math.min(99,firstExponentHigh);e++){
        const C=BigInt(String(p0)+String(e)),w=String(C).length;
        if(w>3)continue;
        const P=BigInt(p0)**BigInt(e);
        if(P<=100n*C||P>=10000n*(C+1n))continue;
        const x=100000000n,y=w===2?1000000000n:100000000n;
        const A=100n*y,B=100n*C*x*y+10n*y+1n;
        if(P*y<=A)continue;
        let low=(B+10n*y)/(P*y-A)+1n;
        if(low<x/10n)low=x/10n;if(!(low&1n))low++;
        for(let v=Number(low);v<100000000;v+=2){
          if(odd[v>>1])continue;
          const p=BigInt(v),den=P*p-10n,num=A*p+B;
          if(p*den>=num||num<den*(y/10n))break;
          out.large_middle_primes++;
          if(num%den)continue;
          const q=num/den;
          if(!(q>p&&q<y&&q>=y/10n))throw Error("eight-digit window");
          out.large_middle_integer_roots++;
          if(prime(q))record(P*p*q);
        }
      }
    }
  }
  return out;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const args=process.argv.slice(2);
  const digits=args[0]==="--digits"?Number(args.splice(0,2)[1]):19;
  assert([19,20,21].includes(digits));
  const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url)));
  const resultName="./exact-"+digits+".json";
  const completed=existsSync(new URL(resultName,import.meta.url))?read(resultName):null;
  assert(completed||digits===21);
  const rows=completed?(completed.parts??completed.rows):read("./exact-21-shards.json");
  assert(args.length<=(digits===21?4:2));
  const selectors=["firstLow","firstHigh","firstExponentLow","firstExponentHigh"];
  const selected=rows.filter(row=>args.every((arg,i)=>row[selectors[i]]===Number(arg)));
  assert(selected.length>0);
  for(const row of selected){
    const got=fixedDigits(digits,row.firstLow,row.firstHigh,row.threshold,
      row.firstExponentLow??1,row.firstExponentHigh??199);
    if(completed)assert.deepEqual(got,row);
    console.log(JSON.stringify(got));
  }
}
