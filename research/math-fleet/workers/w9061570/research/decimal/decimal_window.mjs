import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";

export function fixedDigits(D, firstLow=2, firstHigh=100000000, threshold=8) {
  if(D<2||D>20||threshold<0)throw Error("bad decimal range");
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
  const bound=Math.max(lo,D<4?0:10**Math.floor((D-4)/2)-1);
  const comp=new Uint8Array(bound+1),primes=[];
  for(let p=2;p<=bound;p++)if(!comp[p]){primes.push(p);for(let i=p*p;i<=bound;i+=p)comp[i]=1;}
  function prime(n){if(n<2n)return false;for(const p of primes){const z=BigInt(p);if(z*z>n)return true;if(n%z===0n)return n===z;}
    for(let p=BigInt(primes.at(-1)??1)+1n;p*p<=n;p++)if(n%p===0n)return false;return true;}
  const out={digits:D,firstLow,firstHigh,threshold,nodes:0,windows_empty:0,windows_short:0,integer_cofactors:0,
    prefix_prunes:0,terminal_tests:0,exact_integer_roots:0,fixed:[]};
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
        const nextRequired=(newF%2n===0n?2:1)*(newF%5n===0n?5:1);
        if(nextRequired>1&&newF*(x+1n)**BigInt(nextRequired)>upper)break;
        const newC=pref*pow10[ed]+BigInt(e);
        if(newF<=10n*newC&&newF*(x+1n)*(x+1n)>upper){out.prefix_prunes++;continue;}
        visit(newF,newC,ww,j+1,p,depth+1,rep||e>1,single||e===1);
      }
    }
  }
  visit(1n,0n,0,0,1,0,false,false);return out;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const record=JSON.parse(readFileSync(new URL("./exact-19.json",import.meta.url)));
  const which=process.argv[2]===undefined?null:Number(process.argv[2]);
  const parts=record.parts.filter(x=>which===null||x.firstLow===which);
  assert(parts.length>0);
  for(const row of parts){
    const got=fixedDigits(row.digits,row.firstLow,row.firstHigh,row.threshold);
    assert.deepEqual(got,row);
    console.log(JSON.stringify(got));
  }
}
