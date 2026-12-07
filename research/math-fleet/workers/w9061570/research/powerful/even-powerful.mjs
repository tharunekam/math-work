export function evenPowerfulTail(firstExponent,maxLarge=Infinity,split=0,parts=1) {
  const smallMax=31;
  if(firstExponent<2||firstExponent>26||parts<1||split<0||split>=parts)throw Error("bad scope");
  const small=[];for(let n=3;n<=smallMax;n+=2){
    if(n===5)continue;let ok=true;for(let j=3;j*j<=n;j+=2)if(n%j===0){ok=false;break;}
    if(ok)small.push(n);
  }
  const D=n=>10n**BigInt(String(n).length),qMax=15000000;
  const gain=Array.from({length:small.length+1},(_,i)=>{
    let n=1n,d=1n;for(const p of small.slice(i)){const w=10n*D(p),v=BigInt(p*p);
      if(w>v){n*=w;d*=v;}}
    return [n,d];
  });
  const tabs=small.map(p=>Array.from({length:25},(_,j)=>{
    const e=j+2,v=BigInt(p)**BigInt(e),w=D(p)*D(e),c=BigInt(String(p)+e);return [v,w,c];}));
  const moduli=[37*41*43,47*53*59];
  const square=moduli.map(m=>{const table=new Uint8Array(m);
    for(let r=0;r<m;r++)table[(r*r)%m]=1;return table;});
  const squareRoot=n=>{let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
    for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}};
  const result={firstExponent,maxLarge:Number.isFinite(maxLarge)?maxLarge:null,split,parts,small_terminal:0,large_prefixes:0,prefixes:0,widths:0,residue_survivors:0,
    square_discriminants:0,integer_terminals:0,fixed:[]};
  function test(F,C,last){
    const max=Number((100n*(C+1n)-1n)/F);
    if(max<=last)return;
    if(max>qMax)throw Error("absolute powerful width budget failed");
    result.prefixes++;
    for(let w=String(last+1).length;w<=String(max).length;w++){
      const d=10**w,l=Math.max(last+1,d/10),h=Math.min(max,d-1);
      if(l>h)continue;
      const lo=BigInt(l),hi=BigInt(h),target=10n*C*BigInt(d)+2n;
      if(F*lo*lo-10n*lo>target||F*hi*hi-10n*hi<target)continue;
      result.widths++;
      const H=100n+4n*F*target;
      if(moduli.some((m,j)=>!square[j][Number(H%BigInt(m))]))continue;
      result.residue_survivors++;
      const root=squareRoot(H);if(root*root!==H)continue;
      result.square_discriminants++;
      const den=2n*F;if((root+10n)%den)continue;
      const q=(root+10n)/den;
      if(q<lo||q>hi||F*q*q!==10n*C*BigInt(d)+10n*q+2n)throw Error("quadratic reconstruction");
      result.integer_terminals++;
      if(q%2n===0n||q%5n===0n)continue;
      let prime=true;for(let k=3n;k*k<=q;k+=2n)if(q%k===0n){prime=false;break;}
      if(prime)result.fixed.push([String(F),String(C),String(q),String(F*q*q)]);
    }
  }
  const large=[];
  for(let z=37;z<40000;z+=2){
    let ok=true;for(let j=3;j*j<=z;j+=2)if(z%j===0){ok=false;break;}
    if(ok)large.push(z);
  }
  const extra=large.map(p=>{
    const z=BigInt(p),d=D(p),k=z+1n,dk=D(p+1);
    let hN=10n*dk,hD=k*k;
    if(100n*hD>hN*dk){hN=100n;hD=dk;}
    return {p,z,d,hN,hD};
  });
  // A power of at least six at a prime above 31 costs at least 37^4.
  // The total prefix budget is less than 150000, so only 2,3,4,5 can occur.
  const ten=Array.from({length:301},(_,w)=>10n**BigInt(w));
  const ceilingPowerOfTwo=n=>{let k=0;while((1n<<BigInt(k))<n)k++;return k;};
  const widthCache=new Map();
  const prime=n=>{if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true;};
  function widths(minimum,F,C){
    const budget=(C+F)/F;
    if(budget>150000n)throw Error("prefix ratio exceeded proved cap");
    const level=ceilingPowerOfTwo(budget),limit=1n<<BigInt(level);
    // Rounding the minimum down only enlarges the feasible width set.
    minimum=Math.max(37,Math.floor(minimum/20)*20);
    const key=minimum+"/"+level;if(widthCache.has(key))return widthCache.get(key);
    let dp=new Map([[0,1n]]);
    for(let d=2;d<=8;d++){
      const start=Math.max(minimum,10**(d-1)),end=Math.min(qMax,10**d-1);
      if(start>end)continue;
      let z=start|1,power=1n;
      const choices=[[0,1n]];
      while(z<=end){
        while(z<=end&&!prime(z))z+=2;
        if(z>end)break;
        power*=BigInt(z)*BigInt(z);z+=2;
        const w=choices.length*(d+1);
        if(w>=ten.length)throw Error("width table must be expanded");
        if(power>=limit*ten[w])break;
        choices.push([w,power]);
      }
      const next=new Map();
      for(const [w,minimumProduct]of dp)for(const [v,p]of choices){
        const h=w+v;if(h>=ten.length)throw Error("combined width too large");
        const m=minimumProduct*p;
        if(m<limit*ten[h]&&(!next.has(h)||m<next.get(h)))next.set(h,m);
      }
      dp=next;
    }
    const answer=[...dp.keys()].filter(w=>w>0).sort((a,b)=>a-b);
    widthCache.set(key,answer);return answer;
  }
  result.square_tail_nodes=0;result.square_tail_fallbacks=0;result.square_tail_intervals=0;
  result.square_tail_candidates=0;result.odd_cost_prunes=0;result.branch_tests=0;
  const budgetOfRoots=64n;
  function parseTail(s,pos,m,last,previousExponent){
    if(pos===s.length)return m===1n&&previousExponent===2;
    if(m===1n||s[pos]==="0")return false;
    for(let d=2;d<=8&&pos+d<s.length;d++){
      const e=s.charCodeAt(pos+d)-48;if(e!==2&&e!==4)continue;
      const z=Number(s.slice(pos,pos+d));if(z<=last||z>qMax||z%2===0||z%5===0)continue;
      if(pos+d+1<s.length&&z>=40000)continue;
      const div=BigInt(z)**BigInt(e/2);
      if(m%div===0n&&prime(z)&&parseTail(s,pos+d+1,m/div,z,e))return true;
    }return false;
  }
  function jump(F,C,last){
    // For an all-even suffix, N=F*S². Its decimal leading prefix C gives
    // the exact, short interval C*10^w <= F*S² < (C+1)*10^w.
    const possible=widths(last+1,F,C);
    let budget=0n;const jobs=[];
    for(const w of possible){
      const x=ten[w],lo=(C*x+F-1n)/F,hi=((C+1n)*x-1n)/F;
      if(hi<lo)continue;
      // If (the lo root rounded up + remaining budget)^2 <= hi, fall back
      // to exact factor enumeration rather than iterating a long interval.
      let root=squareRoot(lo);if(root*root<lo)root++;
      const stop=root+(budgetOfRoots-budget);
      if(stop*stop<=hi){result.square_tail_fallbacks++;return false;}
      if(root*root<=hi){
        const end=squareRoot(hi);if(end<root)throw Error("root bounds disagree");
        jobs.push([w,root,end]);budget+=end-root+1n;
      }
    }
    result.square_tail_nodes++;result.square_tail_intervals+=possible.length;
    result.square_tail_candidates+=Number(budget);
    const prefix=String(C);
    for(const [w,start,end] of jobs)for(let s=start;s<=end;s++){
      const n=F*s*s,word=String(n);
      if(word.length!==prefix.length+w||!word.startsWith(prefix))throw Error("prefix reconstruction");
      if(parseTail(word,prefix.length,s,last,0))result.fixed.push([String(F),prefix,String(s),String(n)]);
    }return true;
  }
  let prefixIndex=0;
  function extend(index,F,C,last,depth,requireOdd=false) {
    if(depth>0)result.large_prefixes++;
    const lower=BigInt(large[index]??40001);
    const oddPossible=F*lower*lower*(lower+1n)<10000n*(C+1n);
    if(requireOdd&&!oddPossible){result.odd_cost_prunes++;return;}
    if(!requireOdd){
      // A terminal exponent of two may occur immediately. The jump also
      // covers that equality. Without a jump, test the exact quadratic.
      if(maxLarge===Infinity&&jump(F,C,last)){requireOdd=true;if(!oddPossible)return;}
      else test(F,C,last);
    }
    if(depth>=maxLarge)return;
    for(let j=index;j<large.length;j++){
      const {p,z,d,hN,hD}=extra[j];
      if(F*z*(z+1n)>=10000n*(C+1n))break;
      // If a later odd exponent is required then at least one p or a
      // larger prime also costs an extra factor of at least p.
      if(requireOdd&&F*z*z*(z+1n)>=10000n*(C+1n))break;
      let power=z;
      for(let e=2;e<=5;e++){
        power*=z;const w=10n;
        if(F*power*hD>=(C+1n)*d*w*hN)break;
        const Fnew=F*power,Cnew=C*d*w+z*w+BigInt(e);
        if(Fnew*hD>=(Cnew+1n)*hN)break;
        result.branch_tests++;
        extend(j+1,Fnew,Cnew,p,depth+1,requireOdd&&e%2===0);
      }
    }
  }
  function walk(i,F,C,last) {
    const [n,d]=gain[i];if(100n*(C+1n)*n<=BigInt(last+1)*F*d)return;
    const slot=prefixIndex++%parts;
    if(slot===split){
      result.small_terminal++;test(F,C,last);
      if(C+1n>F)extend(0,F,C,Math.max(31,last),0);
    }
    for(let j=i;j<small.length;j++){
      for(const [power,width,block]of tabs[j])walk(j+1,F*power,C*width+block,small[j]);
    }
  }
  walk(0,2n**BigInt(firstExponent),BigInt("2"+firstExponent),2);
  return result;
}

