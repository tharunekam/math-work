export function dominoSquareSets(side,options={}) {
  const maximum = Math.min(options.maxLabel??(side>>1),side>>1), min=options.minLabel??1;
  const depth=options.depth??maximum, sets=[], used=[], lo=options.minCount??2;
  function visit(k,sum) {
    if(!sum){if(used.length>=lo)sets.push(used.slice());return;}
    if(k<min||used.length>=depth)return;
    k=Math.min(k,Math.floor(Math.sqrt(sum)));
    let upper=0;for(let v=k;v>=min&&v>k-(depth-used.length);v--)upper+=v*v;
    if(upper<sum)return;
    for(let v=k;v>=min;v--){used.push(v);visit(v-1,sum-v*v);used.pop();}
  }
  if(side%2===0)visit(maximum,side*side/2);
  return sets;
}

export function solveFourStriped(labels,side,options={}) {
  const n=labels.length, full=(1<<n)-1;
  if(n>=30)throw Error("this solver accepts at most 29 labels");
  if(labels.reduce((s,k)=>s+2*k*k,0)!==side*side||new Set(labels).size!==n)throw Error("invalid inventory");
  const sky=new Uint16Array(side), placed=[], seen=new Set(), edges=new Map();
  const edgeLimit=(1n<<BigInt(side+1))-1n, shifts=labels.map(k=>[BigInt(k),BigInt(2*k)]);
  const budget=options.nodes??100000, available=options.cache??45000;
  const stat={visited:0, exhausted:true, hits:0, edges:0};
  function widths(mask){
    if(edges.has(mask))return edges.get(mask);
    if(!mask)return 1n;
    const bit=mask & -mask, i=31-Math.clz32(bit), prior=widths(mask^bit);
    const v=(prior|(prior<<shifts[i][0])|(prior<<shifts[i][1]))&edgeLimit;
    edges.set(mask,v);return v;
  }
    const balanceMemo=new Map(), oddMask=labels.reduce((m,k,i)=>k%2?m|(1<<i):m,0);
  function balance(mask,x,y) {
    mask &= oddMask;x=Math.abs(x);y=Math.abs(y);if(x>y)[x,y]=[y,x];
    if(!mask)return x===0&&y===0;
    const key=(mask*2048+x)*2048+y;
    if(balanceMemo.has(key))return balanceMemo.get(key);
    let sum=0;for(let m=mask;m;m&=m-1)sum+=labels[31-Math.clz32(m&-m)];
    if(x+y>sum||(sum-x-y)%2)return false;
    const bit=mask&-mask,k=labels[31-Math.clz32(bit)],rest=mask^bit;
    const hit=balance(rest,x,y-k)||balance(rest,x-k,y)||balance(rest,x,y+k)||balance(rest,x+k,y);
    balanceMemo.set(key,hit);return hit;
  }
    const quarterSum=(origin,length) => {
    const pre=[0,1,1,0,0];
    return pre[(origin+length)%4]-pre[origin%4];
  };
  const targetFour=side*quarterSum(0,side);
  const fourCache=new Map(), diameter=2*labels.reduce((sum,k)=>sum+k,0);
  const center=1n<<BigInt(diameter);
  const allowed=labels.map(k=>{
    const out=new Set();
    for(const [w,h] of [[k,2*k],[2*k,k]])for(let j=0;j<4;j++)out.add(h*quarterSum(j,w));
    return [...out];
  });
  function quarterOptions(mask){
    if(mask===0)return center;if(fourCache.has(mask))return fourCache.get(mask);
    const bit=mask&-mask,i=31-Math.clz32(bit),base=quarterOptions(mask^bit);let opt=0n;
    for(const val of allowed[i])opt|=(val<0?base>>BigInt(-val):base<<BigInt(val));
    fourCache.set(mask,opt);return opt;
  }
  function possibleFour(mask,x,y){
    const a=diameter+Math.abs(x-targetFour),b=diameter+Math.abs(y-targetFour);
    if(a>2*diameter||b>2*diameter)return false;
    const choices=quarterOptions(mask);return ((choices>>BigInt(a))&1n)!==0n&&((choices>>BigInt(b))&1n)!==0n;
  }
  function visit(mask,xBalance=0,yBalance=0,xReal=0,yReal=0,xImag=0,yImag=0) {
    if(!possibleFour(mask,xReal,yReal)||!possibleFour(mask,xImag,yImag))return null;
    if(!balance(mask,xBalance,yBalance))return null;
    if(!mask)return placed.map(x=>x.slice());
    if(stat.visited++>=budget){stat.exhausted=false;return null;}
    let x=0;for(let i=1;i<side;i++)if(sky[i]<sky[x])x=i;
    let y=sky[x],end=x+1;while(end<side&&sky[end]===y)end++;
    const w=end-x,h=side-y, edgeWidths=widths(mask);
    if(!(edgeWidths>>BigInt(w)&1n)){stat.edges++;return null;}
    for(let j=end;j<side;j++)if(sky[j]===y){let e=j+1;while(e<side&&sky[e]===y)e++;if(!(edgeWidths>>BigInt(e-j)&1n)){stat.edges++;return null;}j=e-1;}
    for(let i=0;i<n;i++)if((mask>>i&1)&&labels[i]>h)return null;
    let key;if(seen.size<available){key=mask+"|"+(placed[0]?.[0]??0)+"|"+String.fromCharCode(...sky);if(seen.has(key)){stat.hits++;return null;}}
    for(let i=0;i<n;i++){if(!(mask>>i&1))continue;const k=labels[i];
      for(let r=0;r<(placed.length?2:1);r++){
        const a=r?k:2*k,b=r?2*k:k;if(a>w||b>h)continue;
        if(placed.length && k>placed[0][0] && (x===0||x+a===side) && (y===0||y+b===side))continue;
        const next=mask^(1<<i);
        if(w>a && !(widths(next)>>BigInt(w-a)&1n))continue;
        sky.fill(y+b,x,x+a);placed.push([k,x,y,a,b]);
        const out=visit(next,xBalance+(a%2?(x%2?-k:k):0),yBalance+(b%2?(y%2?-k:k):0),xReal+b*quarterSum(x,a),yReal+a*quarterSum(y,b),xImag+b*quarterSum(x+3,a),yImag+a*quarterSum(y+3,b));
        placed.pop();sky.fill(y,x,x+a);
        if(out||!stat.exhausted)return out;
      }
    }
    if(key && seen.size<available)seen.add(key);
    return null;
  }
  const solution=visit(full);
  return {solution,...stat};
}

export function expandDominoes(dominoes) {
  return dominoes.flatMap(([k,x,y,w,h])=>{
    if (![k,x,y,w,h].every(Number.isInteger)||k<=0||x<0||y<0||Math.min(w,h)!==k||Math.max(w,h)!==2*k)throw Error("invalid scaled domino");
    const j=2*k-1,m=2*k;
    if(w>h)return [[j,2*x,2*y,j,m],[m,2*x+j,2*y,m+1,m]];
    return [[j,2*x,2*y,m,j],[m,2*x,2*y+j,m,m+1]];
  });
}
