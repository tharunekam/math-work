export function solveSixOddAligned(labels,side,options={}) {
  if(side%2!==0||labels.filter(k=>k%2).length!==6)throw Error("an even square with six odd labels is required");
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
    const v=(prior|(labels[i]%2?0n:prior<<shifts[i][0])|(prior<<shifts[i][1]))&edgeLimit;
    edges.set(mask,v);return v;
  }
    const balanceMemo=new Map(), oddMask=labels.reduce((m,k,i)=>k%2?m|(1<<i):m,0);
  function countMask(mask,x,y){
    mask&=oddMask;x=Math.abs(x);y=Math.abs(y);
    if(!mask)return (!x&&!y)?1:0;
    const id=(mask*2048+x)*2048+y;if(balanceMemo.has(id))return balanceMemo.get(id);
    let sum=0;for(let m=mask;m;m&=m-1)sum+=labels[31-Math.clz32(m&-m)];
    if(x+y>sum||(sum-x-y)%2)return 0;
    const bit=mask&-mask,k=labels[31-Math.clz32(bit)],r=mask^bit;
    const result=((countMask(r,x-k,y)|countMask(r,x+k,y))<<1)|countMask(r,x,y-k)|countMask(r,x,y+k);
    balanceMemo.set(id,result);return result;
  }
  function mixedBalance(mask,x,y,a,b,c,d) {
    let v=countMask(mask,x,y);if(!v)return false;
    const nx=Math.max(Math.abs(a),Math.abs(b)),ny=Math.max(Math.abs(c),Math.abs(d));let count=0;
    for(let m=mask&oddMask;m;m&=m-1)count++;
    for(let j=nx;j<=count-ny;j+=2)if(v&(1<<j))return true;
    return false;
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
  const thirds=(p,length)=>[0,1,0][(p+length)%3]-[0,1,0][p%3];
  const thirdCache=new Map(), thirdCenter=1n<<BigInt(diameter);
  function thirdOptions(mask) {
    if(!mask)return thirdCenter;if(thirdCache.has(mask))return thirdCache.get(mask);
    const bit=mask&-mask,k=labels[31-Math.clz32(bit)], prior=thirdOptions(mask^bit);
    let v=prior;
    if(k%3){const a=BigInt(k),b=2n*a;v|=(prior<<a)|(prior>>a)|(prior<<b)|(prior>>b);}
    thirdCache.set(mask,v);return v;
  }
  function thirdFeasible(mask,x,y,z,t) {
    const v=thirdOptions(mask),a=side*thirds(0,side),b=side*thirds(1,side);
    for(const num of [x-a,y-a,z-b,t-b,(z+x)-(a+b),(t+y)-(a+b)]) {
      if(Math.abs(num)>diameter||!(v>>(BigInt(diameter+Math.abs(num)))&1n))return false;
    }return true;
  }

  function visit(mask,xBalance=0,yBalance=0,xReal=0,yReal=0,xImag=0,yImag=0,mxr=0,mxi=0,myr=0,myi=0,x3=0,y3=0,z3=0,t3=0) {
    if(!thirdFeasible(mask,x3,y3,z3,t3))return null;
    if(!possibleFour(mask,xReal,yReal)||!possibleFour(mask,xImag,yImag))return null;
    if(!mixedBalance(mask,xBalance,yBalance,mxr,mxi,myr,myi))return null;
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
      for(let r=0;r<(k%2?1:2);r++){
        const a=r?k:2*k,b=r?2*k:k;if(a>w||b>h)continue;
        if(placed.length && k>placed[0][0] && (x===0||x+a===side) && (y===0||y+b===side))continue;
        const next=mask^(1<<i);
        if(w>a && !(widths(next)>>BigInt(w-a)&1n))continue;
        sky.fill(y+b,x,x+a);placed.push([k,x,y,a,b]);
        const out=visit(next,xBalance+(a%2?(x%2?-k:k):0),yBalance+(b%2?(y%2?-k:k):0),xReal+b*quarterSum(x,a),yReal+a*quarterSum(y,b),xImag+b*quarterSum(x+3,a),yImag+a*quarterSum(y+3,b),mxr+(a%2?(x%2?-1:1)*quarterSum(y,b):0),mxi+(a%2?(x%2?-1:1)*quarterSum(y+3,b):0),myr+(b%2?(y%2?-1:1)*quarterSum(x,a):0),myi+(b%2?(y%2?-1:1)*quarterSum(x+3,a):0),x3+b*thirds(x,a),y3+a*thirds(y,b),z3+b*thirds(x+1,a),t3+a*thirds(y+1,b));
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
