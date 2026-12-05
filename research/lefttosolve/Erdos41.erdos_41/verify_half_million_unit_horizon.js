"use strict";

// Finite unit-cubic obstruction. All quantities contributing to the result
// are integers, including the physical bucket endpoints and pair weights.
function isqrt(n) {
  if(n<2n) return n;
  let x=1n<<BigInt((n.toString(2).length+1)>>1);
  for(;;) {const y=(x+n/x)>>1n; if(y>=x)return x;x=y;}
}
function certificate(n,M,radius,k,grid,parts,correctDuplicates=false) {
  const scale=10n**16n;
  const split=BigInt(parts);
  const h=radius**3n;
  if(h%16n || h%split) throw Error("nonintegral smoothing subdivision");
  if(k<2n || k>n) throw Error("invalid anchor count");
  const ranks=[];
  for(let prev=0n;prev<n;) {
    let r=(grid+1n)*prev/grid;
    if(r<=prev)r=prev+1n;
    if(r>n)r=n;
    const num=M*(n-r)**4n,den=r*n**4n;
    const lambda=num>=den ? scale : scale*num/den;
    ranks.push({c:r-prev, r, cube:r**3n,lambda});
    prev=r;
  }
  const end=[h/16n];
  while(end.at(-1)<2n*n**3n+h) end.push(((grid+1n)*end.at(-1)+grid-1n)/grid);
  const mass=new Array(end.length).fill(0n);
  const total=ranks.reduce((s,row)=>s+row.c*row.lambda,0n);
  const max=ranks.reduce((s,row)=>s>row.lambda?s:row.lambda,0n);
  let pairs=0n;
  for(let i=0;i<ranks.length;i++) {
    const a=ranks[i],pos=new Array(parts).fill(0);
    for(let j=i;j<ranks.length;j++) {
      const b=ranks[j],mult=a.c*b.c*(i===j?1n:2n);
      const v=isqrt((a.lambda+b.lambda)/2n);
      if(2n*v*v>a.lambda+b.lambda)throw Error("pair charge");
      const count=mult*v, base=a.cube+b.cube;
      for(let l=0;l<parts;l++) {
        const s=base+BigInt(l+1)*h/split;
        while(end[pos[l]]<s)pos[l]++;
        if(pos[l]>0 && end[pos[l]-1]>=s) throw Error("incorrect physical bucket");
        mass[pos[l]]+=count;
      }
      pairs+=mult;
    }
  }
  if(pairs!==n*n)throw Error("incomplete rank coverage");
  const stack=[];
  for(let i=0;i<end.length;i++) {
    let value=mass[i],width=end[i]-(i ? end[i-1] : 0n);
    while(stack.length && stack.at(-1).value*width<value*stack.at(-1).width) {
      const block=stack.pop();value+=block.value;width+=block.width;
    }
    stack.push({value,width});
  }
  let lowerScaled=0n;
  for(let i=0;i<stack.length;i++) {
    const b=stack[i];
    if(i && stack[i-1].value*b.width<b.value*stack[i-1].width)throw Error("increasing test");
    lowerScaled+=b.value*b.value/b.width;
  }
  const upperDen=h*(k-1n);
  const gapNumerator=correctDuplicates ? h+2n*k**3n+k*(k-1n)*(k-2n)/3n : 2n*(h+2n*k**3n);
  const upperNum=2n*total*upperDen+2n*n*total*(k-1n)+2n*n*max*gapNumerator;
  const left=lowerScaled*upperDen, right=split*split*upperNum;
  return {n:String(n),smoothingWidth:String(h),rankBlocks:ranks.length,
    physicalBuckets:end.length,testBlocks:stack.length,anchorCount:String(k),
    pairCharge:String(total),smoothingParts:parts,lowerScale:String(split*split),
    lowerScaled:String(lowerScaled),
    upperNumerator:String(upperNum),upperDenominator:String(upperDen),
    strictMarginPPM:String((left-right)*1000000n/right),strict:left>right};
}
const report=[certificate(500000n,5600n,2800n,1764n,80n,4),
  certificate(175000n,3000n,1236n,740n,320n,12,true)];
if(!report.every(r=>r.strict))throw Error("strict lower/upper separation failed");
if(typeof console!=="undefined")console.log(JSON.stringify(report));
