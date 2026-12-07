function choose(n,k) {
  if(k>n)return 0n;
  let v=1n;
  for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);
  return v;
}
function momentRow(h,p) {
  const base=BigInt(h*p);
  return [...Array(p).keys()].map(j=>{
    let r=1,s=0n,f=1n;
    for(let i=0;i<h;i++){r=r*j%p;s+=BigInt(r)*f;f*=base;}
    return s;
  }).sort((a,b)=>a<b?-1:a>b?1:0);
}
function verifyBh(row,h) {
  const sums=new Set();
  function visit(start,left,s) {
    if(!left) {
      if(sums.has(s))throw Error('repeated h-sum');sums.add(s);return;
    }
    for(let i=start;i<row.length;i++)visit(i,left-1,s+row[i]);
  }
  visit(0,h,0n);
  if(BigInt(sums.size)!==choose(row.length+h-1,h))throw Error('sum size');
  return sums.size;
}
function sliding(row,R,h) {
  const events=new Map(),add=(x,n)=>events.set(x,(events.get(x)||0)+n);
  for(const a of row){add(a-R,1);add(a,-1);}
  const keys=[...events.keys()].sort((a,b)=>a<b?-1:a>b?1:0);
  let n=0,max=0,energy=0n,critical=0n;
  for(let i=0;i<keys.length-1;i++) {
    n+=events.get(keys[i]);max=Math.max(n,max);
    const length=keys[i+1]-keys[i];
    energy+=length*BigInt(n*(n-1));
    if(n>1)critical+=length*BigInt(n-1)**BigInt(h);
  }
  let triangular=0n;
  for(let j=0;j<row.length;j++)for(let i=0;i<j;i++){
    const d=row[j]-row[i];if(d<R)triangular+=2n*(R-d);
  }
  if(energy!==triangular)throw Error('sliding identity');
  return {max,energy,critical};
}
function main(){
  const out=[];
  for(const h of [2,3,4,5])for(const p of [7,11,13,17]){
    const row=momentRow(h,p),sumCount=verifyBh(row,h);
    const diam=row.at(-1)-row[0],ranges=[1n,diam/17n+1n,diam/4n+1n,diam+1n,2n*(diam+1n)];
    let fact=1n;for(let i=2;i<=h-2;i++)fact*=BigInt(i);
    for(const R of ranges)for(const L of ranges){
      const local=sliding(row,R,h),anchor=sliding(row,L,h),large=BigInt(h-1)*(R-1n)*(R+2n*BigInt(h-2)*(L-1n));
      if(anchor.max<2)continue;
      const K=choose(anchor.max+h-4,h-2);
      if(K*local.energy>large)throw Error('two-scale bound');
      if(L===R&&local.critical>fact*large)throw Error('critical integral');
      if(R===2n*(diam+1n)&&local.critical<(diam+1n)*BigInt(p-1)**BigInt(h))throw Error('sharp scale order');
      out.push({h,p,sumCount,R:String(R),L:String(L),occupancy:local.max,anchorOccupancy:anchor.max,
        triangle:String(local.energy),criticalMoment:String(local.critical),charged:String(K*local.energy),bound:String(large)});
    }
  }
  return out;
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));