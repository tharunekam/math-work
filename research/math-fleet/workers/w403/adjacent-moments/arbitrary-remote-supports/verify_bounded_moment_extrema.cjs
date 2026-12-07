'use strict';
function elementary(weights) {
  const r=[1n];
  for(const x of weights) {r.push(0n);for(let j=r.length-1;j>=1;j--)r[j]+=r[j-1]*x;}
  return r;
}
function extremizers(n,lo,hi,sum) {
  if(n===0){if(sum!==0)throw Error('empty sum');return {balanced:[],saturated:[]};}
  const w=hi-lo-n+1,base=n*lo+n*(n-1)/2,D=sum-base;
  if(w<0||D<0||D>n*w)throw Error('infeasible');
  const t=Math.floor(D/n),r=D%n;
  const balanced=Array.from({length:n},(_,i)=>lo+i+t+(i>=n-r?1:0));
  let ys;
  if(w===0)ys=Array(n).fill(0);
  else {const q=Math.floor(D/w),s=D%w;
    ys=Array(n-q-(s?1:0)).fill(0).concat(s?[s]:[],Array(q).fill(w));
  }
  return {balanced,saturated:ys.map((y,i)=>lo+i+y)};
}
function run(largest=14) {
  let fixtures=0,comparisons=0,strict=0,endpointCases=0,prefixCases=0,intervalCases=0;
  let digest=1469598103934665603n;const MASK=(1n<<64n)-1n;
  const mix=x=>{digest=((digest^BigInt(x))*1099511628211n)&MASK;};
  const equal=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  for(let mask=1;mask<2**largest;mask++){
    const xs=[];for(let i=0;i<largest;i++)if(Math.floor(mask/2**i)%2)xs.push(i+1);
    const n=xs.length,sum=xs.reduce((a,b)=>a+b,0);
    for(let lo=1;lo<=xs[0];lo++)for(let hi=xs[n-1];hi<=largest;hi++){
      const {balanced,saturated}=extremizers(n,lo,hi,sum);
      for(const inverse of [false,true]){
        const weights=z=>z.map(x=>1n<<BigInt(inverse?hi-x:x));
        const a=elementary(weights(balanced)),b=elementary(weights(xs)),c=elementary(weights(saturated));
        for(let j=0;j<=n;j++){
          if(!(a[j]<=b[j]&&b[j]<=c[j]))throw Error('bounds '+JSON.stringify({xs,lo,hi,j,inverse}));
          comparisons++;
          if(j>0&&j<n){
            if(!equal(xs,balanced)&&!(a[j]<b[j]))throw Error('strict minimum');
            if(!equal(xs,saturated)&&!(b[j]<c[j]))throw Error('strict maximum');
            strict+=Number(!equal(xs,balanced))+Number(!equal(xs,saturated));
          }
        }
        mix(b[1]||0n);mix(c[n]||0n);
      }
      if(hi-lo-n+1===0||sum===n*lo+n*(n-1)/2||sum===n*hi-n*(n-1)/2)endpointCases++;
      fixtures++;
      if(largest<=14&&mask%37===0) {
        const prefix=[0,hi+2];const N=hi+2;
        const ws=z=>z.map(x=>1n<<BigInt(N-x));
        const a=elementary(ws(prefix.concat(balanced))),b=elementary(ws(prefix.concat(xs))),c=elementary(ws(prefix.concat(saturated)));
        for(let j=0;j<b.length;j++)if(!(a[j]<=b[j]&&b[j]<=c[j]))throw Error('prefix');
        prefixCases++;
      }
      if(n<=5&&hi-lo<=7){
        for(let cut=n*lo+n*(n-1)/2;cut<=n*hi-n*(n-1)/2;cut++){
          const z=extremizers(n,lo,hi,cut),N=hi;
          const actual=elementary(xs.map(x=>1n<<BigInt(N-x)));
          if(sum>=cut){const upper=elementary(z.saturated.map(x=>1n<<BigInt(N-x)));for(let j=0;j<=n;j++)if(actual[j]>upper[j])throw Error('sum lower');}
          if(sum<=cut){const lower=elementary(z.balanced.map(x=>1n<<BigInt(N-x)));for(let j=0;j<=n;j++)if(actual[j]<lower[j])throw Error('sum upper');}
          intervalCases++;
        }
      }
    }
  }
  return {largestExponent:largest,fixtures,comparisons,strictComparisons:strict,endpointCases,prefixCases,sumIntervalCases:intervalCases,digest:String(digest)};
}

function moment(d,xs) {
  const es=elementary(xs.map(x=>1n<<BigInt(x)));let factor=1n,total=1n;
  for(let j=1;j<es.length;j++){factor*=BigInt(d+j-1);total+=factor*es[j];}
  return total;
}
function sharpPrefixEnvelope(value,count,prefix,cut) {
  if(count<1||prefix.length>count)return {feasible:false};
  let factorial=1n;for(let j=2;j<=count;j++)factorial*=BigInt(j);
  const quotient=value/factorial;if(quotient<1n)return {feasible:false};
  const sum=quotient.toString(2).length-1;
  const h=count-prefix.length,tailSum=sum-prefix.reduce((a,b)=>a+b,0);
  if(h===0){const fixed=moment(1,prefix);return {feasible:tailSum===0&&fixed===value,sum,lower:fixed,upper:fixed};}
  const excess=tailSum-h*cut-h*(h-1)/2;if(excess<0)return {feasible:false,sum};
  const t=Math.floor(excess/h),r=excess%h;
  const balanced=Array.from({length:h},(_,i)=>cut+i+t+(i>=h-r?1:0));
  const compressed=Array.from({length:h},(_,i)=>cut+i+(i===h-1?excess:0));
  const lower=moment(1,prefix.concat(balanced)),upper=moment(1,prefix.concat(compressed));
  return {feasible:lower<=value&&value<=upper,sum,lower,upper};
}
function prefixAudit() {
  let fixtures=0,exactZeroTails=0,exactOneTails=0;
  for(let mask=1;mask<2**12;mask++){
    const xs=[];for(let j=0;j<12;j++)if(Math.floor(mask/2**j)%2)xs.push(j+1);
    const value=moment(1,xs),sum=xs.reduce((a,b)=>a+b,0);
    for(let cut=1;cut<=14;cut++){
      const prefix=xs.filter(x=>x<cut),envelope=sharpPrefixEnvelope(value,xs.length,prefix,cut);
      if(!envelope.feasible||envelope.sum!==sum)throw Error('prefix envelope');
      const h=xs.length-prefix.length;
      if(h<=1&&!(envelope.lower===value&&envelope.upper===value))throw Error('exact tiny tail');
      if(h===0)exactZeroTails++;if(h===1)exactOneTails++;fixtures++;
    }
  }
  const empty=extremizers(0,1,3,0);
  if(empty.balanced.length||empty.saturated.length)throw Error('empty');
  return {fixtures,exactZeroTails,exactOneTails};
}
function verify() {return {box:run(),prefixEnvelope:prefixAudit()};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(),null,2));

