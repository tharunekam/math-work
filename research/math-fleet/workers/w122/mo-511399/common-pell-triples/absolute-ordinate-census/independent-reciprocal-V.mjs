import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
function allVFromProducts(lower,upper,gap=3000000,cutoff=1000000,required=3){
  if(lower<1||upper>20000000)throw Error('exact integer range');
  const lp=new Uint32Array(upper+1),ps=[];
  for(let p=2;p<=upper;p++)if(!lp[p]){ps.push(p);for(let k=p;k<=upper;k+=p)if(!lp[k])lp[k]=p}
  function factors(n){
    const a=[];function remove(p){let v=0;while(n%p===0){n/=p;v++}if(v)a.push([p,v])}
    if(n<=upper){while(n>1)remove(lp[n])}else{for(const p of ps){if(p*p>n)break;if(n%p===0)remove(p)}if(n>1)a.push([n,1])}
    return a;
  }
  function divisors(f,low,high,visit,multiple=1){
    function rec(j,v){if(v>high)return;if(j===f.length){if(v>=low)visit(v);return}const [p,e]=f[j];for(let z=0;z<=e*multiple&&v<=high;z++,v*=p)rec(j+1,v)}
    rec(0,1);
  }
  const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
  let rows=0,eligible=0,tests=0,positive=0,largest=0;const controls=[];
  for(let V=lower;V<=upper;V++){
    if(V*V+V<=gap)continue;
    divisors(factors(V),1,Math.floor(Math.sqrt(V)),n=>{
      const w=V/n;if(w<=n)return;
      const g=gcd(w-n,V),r=(w-n)/g,t=V/g,t2=t*t;
      const minQ=Math.max(1,r*(n+gap+1)-t);
      const maxP=Math.floor(t2/minQ);
      if(maxP<1)return;
      function assess(P){
        const Q=t2/P;if((P+t)%r || (Q+t)%r)return;
        const l=(P+t)/r,k=(Q+t)/r,D=k-n;if(D<=gap)throw Error('gap');
        rows++;
        const ylist=[];divisors(factors(D),cutoff+1,D,y=>ylist.push(y));
        if(ylist.length<required)return;
        const U=BigInt(l)*BigInt(k+w),B=BigInt(l)*BigInt(w),C=BigInt(w)*BigInt(l-n),S=lcm(lcm(U,B),C);
        const a=S/U,b=S/B,c=S/C,A=a*b*c;
        if((1n+a)*(1n+b)*(1n+c)>BigInt(D)**2n)return;
        eligible++;let count=0;
        for(const yy of ylist){
          const y=BigInt(yy),target=y*y,F=target/A;
          let x=BigInt(Math.floor(Math.cbrt(Number(F))));
          while(x*x*x>F)x--;while((x+1n)**3n<=F)x++;
          tests++;if(x>0n&&(1n+a*x)*(1n+b*x)*(1n+c*x)===target){
            count++;if(controls.length<10)controls.push({V,k,l,n,w,abc:[a,b,c].map(String),x:String(x),y:String(y)});
          }
        }
        if(count)positive++;largest=Math.max(largest,count);
      }
      if(maxP<=25){for(let P=1;P<=maxP;P++)if(t2%P===0)assess(P)}
      else divisors(factors(t),1,maxP,assess,2);
    });
  }
  return {lower,upper,gap,cutoff,required,rows,eligible,tests,positive,largest,controls};
}
const data=read('./reciprocal-V-receipt.json'),stats={rows:0,eligible:0,tests:0,positive:0};
assert.equal(data.byV[0].lower,1);assert.equal(data.byV.at(-1).upper,10000000);
for(let j=0;j<data.byV.length;j++){
 const e=data.byV[j];if(j)assert.equal(e.lower,data.byV[j-1].upper+1);
 const r=allVFromProducts(e.lower,e.upper);assert.deepEqual(r,e);for(const k of Object.keys(stats))stats[k]+=r[k];
}
assert.deepEqual(stats,{rows:7882470,eligible:6029249,tests:102268880,positive:0});
assert.deepEqual(allVFromProducts(40572,40572,900,10),data.independentControl);
assert.deepEqual(allVFromProducts(1,40572,100000,100000,1),data.twoComplement);
console.log(JSON.stringify({stats,twoComplement:data.twoComplement,controls:data.independentControl.controls}));
