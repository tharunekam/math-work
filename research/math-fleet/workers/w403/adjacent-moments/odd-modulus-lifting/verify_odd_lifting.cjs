"use strict";
const assert=require("node:assert/strict");

function mod(x,m){return ((x%m)+m)%m;}
function power(a,n,m){let acc=1n;for(a=mod(a,m);n;n>>=1n,a=a*a%m)if(n&1n)acc=acc*a%m;return acc;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function choose(n,k){let v=1n;for(let j=1n;j<=k;j++)v=v*(n+1n-j)/j;return v;}
function direct(d,exponents,m){
  if(!exponents.length)return 1n;
  const [e,...xs]=exponents;
  return (direct(d,xs,m)+d*power(2n,e,m)*direct(d+1n,xs,m))%m;
}
function displacement(s,t){return s.reduce((a,b)=>a+b,0n)-t.reduce((a,b)=>a+b,0n);}
function next(last,parity){const a=last+1n;return a+mod(BigInt(parity)-a,2n);}
function complete(prefixS,prefixT,c,n,h,D,k){
  assert(c-prefixS.length>=3 && n-prefixT.length>=3 && c%3!==1);
  const s=prefixS.slice(),t=prefixT.slice();let top=h;
  const place=(set,parity)=>{top=next(top,parity);set.push(top);};
  for(let i=0;i<c-prefixS.length-3;i++)place(s,0);
  const sigma=s.reduce((a,e)=>a+(e%2n?-1n:1n),0n);
  const target=c%3===0?0n:1n;
  const oddFlexible=Number(mod(target-sigma-3n,3n));
  for(let i=0;i<2;i++)place(s,i<oddFlexible?1:0);
  place(s,0);
  top=h;
  for(let i=0;i<n-prefixT.length-3;i++)place(t,0);
  top+=1n;t.push(top,top+1n);top+=1n;
  place(t,Number(mod(displacement(s,t)-D,2n)));
  const delta=D-displacement(s,t);assert.equal(delta%2n,0n);
  if(delta>0n)s[s.length-1]+=delta;else t[t.length-1]-=delta;
  const m=3n**BigInt(k);
  const base=mod(direct(1n,s,m)-direct(3n,t,m),m);
  const unit=mod(power(2n,s.at(-1),m)*direct(2n,s.slice(0,-1),m)
                -3n*power(2n,t.at(-1),m)*direct(4n,t.slice(0,-1),m),m);
  assert.equal(gcd(unit,3n),1n);
  let j=0n,step=1n;
  for(let i=1;i<k;i++,step*=3n){
    const modulus=step*9n;
    const z=[0n,1n,2n].map(d=>j+d*step).find(x=>mod(base+(power(4n,x,modulus)-1n)*unit,modulus)===0n);
    assert.notEqual(z,undefined);j=z;
  }
  s[s.length-1]+=2n*j;t[t.length-1]+=2n*j;
  assert.equal(displacement(s,t),D);
  assert.deepEqual(s.filter(x=>x<=h),prefixS);assert.deepEqual(t.filter(x=>x<=h),prefixT);
  assert.equal(new Set(s).size,c);assert.equal(new Set(t).size,n);
  assert(t.some(x=>t.includes(x+1n)));
  assert.equal(direct(1n,s,m),direct(3n,t,m));
}

function repeated(d,count,weight,m){
  let falling=1n,w=1n,sum=1n;
  for(let j=1n;j<=count;j++){
    falling=falling*(count-j+1n)%m;if(!falling)break;
    w=w*weight%m;
    sum=(sum+choose(j+d-1n,d-1n)*falling*w)%m;
  }
  return sum;
}
function grouped(d,count,weight,extra,m){
  if(!extra.length)return repeated(d,count,weight,m);
  const [u,...ys]=extra;
  return (grouped(d,count,weight,ys,m)+d*u*grouped(d+1n,count,weight,ys,m))%m;
}
function factorialBins(orders){
  const unit=1n<<144n, out={};let lo=unit,hi=unit,exp=0,prev=0;
  for(const stop of orders){
    while(prev<stop){
      const to=Math.min(prev+256,stop);let a=1n;
      for(let j=prev+1;j<=to;j++)a*=BigInt(j);
      lo*=a;hi*=a;
      const drop=BigInt(lo.toString(2).length-145);
      exp+=Number(drop);lo>>=drop;hi=(hi+(1n<<drop)-1n)>>drop;prev=to;
    }
    assert(unit<=lo && hi*(1n<<14n)<2n*unit*((1n<<14n)-1n));
    out[stop]=exp;
  }
  return out;
}

let cases=0;
for(const h of [2,4,7])for(const extra of [0,1,2])for(const D of [-101n,6n,103n])for(const k of [1,3,7,12]){
  const ps=[1n,...(h>3?[3n]:[])],pt=[1n,...(h>4?[4n]:[])];
  let c=ps.length+3+extra;if(c%3===1)c++;
  complete(ps,pt,c,pt.length+3+extra,BigInt(h),D,k);cases++;
}
const M=4095n,c=1759365n,n=3864027n,bins=factorialBins([Number(c),Number(n+2n)]);
const D=bins[Number(n+2n)]-bins[Number(c)]-1;
assert.equal(D,45014153);
const a=c-2n,b=n-3n;
const sx=[power(2n,14n,M),power(2n,8n,M)],tx=[power(2n,14n,M),power(2n,15n,M),1n];
const us=1n,ut=power(2n,7n,M);
const vs=grouped(1n,a,us,sx,M),vt=grouped(3n,b,ut,tx,M);
const ds=us*grouped(2n,a-1n,us,sx,M)%M,dt=3n*ut*grouped(4n,b-1n,ut,tx,M)%M;
assert.deepEqual([vs,vt,ds,dt,mod(ds-dt,M)],[994n,994n,1562n,2676n,2981n]);
assert.equal(gcd(ds-dt,M),1n);
assert.equal(mod(14n+8n-(14n+15n+7n*b),12n),BigInt(D%12));
console.log(JSON.stringify({general_constructions:cases,factorial_binary_exponents:bins,
  displacement:D,modulus:Number(M),common_residue:Number(vs),ordinary_slope:Number(ds),
  exceptional_slope:Number(dt),unit_difference:Number(mod(ds-dt,M))},null,2));
