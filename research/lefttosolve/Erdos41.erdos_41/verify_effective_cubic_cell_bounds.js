'use strict';
const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
const r={pastWindows:0,dyadicShifts:0,signedRows:0};
for(let M=0;M<(1<<13);M++)for(const L of [1,2,4])for(const B of [3,6,8]){
  const bad=[];
  for(let k=0;k<13;k++)if(M&(1<<k)){
    let old=false;for(let j=0;j<k;j++)if(M&(1<<j))if(k-j>=L && k-j<=L+B) old=true;
    if(!old)bad.push(k);
  }
  for(let st=0;st<13;st++){
    assert(bad.filter(x=>x>=st&&x<=st+B).length<=L,'predecessor block cap');
    ++r.pastWindows;
  }
}
function avg(mask,width,n){const v=[];for(let i=0;i<n;i+=width){
  let count=0;for(let j=0;j<width;j++)count+=(mask>>(i+j))&1;
  for(let j=0;j<width;j++)v.push(n*count/width);
}return v;}
function corr(v,h){return v.reduce((a,x,i)=>a+x*(v[i+h]||0),0);}
const n=16;
for(let m=0;m<1<<n;m++)for(const [w0,w1] of [[8,4],[8,2],[4,1]]){
  const a=avg(m,w0,n),b=avg(m,w1,n);
  const err=a.reduce((s,x,i)=>s+(x-b[i])**2,0);
  assert(corr(b,0)-corr(a,0)===err,'orthogonal bin energy');
  for(const h of [0,1,2,3]){
    const delta=corr(b,h)-corr(a,h);
    assert(delta*delta<=4*n*n*n*err,'Cauchy correlation transport');
    assert(corr(a,0)-corr(a,h)<=(n/w0+1)*h*n*n,'step shift bound');++r.dyadicShifts;
  }
}
function b3(a){const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)
  for(let k=j;k<a.length;k++){const x=a[i]+a[j]+a[k];if(s.has(x))return false;s.add(x);}return true;}
const a=[0];for(let x=1;a.length<13;x++)if(b3([...a,x]))a.push(x);
for(let H=1;H<=a.at(-1);H*=2){
  const signed=new Set();let count=0;
  for(const x of a)for(const y of a)for(const z of a){
    if(!(H<x&&x<y&&y<z))continue;
    const v=x+y-z;if(Math.abs(v)>H)continue;
    assert(!signed.has(v),'cross-shell signed uniqueness');signed.add(v);count++;
  }
  assert(count<=2*H+1,'absolute budget cap');r.signedRows+=count;
}
console.log(JSON.stringify(r));
