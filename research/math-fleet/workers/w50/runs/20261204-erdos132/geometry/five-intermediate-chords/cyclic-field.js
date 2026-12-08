'use strict';
function cyclicPinField(n,indices) {
 const divs=new Map([[1,[-1n,1n]]]);
 function divide(a,b){a=a.slice();const q=Array(a.length-b.length+1).fill(0n);for(let i=q.length-1;i>=0;i--){q[i]=a[i+b.length-1];for(let j=0;j<b.length;j++)a[i+j]-=q[i]*b[j];}if(a.some(Boolean))throw Error('cyclotomic division');return q;}
 function cyclo(n){if(divs.has(n))return divs.get(n);let c=Array(n+1).fill(0n);c[0]=-1n;c[n]=1n;for(let j=1;j<n;j++)if(n%j===0)c=divide(c,cyclo(j));divs.set(n,c);return c;}
 const cp=cyclo(n),d=(cp.length-1)/2,cs=[[2n],[0n,1n]];
 for(let j=2;j<=d;j++)cs.push([0n,...cs[j-1]].map((a,i)=>a-(cs[j-2][i]||0n)));
 const minimal=Array(d+1).fill(0n);minimal[0]=cp[d];for(let j=1;j<=d;j++)cs[j].forEach((x,i)=>minimal[i]+=cp[d+j]*x);
 if(minimal.at(-1)!==1n)throw Error('nonmonic angular polynomial');
 const C=x=>Array.from({length:d},(_,i)=>i?0n:BigInt(x)),O=C(0),I=C(1),u=d===1?C(-minimal[0]):I.map((_,i)=>BigInt(i===1));
 const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),zero=a=>!a.some(Boolean);
 function mul(a,b){const q=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)q[i+j]+=a[i]*b[j];for(let i=q.length-1;i>=d;i--)for(let j=0;j<d;j++)q[i-d+j]-=q[i]*minimal[j];return q.slice(0,d);}
 const k=sub(C(4),mul(u,u)),X=[C(2),u],Y=[O,I];for(let j=2;j<n;j++){X.push(sub(mul(u,X[j-1]),X[j-2]));Y.push(sub(mul(u,Y[j-1]),Y[j-2]));}
 const pins=indices.map(i=>[X[i],Y[i]]),old=[],diff=(p,q)=>p.map((v,i)=>sub(v,q[i]));
 for(let i=0;i<pins.length;i++)for(let j=0;j<i;j++){const [x,y]=diff(pins[i],pins[j]),h=add(mul(x,x),mul(k,mul(y,y)));if(zero(h))throw Error('repeated marked pin');if(!old.some(a=>zero(sub(a,h))))old.push(h);}
 return {d,C,O,I,u,k,add,sub,mul,zero,pins,old,minimal,X,Y};
}
module.exports={cyclicPinField};
