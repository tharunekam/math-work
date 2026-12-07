import assert from "node:assert/strict";
function run(){
  let lists=0,exact=0,strict=0,bothSigns=0,combined=0;
  const seq=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0);
  function check(w,x,h){const m=sum(w),T=sum(x.map((v,i)=>w[i]*v)),E=sum(x.map((v,i)=>w[i]*v*v));
    const P=sum(x.map((v,i)=>sum(x.map((u,j)=>w[i]*w[j]*Math.min(v,u)))));
    const left=P*h**3-h*h*T*T-3*(h*T-E)**2;assert.ok(Number.isSafeInteger(left)&&left>=0);
    let expanded=0;
    for(let l=0;l<h;l++){const f=sum(x.map((v,i)=>v>l?w[i]:0)),q=6*(E-h*T),a=(h**3)*f-T*h*h+q*h/2-q*l;
      // Integral on [l,l+1] of (a-qx)^2 multiplied by twelve.
      expanded+=12*a*a-12*a*q+4*q*q;}
    assert.equal(expanded,12*h**3*left);lists++;if(left===0)exact++;else strict++;
    return {T,E,P,G:m*T-P,lower:h*h*T*T+3*(h*T-E)**2};
  }
  for(let n=2;n<=5;n++)for(let c=0;c<600;c++){const w=seq(n).map(i=>1+(i*c+5*i+c)%5),U=seq(n).map(i=>(i*i*c+3*c+7*i)%11),m=sum(w);
    for(const t of [2,4,7]){const e=U.map(v=>Math.max(0,v-t)),r=U.map(v=>Math.max(0,t-v)),H=Math.max(1,...e),R=Math.max(1,...r),a=check(w,e,H),b=check(w,r,R);
      const g=sum(U.map((v,i)=>sum(U.slice(0,i).map((u,j)=>w[i]*w[j]*Math.abs(v-u)))));assert.equal(g,a.G+b.G);
      const scale=H**3*R**3;assert.ok((m*(a.T+b.T)-g)*scale >= a.lower*R**3+b.lower*H**3);
      if(a.T*b.T)bothSigns++;combined++;
    }
  }
  let prices=0;
  for(let i=0;i<=8;i++)for(let j=0;j<=8;j++)for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let p=0;p<=a;p++)for(let q=0;q<=b;q++){
    assert.ok(p*i+q*j<=Math.max(p,q)*(i+j));prices++;}
  return {lists,exact,strict,combined,bothSigns,prices};
}
console.log(JSON.stringify(run(),null,2));
