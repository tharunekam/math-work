function mixedTrial(q,a,k,C=1000) {
 const h=a*q*3**k,T=2*h,L=h*C;if(!Number.isSafeInteger(L))throw Error('range');
 const ps=[];for(let x=2;x<1000;x++)if(ps.every(p=>x%p))ps.push(x);
 const pos=[],identity=(n,p)=>{let A=0n,B=1n;for(const bit of n.toString(2)){const X=A*((2n*B-A+p)%p)%p,Y=(A*A+B*B)%p;if(bit==='1'){A=Y;B=(X+Y)%p}else{A=X;B=Y;}}return A===0n&&B===1n;};let checked=0,attempts=0;
 for(const sign of [-1,1]){const step=sign===1?2*h:h,N=Math.floor((L-sign)/step),keep=new Uint8Array(N+1).fill(1);
   for(const p of ps){if(step%p===0)continue;let idx=1;for(;idx<=p;idx++)if((idx*(step%p)+p+sign)%p===0)break;
   for(let i=idx;i<=N;i+=p)if(i*step+sign!==p)keep[i]=0;}
   attempts+=N;for(let i=1;i<=N;i++)if(keep[i]){checked++;const p=BigInt(i*step+sign);
      if(identity(T,p)&&[2,3,q].every(f=>T%f!==0||!identity(T/f,p)))pos.push(String(p));}}
 return {q,a,k,h:String(h),bound:String(L),attempts,checked,candidates:[...new Set(pos)].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1)};
}
function mixedFinite(q,records,core) {
  const D=1n<<80n,reg=30774088320338620953867n,up=(a,b)=>(a+b-1n)/b,rt=n=>{let a=0n,b=1n;while(b**3n<=n)b*=2n;while(a+1n<b){const m=(a+b)/2n;if(m**3n<=n)a=m;else b=m;}return a;};
  const c=core[q]??core[1];const rec=Object.fromEntries(records.map(r=>[r.a+'-'+r.k,r]));
  function evaluate(cut,from) {let charge=up(4000n*D,3n**21n);for(const a of [1,2])for(let k=from;k<=64;k++){
     const h=BigInt(a*q)*3n**BigInt(k),e=k===0?(a===1?h:h/2n):(a===1?2n*h/3n:h/3n),r=rec[a+'-'+k],wa=k===0?1n:9n,wb=k===0?1n:4n,c=rt(864n*BigInt(a*a)*h*h);
     if(r){const L=BigInt(r.bound),n=(10n+7n*e)/(10n*BigInt(L.toString(2).length-1)),load=p=>{const y=48n*h*h/p,z=y>c?y:c;return z<2n*h?z:2n*h;};
       for(const p of r.candidates)charge+=up(D*wa*load(BigInt(p)),wb*h*h);
       charge+=up(D*wa*n*load(L),wb*h*h);
     } else {if(k===0)throw Error('missing base');const n=(10n+7n*e)/(10n*BigInt((h-1n).toString(2).length-1)),H=10n+7n*BigInt(n.toString(2).length);
       charge+=up(D*wa*n*c,wb*h*h)+up(D*wa*48n*(3n*h-1n)*H,wb*2n*h*(h-1n)*10n);}
  }
  const fractions=cut.parities.map(p=>({num:String(BigInt(p.base)*D-BigInt(p.total)*(charge+reg)),den:String(BigInt(p.total)*D)}));
  return {q,from,charge:String(charge),fractions,minimum:Math.min(...fractions.map(x=>Number(x.num)/Number(x.den)))};
  }
  const generic=evaluate(core[1],0);if(c===core[1])return generic;const adapted=evaluate(c,c.J+2);return adapted.minimum>=generic.minimum?adapted:generic;
}
export {mixedTrial,mixedFinite};
