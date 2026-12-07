export function candidates(){
 const P=510510, divisors=new Set(),gcd=(x,y)=>y?gcd(y,x%y):x,lcm=(x,y)=>x/gcd(x,y)*y;
 function factors(n){const a=[];for(let p=2;p*p<=n;p++)if(n%p===0){a.push(p);while(n%p===0)n/=p;}if(n>1)a.push(n);return a;}
 const phi=n=>factors(n).reduce((t,p)=>t/p*(p-1),n);
 for(const d of [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16]){const n=P*d;for(let k=1;k*k<=n;k++)if(n%k===0){divisors.add(k);divisors.add(n/k);}}
 const orders=[...divisors].filter(n=>30%n!==0&&phi(n)<=992).sort((a,b)=>a-b);
 const prime=n=>{for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>=2;};
 const rings=new Map;
 function split(L,serial){const key=L+','+serial;if(rings.has(key))return rings.get(key);let l=1,found=0;while(found<=serial){l+=L;if(prime(l))found++;}
 if(l*l>Number.MAX_SAFE_INTEGER)throw Error('residue product range');
 const pow=(x,n)=>{let y=1;while(n){if(n%2)y=y*x%l;x=x*x%l;n=Math.floor(n/2);}return y;};
 const ps=factors(L);let g;for(let h=2;h<l;h++){let v=pow(h,(l-1)/L);if(v!==1&&ps.every(p=>pow(v,L/p)!==1)){g=v;break;}}
 if(!g)throw Error('split root missing');let W=[1];for(let i=1;i<L;i++)W.push(W.at(-1)*g%l);
 const rr={l,W,pow};rings.set(key,rr);return rr;}
 const charts=[];for(let b=1;b<=4;b++)for(let c=b+1;c<=4;c++){
  const x=[0,b,c];for(let i=0;i<3;i++)charts.push({rays:x,leg:i,base:x.filter((_,j)=>i!==j).map(y=>y-x[i]),tested:0,passed:[]});}
 for(const N of orders){const L=lcm(30,N),mult=L/N;
  for(const ch of charts){const add=(a,t)=>((a*L/30+t)%L+L)%L;
   for(let j=1;j<N;j++){if(gcd(j,N)!==1||6*Math.min(j,N-j)>=N)continue;ch.tested++;
    const e=j*mult;let good=true;
    for(let serial=0;serial<2&&good;serial++){const {l,W,pow}=split(L,serial),norm=n=>(n%l+l)%l,w=t=>W[(t%L+L)%L];
      // Numerator and denominator of the doubled direction of U/V.
      const [b,c]=ch.base, t=norm(1-w(add(b,0))),s=norm(1-w(add(c,0))),tb=norm(1-w(add(-b,0))),sb=norm(1-w(add(-c,0)));
      const fg=h=>{let z=w(h*e);return [norm(t-z)*norm(sb*z-1)%l,norm(tb*z-1)*norm(s-z)%l];};
      const [f,g]=fg(1);if(pow(f,L)!==pow(g,L)){good=false;break;}
      for(const h of [31,61,151]){const [u,v]=fg(h);if(u*pow(g,h)%l!==v*pow(f,h)%l){good=false;break;}}
    }
    if(good)ch.passed.push([j,N]);}
  }
 }
 return {orders,checked:charts.reduce((s,v)=>s+v.tested,0),charts};
}