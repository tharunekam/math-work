function oblique({n,dLo=1,dHi=100,bMax=200,eMax=128,low=0,high=Number.MAX_SAFE_INTEGER}) {
 const N=24*n,mod=(x,m)=>(x%m+m)%m;
 if(!Number.isSafeInteger(2*(bMax**3+bMax*dHi*dHi+N*dHi**3)) || ![n,dLo,dHi,bMax,eMax,low,high].every(Number.isSafeInteger) || dLo<1 || dHi<dLo || bMax<1 || eMax<1 || high<low)throw Error("unsafe numeric enumeration bounds");
 const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return Math.abs(a)};
 const isqrt=x=>{if(x<0n)return null;if(!x)return 0n;let q=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const z=(q+x/q)/2n;if(z>=q)return q;q=z;}};
 const primes=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79];
 const squares=primes.map(p=>{const b=new Uint8Array(p);for(let i=0;i<p;i++)b[i*i%p]=1;return b;});
 function viable(a,b,d,e,j){
   for(let k=0;k<primes.length;k++){
     const p=primes[k],A=a%p,B=b%p,D=d%p,J=j%p,ds=D*D%p,dc=D*ds%p,as=A*A%p;
     const q=mod(6*dc*mod(-e+2*dc+A*ds-3*A*(B*B%p)-3*as*B*J-(as*A+2*dc)*(J*J%p),p),p);
     if(!squares[k][q])return false;
   }return true;
 }
 const roots=Array.from({length:eMax+1},()=>[]);
 for(let e=1;e<=eMax;e++)for(let t=0;t<e;t++)if(mod((t*t%e)*t-t-N,e)===0)roots[e].push(t);
 const stats={coprimeNorms:0,heightCases:0,oddZ:0,exact:0,witnesses:0},hits=[];
 for(let d=dLo;d<=dHi;d++){
  const inv=new Int32Array(d);for(let q=1;q<d;q++){let a=q,b=d,u=1,v=0;while(b){const s=Math.floor(a/b);[a,b]=[b,a-s*b];[u,v]=[v,u-s*v];}if(a===1)inv[q]=mod(u,d);}
  for(let divisor=1;divisor<=eMax;divisor++){if(!roots[divisor].length||gcd(d,divisor)!==1)continue;
   for(const t of roots[divisor]){
    let start=-bMax+mod(t*d+bMax,divisor);
    for(let b=start;b<=bMax;b+=divisor){
     if(d!==1&&!inv[mod(b,d)])continue;
     const H=b*b*b-b*d*d-N*d*d*d;
     if(!H)continue; if(H%divisor)throw Error("bad norm progression");
     stats.coprimeNorms++;
     const absj=Math.abs(H/divisor);
     if(absj<low||absj>high)continue;
     let ib=inv[mod(b,d)]||0;
     for(const e of [divisor,-divisor]){const j=H/e;stats.heightCases++;
      const res=mod(-(e%d)*(ib*ib%d),d);
      // Every numerator a in the inclusive slope interval -2d <= a <= -d.
      for(let a=res-2*d;a<=-d;a+=d){
       if(mod((a%(2*d))*(j%(2*d))+b,2*d)!==d)continue;
       stats.oddZ++;
       if(!viable(a,b,d,e,j))continue;
       stats.exact++;
       const J=BigInt(j),Z=(BigInt(a)*J+BigInt(b))/BigInt(d);
       const rhs=BigInt(N)-(Z**3n-Z)-2n*J*(J*J-1n);
       if(rhs%(6n*J))continue;
       const sq=rhs/(6n*J),R=isqrt(sq);if(R===null||R*R!==sq||(J+R)%2n===0n)continue;
       const V=[(J+R-1n)/2n,(J-R-1n)/2n,(Z-1n)/2n];
       if(V.reduce((s,x)=>s+x*(x+1n)*(2n*x+1n)/6n,0n)!==BigInt(n))throw Error("wrong witness");
       stats.witnesses++;hits.push({d,b,e,a,j:String(J),z:String(Z),V:V.map(String)});
      }
     }
    }
   }
  }
 }
 return {n,dLo,dHi,bMax,eMax,low,high,stats,hits};
}
const controls=[
 {n:3,dHi:16,bMax:80,eMax:64,low:1000},
 {n:4,dHi:8,bMax:30,eMax:150},
 {n:8,dHi:5,bMax:10,eMax:50}
];
for(const args of controls){
  const result=oblique(args);
  if(!result.hits.length)throw Error("positive control missed");
  console.log(JSON.stringify(result));
}
console.log(JSON.stringify(oblique({n:8782,dLo:200,dHi:1800,bMax:1500,eMax:512,low:128000000000})));
