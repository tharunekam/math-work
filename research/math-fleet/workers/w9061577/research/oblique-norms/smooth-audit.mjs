function smoothAudit(n,dLo,dHi,cn,cd,radius,primeBound,eLo,eHi,jLo,jHi){
 const N=24n*BigInt(n),primes=[];for(let p=2;p<=primeBound;p++){let ok=true;for(const q of primes){if(q*q>p)break;if(p%q===0){ok=false;break;}}if(ok)primes.push(p);}
 const roots=primes.map(p=>Array.from({length:p},(_,t)=>t).filter(t=>((t*t%p)*t-t-Number(N))%p===0));
 const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a<0n?-a:a;},mod=(a,d)=>(a%d+d)%d;
 function inv(a,d){let aa=mod(a,d),bb=d,u=1n,v=0n;while(bb){const k=aa/bb;[aa,bb]=[bb,aa-k*bb];[u,v]=[v,u-k*v];}return mod(u,d);}
 function sqrt(q){if(q<0n)return -1n;if(!q)return 0n;let x=1n<<BigInt(Math.ceil(q.toString(2).length/2));for(;;){const z=(x+q/x)/2n;if(z>=x)return x;x=z;}}
 const hits=[];let norms=0,cases=0,odd=0;
 for(let D=dLo;D<=dHi;D++){const d=BigInt(D),center=BigInt(cn)*d/BigInt(cd);
   for(let h=-radius;h<=radius;h++){const b=center+BigInt(h);if(gcd(b,d)!==1n)continue;
    const H=b**3n-b*d*d-N*d**3n;if(!H)continue;let rem=H<0n?-H:H;let ds=[1n];
    for(let i=0;i<primes.length;i++){const p=BigInt(primes[i]);if(d%p===0n)continue;
     if(!roots[i].some(t=>mod(BigInt(t)*d-b,p)===0n))continue;
     const prior=[...ds];let k=1n;while(rem%p===0n){rem/=p;k*=p;for(const t of prior)if(t*k<=eHi)ds.push(t*k);}
    }
    const ib=inv(b,d);
    for(const v of ds)for(const e0 of (rem===1n?[v]:[v,v*rem])){
     if(e0<eLo||e0>eHi)continue;norms++;
     for(const e of [e0,-e0]){const j=H/e;if((j<0n?-j:j)<jLo||(j<0n?-j:j)>jHi)continue;cases++;
      for(let a=mod(-e*ib*ib,d)-2n*d;a<=-d;a+=d){
       const z=(a*j+b)/d;if(!(z%2n))continue;odd++;
       const den=6n*j,top=N-z**3n+z-2n*j*(j*j-1n);if(top%den!==0n)continue;
       const sq=top/den,r=sqrt(sq);if(r<0n||r*r!==sq||!(j+r&1n))continue;
       const V=[(j+r-1n)/2n,(j-r-1n)/2n,(z-1n)/2n];
       if(V.reduce((s,a)=>s+a*(a+1n)*(2n*a+1n)/6n,0n)!==BigInt(n))throw Error("bad witness");
       hits.push({d:String(d),b:String(b),e:String(e),a:String(a),V:V.map(String)});
      }
     }
    }
   }
 }
 return {n,dLo,dHi,cn,cd,radius,primeBound,minAbsE:String(eLo),maxAbsE:String(eHi),minAbsJ:String(jLo),maxAbsJ:String(jHi),norms,cases,odd,hits};
}
const inputs=[
 [13527,33085,33089,5311247,33087,4,167,10n**9n,10n**13n,10n**9n,10n**12n],
 [7872,49629,49633,-32351,49631,4,3023,10n**8n,10n**11n,10n**9n,10n**12n],
 [3,1,16,0,1,80,64,1n,64n,1000n,9007199254740991n],
 [8782,9999,10006,59,1,12,167,10000n,10n**18n,128000000000n,10n**30n]
];
for(const args of inputs){const row=smoothAudit(...args);if(args[0]!==8782&&row.hits.length!==1)throw Error("control count");console.log(JSON.stringify(row));}
