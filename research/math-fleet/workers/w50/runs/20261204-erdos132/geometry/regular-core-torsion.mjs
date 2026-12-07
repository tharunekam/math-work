function arcRegression(sizes){
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){let r=a%b;a=b;b=r;}return a;};
 function factors(n){const out=[];for(let p=2;p*p<=n;p+=p===2?1:2)if(n%p===0){let e=0;while(n%p===0){n/=p;e++;}out.push([p,e]);}if(n>1)out.push([n,1]);return out;}
 function phi(n){let q=n;for(const [p] of factors(n))q-=q/p;return q;}
 function mobius(n){let v=1;for(const [,e]of factors(n)){if(e>1)return 0;v=-v;}return v;}
 function prime(n){return n>=2&&factors(n).length===1&&factors(n)[0][1]===1;}
 function pow(a,k,p){let b=1;while(k){if(k%2)b=b*a%p;a=a*a%p;k=Math.floor(k/2);}return b;}
 const out={positions:0,spokes:0,possibleModularMatches:0,exactMatches:0,bySize:{}};
 for(const m of sizes){
 const L=2*m,ps=factors(L).map(z=>z[0]);let p=1+L;while(!prime(p))p+=L;if(p>50000000)throw Error('field range');
 let z=0;for(let base=2;!z;base++){const w=pow(base,(p-1)/L,p);if(w&&ps.every(q=>pow(w,L/q,p)!==1))z=w;}
 const mod=x=>(x%p+p)%p,ix=x=>(x%L+L)%L;const zp=new Uint32Array(L);zp[0]=1;for(let i=1;i<L;i++)zp[i]=(zp[i-1]*z)%p;const y=zp.map((v,j)=>mod(v+zp[ix(-j)]));
 const auto=[];for(let n=2;n<L&&auto.length<3;n++)if(gcd(n,L)===1)auto.push(n);
 const gphi=phi(L),rc=new Map();function ram(e){const g=gcd(e,L);if(!rc.has(g)){const n=L/g;rc.set(g,BigInt(mobius(n)*gphi/phi(n)));}return rc.get(g);}
 function zero(s){const cs=new Map();for(const [a,e]of s)cs.set(ix(e),(cs.get(ix(e))||0)+a);const coeff=[...cs].filter(([,c])=>c!==0);let norm=0n;for(const [i,a]of coeff)for(const [j,b]of coeff)norm+=BigInt(a*b)*ram(i-j);if(norm<0n)throw Error('negative trace');return norm===0n;}
 const sy=(c,j)=>[[c,j],[c,-j]];const res={positions:0,spokes:0,possible:0,actual:0,maxAtOneSite:0,example:null,T:null,upper:null};
 for(let tt=1;tt*tt*tt<=10*m||tt<=2;tt++){const v=6+3*tt*(tt-1)+Math.floor(2*m/(tt+1));if(res.upper===null||v<res.upper){res.upper=v;res.T=tt;}if(tt>500)break;}
 const spots=[];for(let [a,b,d]of [[2,0,1],[1,0,2],[3,0,1],[1,1,1],[1,-1,1],[2,1,2],[3,2,3],[-1,2,1]])for(let j of new Set([1,2,3,Math.floor(m/6),Math.floor(m/3),Math.floor(m/2),m-1]))spots.push([a,b,d,j]);const seen=new Set();
 const byDen=new Map();for(const [a,b,d,j]of spots){const tag=b===0?[a,0,d,0].join(','):[a,b,d,j].join(',');if(seen.has(tag))continue;seen.add(tag);
 if(zero([[a,0],[b,j]])||zero([[a*a+b*b-d*d,0],...sy(a*b,j)]))continue;
 if(!byDen.has(d)){const old=new Map();for(let h=1;h<=Math.floor(m/2);h++){const val=mod(d*d*(2-y[2*h]));if(old.has(val))throw Error('old chord residue collision');old.set(val,h);}byDen.set(d,old);}
 const old=byDen.get(d),labels=new Set();let actual=0,possible=0;
 for(let i=0;i<m;i++){const u=2*i;const v=mod(a*a+b*b+d*d+a*b*y[j]-a*d*y[u]-b*d*y[ix(j-u)]);if(!old.has(v))continue;possible++;const h=old.get(v);
  if(!auto.every(e=>mod(a*a+b*b-d*d+a*b*y[ix(e*j)]-a*d*y[ix(e*u)]-b*d*y[ix(e*(j-u))]+d*d*y[ix(e*2*h)])===0))continue;
  if(zero([[a*a+b*b-d*d,0],...sy(a*b,j),...sy(-a*d,u),...sy(-b*d,j-u),...sy(d*d,2*h)])){actual++;labels.add(h);}}
 if(actual>(m%2?22:23)||actual>res.upper||actual>2*labels.size)throw Error('arc bound');res.positions++;res.spokes+=m;res.possible+=possible;res.actual+=actual;
 if(actual>res.maxAtOneSite){res.maxAtOneSite=actual;res.example={a,b,d,j,distinctOldChords:labels.size};}}
 out.bySize[m]=res;out.positions+=res.positions;out.spokes+=res.spokes;out.possibleModularMatches+=res.possible;out.exactMatches+=res.actual;
 }return out;
}

const sizes = process.argv.length > 2 ? process.argv.slice(2).map(Number) : [6, 9, 12, 20, 30, 60, 105, 168, 210, 420, 840, 1260, 2310, 5040, 10000, 27720, 65520, 100000, 360360];
if (!sizes.every(m => Number.isSafeInteger(m) && m >= 3)) throw Error("m must be an integer at least three");
console.log(JSON.stringify(arcRegression(sizes), null, 2));
