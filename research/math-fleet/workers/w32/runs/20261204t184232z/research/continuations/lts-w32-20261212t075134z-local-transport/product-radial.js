function productCube(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a}, P=xs=>xs.reduce((a,b)=>a*BigInt(b),1n), C=([a,b])=>[a,-b], M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], N=([a,b])=>a*a+b*b;
 const check=(x,msg)=>{if(!x)throw Error(msg)}, bit=(x,i)=>(x>>i)&1, pop=x=>x.toString(2).replaceAll("0","").length;
 function prime(x){if(x<2)return false;for(let j=2;j*j<=x;j++)if(x%j===0)return false;return true}
 function next(x){while(x%4!==1||!prime(x))x++;return x}
 function inv(a,m){let x=0n,y=1n,b=m;while(a){let q=b/a;[b,a]=[a,b%a];[x,y]=[y,x-q*y]}check(b===1n,"inverse");return (x%m+m)%m}
 function crt(rs,ps){let m=P(ps.map(p=>BigInt(p)**2n)),x=0n;for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),p2=p*p,k=m/p2;x+=BigInt(rs[i])*p*k*inv(k%p2,p2)}return [x%m,m]}
 let seed=28735;function rnd(p){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return 1+seed%(p-1)}
 const configs=[],rows=[];
 for(let b=1;b<=5;b++){
  let ps=[],x=5**b+b+101;for(let i=0;i<2*b;i++){x=next(x);ps.push(x);x+=4}
  let ds=ps.filter((_,i)=>i%2===0),cs=ps.filter((_,i)=>i%2===1);
  let residues=[],forms=0;
  for(const p of ps){let selected=null;
   for(let tries=0;tries<10000&&!selected;tries++){let v=Array.from({length:b},()=>rnd(p)),bad=false,count=0;
    function walk(i,sum,w){if(bad)return;if(i===b){if(w>=3&&w%2===1){count++;if(sum%p===0)bad=true}return}
     walk(i+1,sum,w);for(const a of [cs[i],ds[i]])for(const s of [-1,1])walk(i+1,sum+s*a*v[i],w+1)
    }walk(0,0,0);if(!bad){selected=v;forms+=count}
   }check(selected,"generic residues");residues.push(selected)
  }
  let ts=[],prior=1n,local=[],norms=[];
  for(let i=0;i<b;i++){let [t,mod]=crt(residues.map(r=>r[i]),ps);if(t%2n)t+=mod;if(t===0n)t+=2n*mod;
   let m=BigInt((cs[i]-ds[i])/2),q=BigInt((cs[i]+ds[i])/2);
   for(let trials=0;;trials++,t+=2n*mod){check(trials<100000,"coprime search");let a=[m*t,1n],d=[1n,q*t],U=N(a),V=N(d);
    if(gcd(U,V)!==1n||gcd(U*V,prior)!==1n)continue;
    check(gcd(U*V,P(ps))===1n,"radial coprime");prior*=U*V;ts.push(t);local.push([M(a,d),M(a,C(d))]);norms.push(U*V);break;
   }
  }
  const Q=P(norms);configs.push({b,ps,cs,ds,residues,ts:ts.map(String),norms:norms.map(String),Q:String(Q),forms});
  const H=2**b;
  for(const parity of (b===5?[true]:[false,true]))for(const control of [false,true]){
   let A=[],B=[];
   for(let T=0;T<H;T++){
    let s=P(cs.map((p,i)=>bit(T,i)?ds[i]:p));
    for(let u=0;u<H;u++){let z=[1n,0n];
     for(let i=0;i<b;i++){let v=local[i][bit(T,i)^Number(control)];if(bit(u,i))v=C(v);z=M(z,v)}
     z=[z[0]*s,z[1]*s];check(N(z)===Q*s*s,"point norm");let a={T,u,z,s};
     if(!parity||pop(u)%2===0)A.push(a);if(!parity||pop(u)%2===1)B.push(a)
    }
   }
   const n=A.length;check(B.length===n&&new Set([...A.map(a=>[-a.z[0],-a.z[1]].join()),...B.map(a=>a.z.join())]).size===2*n,"points");
   let K=new Set(),diag=new Set(),diagLayers=new Map(),diagWitness=new Map(),labelsByT=new Map(),g=0n,minPin=n,maxPin=0,tagChecks=0,blockChecks=0;
   for(const a of A){let pins=new Set();
    for(const d of B){const L=N([a.z[0]+d.z[0],a.z[1]+d.z[1]]);K.add(L);pins.add(L);g=gcd(g,L);
     if(a.T===d.T){let D=a.u^d.u;diag.add(L);if(!diagLayers.has(a.T))diagLayers.set(a.T,new Set());diagLayers.get(a.T).add(L);
      if(!labelsByT.has(L))labelsByT.set(L,new Set());labelsByT.get(L).add(a.T);
      for(let i=0;i<b;i++){check(gcd(L,norms[i])===(bit(D,i)?1n:norms[i]),"block support");blockChecks++}
      for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]),j=Math.floor(i/2),selected=Number(ps[i]===(bit(a.T,j)?ds[j]:cs[j])),kind=bit(a.T,j)^Number(control),coef=kind?cs[j]:ds[j];
       let expect=2*(selected+(pop(D)%2)+(pop(D)===1&&bit(D,j)&&ps[i]===coef?1:0));
       let v=0,l=L;while(l%p===0n){l/=p;v++}check(v===expect,"tag valuation");tagChecks++
      }
      if(pop(D)===1){let j=Math.log2(D),key=a.T+":"+j;if(!diagWitness.has(key))diagWitness.set(key,new Set());diagWitness.get(key).add(L)}
     }
    }
    minPin=Math.min(minPin,pins.size);maxPin=Math.max(maxPin,pins.size)
   }
   let single=0;for(let T=0;T<H;T++)for(let j=0;j<b;j++)if(!bit(T,j)){let a=diagWitness.get(T+":"+j),d=diagWitness.get((T^(1<<j))+":"+j);check(a.size===1&&d.size===1,"singleton size");if([...a][0]===[...d][0])single++}
   check(single===(control?0:b*H/2),"singleton collisions");
   let perLayer=parity?(3**b-(-1)**b)/4:(3**b+1)/2;
   check([...diagLayers.values()].every(a=>a.size===perLayer),"layer count");
   check(diag.size===H*perLayer-single,"exact selected union");
   let maxDiagLayerFiber=Math.max(...[...labelsByT.values()].map(s=>s.size));check(maxDiagLayerFiber<=(control?1:2),"layer multiplicity");
   const envelope=parity?null:H*(7**b+3**b+2)/4-single;
   if(envelope!==null)check(K.size<=envelope,"full envelope");
   rows.push({b,parity,control,n,K:K.size,diag:diag.size,diagLayerSum:H*perLayer,single,maxDiagLayerFiber,minPin,maxPin,gcd:String(g),edges:n*n,tagChecks,blockChecks,envelope});
  }
 }
 return {configs,rows}
}
console.log(JSON.stringify(productCube(),null,2));
