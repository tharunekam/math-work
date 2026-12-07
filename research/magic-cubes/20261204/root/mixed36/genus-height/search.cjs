function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function genusHeight(K,A,b,oddPrimes,limit){
 const max=limit, primes=primeList(max), flags=new Uint8Array(max+1).fill(1);flags[0]=0;
 // A signed numerator divisible by an inert prime, by 2 or by 3 cannot work.
 for(const p of primes){if(p%3===1)continue;for(let v=p;v<=max;v+=p)flags[v]=0;}
 const nums=[];for(let i=1;i<=max;i++)if(flags[i])nums.push(i);
 const ds=[1];for(const p of oddPrimes){const len=ds.length;for(let i=0;i<len;i++)if(ds[i]*p<=max)ds.push(ds[i]*p);}
 const filters=[];for(const p of primes){if(p>619)break;if(p<5||A%BigInt(p)===0n||b%BigInt(p)===0n)continue;
  const P=BigInt(p),AA=Number(A%P),bb=Number(b%P)**2%p,square=new Uint8Array(p),ok=new Uint8Array(p),inv=new Uint16Array(p);
  inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;for(let i=0;i<p;i++)square[i*i%p]=1;
  for(let i=0;i<p;i++){const pow9=Number(BigInt(i)**9n%P),value=(AA*pow9+3*p*p-3*bb)%p;ok[i]=square[value];}
  const weight=ok.reduce((a,b)=>a+b)/p;if(weight<1)filters.push({p,ok,inv,weight});
 }
 filters.sort((x,y)=>x.weight-y.weight||x.p-y.p);
 const out={cover:K,height:max,allowed_numerators:nums.length,denominators:0,initial_presentations:0,all_local_passing:0,coprime_after_local:0,exact_candidates:0,positive_parameters:[]};
 for(const d of ds)for(let t=1;d*t*t<=max;t++){const n=d*t*t;if(K==="33779870936"&&n%9!==0)continue;out.denominators++;out.initial_presentations+=nums.length;
  const mods=filters.filter(f=>n%f.p!==0).map(f=>{const vals=new Uint8Array(f.p),iv=f.inv[n%f.p];for(let x=0;x<f.p;x++)vals[x]=f.ok[x*iv%f.p];return {p:f.p,vals};});
  for(const m of nums){let i=0;while(i<mods.length&&mods[i].vals[m%mods[i].p])i++;if(i<mods.length)continue;out.all_local_passing++;
   if(gcdNumber(m,n)!==1)continue;out.coprime_after_local++;const M=BigInt(m),N=BigInt(n),R=BigInt(d)*(A*M**9n-3n*b*b*N**9n);if(R<0n)continue;out.exact_candidates++;const S=rootFloor(R,2);
   if(S*S===R){const den=b*BigInt(d)**5n*BigInt(t)**9n,g=gcdBig(S,den);out.positive_parameters.push({m,n,Wnum:String(S/g),Wden:String(den/g)});}
  }
 }return out;
}
const cl=[["5208","58375353","868",[3,19,61,103,163]],["342","888943972","57",[7,31,61,103,163]],["33779870936","81","16889935468",[]]];
const max=Number(process.argv[2]||1000000);if(!Number.isSafeInteger(max)||max<1)throw Error("positive height required");
console.log(JSON.stringify(cl.map(([k,a,b,ps])=>genusHeight(k,BigInt(a),BigInt(b),ps,max)),null,2));
