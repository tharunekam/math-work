function primeCubic(p,n24) {
  const mod=x=>((x%p)+p)%p;
  if(p<=31){const t=[];for(let z=0;z<p;z++)if(mod(z*z*z-z-n24)===0)t.push(z);return t;}
  const n=n24%p;
  const inv=x=>{let a=x,b=p,s=1,t=0;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[s,t]=[t,s-q*t];}return mod(s);};
  const trim=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a;};
  function gcd(a,b){
    while(b.length){
      const invB=inv(b[b.length-1]);
      while(a.length>=b.length){
        const shift=a.length-b.length,t=a[a.length-1]*invB%p;
        for(let i=0;i<b.length;i++)a[i+shift]=mod(a[i+shift]-t*b[i]);trim(a);
      }
      [a,b]=[b,a];
    }const l=inv(a[a.length-1]);return a.map(x=>x*l%p);
  }
  function mult(a,b){
    const [a0,a1,a2]=a,[b0,b1,b2]=b,t3=(a1*b2+a2*b1)%p,t4=a2*b2%p;
    return [(a0*b0+n*t3)%p,(a0*b1+a1*b0+t3+n*t4)%p,(a0*b2+a1*b1+a2*b0+t4)%p];
  }
  function power(a,k){let b=[1,0,0];while(k){if(k%2)b=mult(a,b);a=mult(a,a);k=Math.floor(k/2);}return b;}
  const poly=[mod(-n),p-1,0,1], xp=power([0,1,0],p);
  xp[1]=mod(xp[1]-1);
  const g=gcd(poly.slice(),trim(xp));
  if(g.length===1)return [];
  if(g.length===2)return [mod(-g[0])];
  // Split a degree-two or -three product of distinct linear factors.
  let rem=g, roots=[];
  for(let shift=0;rem.length>2 && shift<p;shift++){
    const proj=power([shift,1,0],(p-1)/2);proj[0]=mod(proj[0]-1);
    const h=gcd(rem.slice(),trim(proj));
    if(h.length===1||h.length===rem.length)continue;
    const complement=Array(rem.length-h.length+1).fill(0),a=rem.slice();
    for(let i=complement.length-1;i>=0;i--){const v=a[i+h.length-1];complement[i]=v;for(let k=0;k<h.length;k++)a[i+k]=mod(a[i+k]-v*h[k]);}
    const linear=h.length===2?h:complement;roots.push(mod(-linear[0]));rem=h.length===2?complement:h;
  }
  if(rem.length!==2)throw Error("finite-field split failed at "+p);
  roots.push(mod(-rem[0]));return roots;
}
function fixedScan(n,limit){
  if(!Number.isSafeInteger(n)||n<1||n>1e5||!Number.isSafeInteger(limit)||limit<1||limit>5e6)throw Error("bounds");
  const N=24*n, bigN=BigInt(N), B=BigInt(limit), max=bigN+B*B*B+B;
  let lo=1,hi=limit+Math.ceil(Math.cbrt(N))+10;
  while(lo<hi){
    const m=Math.ceil((lo+hi)/2),x=BigInt(m);
    if(2n*x*(x*x-1n)<=max)lo=m;else hi=m-1;
  }
  const J=lo, mod=(x,m)=>((x%m)+m)%m;
  const spf=new Int32Array(J+1);
  for(let p=2;p<=J;p++)if(!spf[p])for(let m=p;m<=J;m+=p)if(!spf[m])spf[m]=p;
  const primes=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79];
  const byPrime=primes.map(p=>{
    const squares=new Uint8Array(p);for(let a=0;a<p;a++)squares[a*a%p]=1;
    return Array.from({length:p},(_,j)=>{let row=new Uint8Array(p);
      for(let z=0;z<p;z++)row[z]=j===0?1:squares[mod((N%p-2*j*(j*j-1)-z*z*z+z)*6*j,p)];return row;
    });
  });
  function inverse(a,p){let x=a,y=p,u=1,v=0;while(y){const t=Math.floor(x/y);[x,y]=[y,x-t*y];[u,v]=[v,u-t*v];}return mod(u,p);}
  function sqrt(x){if(x<2n)return x;let y=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){let z=(y+x/y)>>1n;if(z>=y)return y;y=z;}}
  const empty=[], table=[], found=new Set(), bounds={candidateJ:J,nonemptyJ:0,oddCandidates:0,exactQuotients:0,exactSquares:0};
  let signCut=0;while((signCut+1)**3-(signCut+1)<=N)signCut++;
  for(let s=1;s<=J;s++){
    let roots,p=spf[s],d=s/p;
    if(s===1)roots=[0];
    else if(s===p)roots=primeCubic(p,N);
    else if(!table[d].length||!table[p].length)roots=empty;
    else if(d%p===0){
      roots=[];for(const a of table[d])for(let z=a;z<s;z+=d)if(mod((z*z%s)*z-z-N,s)===0)roots.push(z);
    }else{
      const inv=inverse(d%p,p);roots=[];
      for(const a of table[d])for(const b of table[p])roots.push(a+d*mod((b-a)*inv,p));
    }
    // Only divisors of larger s are needed thereafter. Prime roots can be needed up to J/2.
    if(s*2<=J)table[s]=roots.length?roots:empty;
    if(!roots.length)continue;
    bounds.nonemptyJ++;
    for(const sign of [-1,1]){
      const j=s*sign,masks=byPrime.map((t,i)=>t[mod(j,primes[i])]);
      const start=sign<0?Math.max(-limit,signCut+1):-limit,
            end=sign<0?limit:Math.min(limit,signCut);
      const step=s%2?s*2:s;
      for(const a of roots){
        if(!(s%2) && !(a%2))continue;
        let z=start+mod(a-start,s);if(!(z%2))z+=s;
        if(z<=end)bounds.oddCandidates+=1+Math.floor((end-z)/step);
        eachZ:for(;z<=end;z+=step){
          for(let i=0;i<primes.length;i++)if(!masks[i][mod(z,primes[i])])continue eachZ;
          bounds.exactQuotients++;
          const Z=BigInt(z),D=BigInt(j),num=bigN-Z*Z*Z+Z-2n*D*(D*D-1n),den=6n*D;
          if(num%den!==0n)continue;
          const q=num/den;if(q<0n || q%4n!==(s%2?0n:1n))continue;
          bounds.exactSquares++;
          const r=sqrt(q);if(r*r!==q)continue;
          const a=(D+r-1n)/2n,b=(D-r-1n)/2n,c=(Z-1n)/2n, P=x=>x*(x+1n)*(2n*x+1n)/6n;
          if(P(a)+P(b)+P(c)!==BigInt(n))throw Error("reconstruction failed");
          found.add([a,b,c].sort((x,y)=>x<y?-1:x>y?1:0).join(","));
        }
      }
    }
  }
  const cancellationZ=(signCut%2 && signCut<=limit && signCut**3-signCut===N)?signCut:null;
  return {n,limit,bounds,cancellationZ,found:[...found].sort()};
}
function smoke(){
  let compared=0;
  const P=a=>a*(a+1)*(2*a+1)/6;
  for(let n=1;n<=100;n++){
    const want=new Set(),B=23;
    // The pair-sum identity gives abs(j)<=20 and 6*abs(j)*r^2 <=
    // 24*100+23^3+23 when the numerator has the sign of j.
    // Therefore abs(a),abs(b)<=40 for every admissible nonzero j.
    for(let a=-40;a<=40;a++)for(let b=-40;b<=40;b++)for(let c=-12;c<=12;c++){
      if(a+b+1===0 || Math.abs(2*c+1)>B || P(a)+P(b)+P(c)!==n)continue;
      want.add([a,b,c].sort((x,y)=>x-y).join(","));
    }
    const got=fixedScan(n,B);
    if(got.found.length!==want.size||got.found.some(t=>!want.has(t)))throw Error("small n: "+n);
    compared+=want.size;
  }
  for(let p=2;p<10000;p++){
    let prime=true;for(let k=2;k*k<=p;k++)if(p%k===0){prime=false;break;}
    if(!prime)continue;
    const want=[];
    for(let z=0;z<p;z++)if((z*z*z-z-210768)%p===0)want.push(z);
    if(primeCubic(p,210768).sort((a,b)=>a-b).join(",")!==want.join(","))throw Error("prime root: "+p);
  }
  return {rightHandSides:100,compared,primeCubicCrossCheckBelow:10000};
}
const args=process.argv.slice(2);
if(args[0]==="--receipt"){
  console.log(JSON.stringify({smoke:smoke(),run:fixedScan(8782,5000000)},null,2));
}else{
  if(args.length!==2)throw Error("node smallest-coordinate.mjs n limit | --receipt");
  console.log(JSON.stringify(fixedScan(...args.map(Number)),null,2));
}
