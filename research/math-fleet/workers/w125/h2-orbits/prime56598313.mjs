// Two independent decimal checks for the pure joint denominator v = 56598313.
// Unit phases have a unique representative r = 1 + k*p, 0 <= k < p.
// The reverse scan reconstructs e modulo 10^24, using base-10000 words.
// The forward scan reads 20 digits, bounds e in a rational interval, then checks exactly.
function powmod(a,k,m){let r=1n;while(k){if(k&1n)r=r*a%m;a=a*a%m;k>>=1n;}return r;}
function inverse(a,mod){let b=mod,x=1n,y=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("No inverse");return(x%mod+mod)%mod;}
function table(){const tab=new Uint16Array(100000);for(let j=0;j<100000;j++){let x=j,a=x%10,s=0,p=1;for(let k=0;k<4;k++){x=Math.floor(x/10);const b=x%10;s+=p*Math.abs(a-b);p*=10;a=b;}tab[j]=s;}return tab;}
function exactTest(p,r,e){const m=p*p;
  let x=r,y=e%m;let old=Number(((10n-r%10n)*(m%10n))%10n);
  let n=0;
  do{const a=Number(10n*x/m),d=e===m?9:Number(10n*y/m);
    if(Math.abs(a-old)!==d)return [false,n+1];old=a;x=10n*x%m;y=10n*y%m;n++;
    if(BigInt(n)>p-1n)throw Error("period exceeded");
  }while(x!==r||y!==e%m);
  return [true,n];
}
function inspectPrime(P,start,end){
  const m=BigInt(P)*BigInt(P),mod=10n**25n,im=inverse(m,mod);
  const step=(mod-mulmod(BigInt(P),im,mod))%mod;
  const init=(mod-mulmod(1n+BigInt(start)*BigInt(P),im,mod))%mod;
  function mulmod(a,b,m){return a*b%m;}
  const base=10000n;
  function limbs(n,ct){const z=[];while(z.length<ct){z.push(Number(n%base));n/=base;}return z;}
  const w=limbs(init,7),inc=limbs(step,7),mm=limbs(m,4),tab=table();
  const out=[],tested=end-start;
  let survivors=0,cycles=0;
  for(let k=start;k<end;k++){
    const d0=tab[w[0]+10000*(w[1]%10)],d1=tab[w[1]+10000*(w[2]%10)],d2=tab[w[2]+10000*(w[3]%10)];
    const d3=tab[w[3]+10000*(w[4]%10)],d4=tab[w[4]+10000*(w[5]%10)],d5=tab[w[5]+10000*w[6]];
    const z0=mm[0]*d0;
    const z1=mm[0]*d1+mm[1]*d0+Math.floor(z0/10000);
    const z2=mm[0]*d2+mm[1]*d1+mm[2]*d0+Math.floor(z1/10000);
    const z3=mm[0]*d3+mm[1]*d2+mm[2]*d1+mm[3]*d0+Math.floor(z2/10000);
    const z4=mm[0]*d4+mm[1]*d3+mm[2]*d2+mm[3]*d1+Math.floor(z3/10000);
    const z5=mm[0]*d5+mm[1]*d4+mm[2]*d3+mm[3]*d2+Math.floor(z4/10000);
    if((z4%10000===9999&&z5%10000===9999) || (z4%10000===0&&z5%10000===0)){
      const low=BigInt(z0%10000)+base*(BigInt(z1%10000)+base*(BigInt(z2%10000)+base*BigInt(z3%10000)));
      const high=BigInt(z4%10000)+base*BigInt(z5%10000);
      const e=(10n**24n-(low+base**4n*high))%(10n**24n);
      if(e<=m){survivors++;const r=1n+BigInt(k)*BigInt(P);const [pass,n]=exactTest(BigInt(P),r,e);if(pass){cycles++;out.push([String(r),String(e),n]);}}
    }
    let carry=0;for(let j=0;j<6;j++){w[j]+=inc[j]+carry;carry=Number(w[j]>=10000);if(carry)w[j]-=10000;}
    w[6]=(w[6]+inc[6]+carry)%10;
  }
  return {P,start,end,tested,survivors,cycles,out};
}

function forwardPure(P,start,end){
 const p=BigInt(P),M=p*p,m=Number(M),den=10n**20n;
 if(BigInt(m)!==M||m>=2**52)throw Error("integer range");
 const tens=Math.floor(m/10),rest=m%10;
 const mm=[];for(let z=M;mm.length<4;z/=10000n)mm.push(Number(z%10000n));
 const groups=new Array(5),delta=new Array(5);
 let plausible=0,proved=0,maxChecked=0;const proofs=[];
 for(let k=start;k<end;k++){
   const r=1+k*P;
   let x=r,prev=(10-r%10)*(m%10)%10;
   for(let t=0;t<5;t++){
     let word=0;
     for(let j=0;j<4;j++){
       let d=Math.floor(x/(m/10));
       let v=10*(x-d*tens)-d*rest;
       if(v<0){v+=m;d--;}else if(v>=m){v-=m;d++;}
       x=v;word=10*word+Math.abs(d-prev);prev=d;
     }
     groups[4-t]=word;
   }
   let carry=0;
   for(let j=0;j<5;j++){
     let z=carry;
     for(let h=0;h<4&&h<=j;h++)z+=mm[h]*groups[j-h];
     delta[j]=z%10000;carry=Math.floor(z/10000);
   }
   if(delta[4]!==0 && delta[4]!==9999)continue;
   let z=0n;for(let h=4;h>=0;h--)z=z*10000n+BigInt(groups[h]);
   const e=(M*z+den-1n)/den;
   if(e>M*(z+1n)/den)continue;
   plausible++;
   let vx=BigInt(r),vy=e%M,old=Number(((10n-vx%10n)*(M%10n))%10n),steps=0,pass=true;
   do {
     const a=Number(10n*vx/M),b=e===M?9:Number(10n*vy/M);
     steps++;if(Math.abs(old-a)!==b){pass=false;break;}
     old=a;vx=10n*vx%M;vy=10n*vy%M;
     if(steps>P-1)throw Error("period bound");
   } while(vx!==BigInt(r)||vy!==e%M);
   maxChecked=Math.max(maxChecked,steps);
   if(pass){proved++;proofs.push([r,String(e)]);}
 }
 return {P,start,end,plausible,proved,maxChecked,proofs};
}

function runPure() {
  const p = 56598313;
  const controlBackward = inspectPrime(3, 0, 3);
  const controlForward = forwardPure(3, 0, 3);
  if (controlBackward.cycles !== 3 || controlForward.proved !== 3) throw Error("positive control failed");
  const backward = inspectPrime(p, 0, p);
  const forward = forwardPure(p, 0, p);
  if (backward.tested !== p || backward.survivors !== 1 || backward.cycles !== 0) {
    throw Error("backwards receipt changed");
  }
  if (forward.plausible !== 1868 || forward.proved !== 0 || forward.maxChecked !== 23) {
    throw Error("forwards receipt changed");
  }
  return {controlBackward, controlForward, backward, forward};
}

console.log(JSON.stringify(runPure(), null, 2));
