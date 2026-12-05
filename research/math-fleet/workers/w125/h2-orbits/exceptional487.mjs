// Replay the largest-prime-487 exclusion. Each count includes only nonconstant input words.
// The backwards scan covers every candidate residue at m = 81^2 * 487^2.
// The independent forwards scan fixes phase (r = 1 mod 487 or r = 0 mod 487^2).
// All Number arithmetic here is integral and below 2^53. BigInt handles decimal inverses.
function inverse(a, b) {
  let x=1n, y=0n, m=b;
  while (b) {const q=a/b; [a,b]=[b,a-q*b]; [x,y]=[y,x-q*y];}
  if (a!==1n) throw Error("nonunit");
  return (x%m+m)%m;
}
function digitsTable(){
  const t=new Uint16Array(100000);
  for(let j=0;j<100000;j++){let x=j,a=x%10,s=0,p=1;
    for(let k=0;k<4;k++){x=Math.floor(x/10);const b=x%10;s+=p*Math.abs(a-b);p*=10;a=b;}t[j]=s;}
  return t;
}
function physical(m,r,e){
  let x=r,y=e%m,old=(10-r%10)*(m%10)%10;let steps=0;
  do {
    const d=Math.floor(10*x/m),out=e===m?9:Math.floor(10*y/m);
    if(Math.abs(old-d)!==out)return [false,steps+1];
    old=d;x=10*x%m;y=10*y%m;steps++;
    if(steps>1458)throw Error("period bound");
  }while(x!==r||y!==e%m);
  return [true,steps];
}
function screen(A,B,start,end){
  const m=A*B, modulus=10n**17n, u=inverse(BigInt(m),modulus), table=digitsTable();
  const stride=(modulus-BigInt(A)*u%modulus)%modulus;
  const stepL=Number(stride%100000000n),stepH=Number(stride/100000000n);
  const results=[];
  for (const c of [2,5]){
    const sqA=new Uint8Array(A),sqB=new Uint8Array(B);
    for(let j=0;j<A;j++)sqA[c*j*j%A]=1;
    for(let j=0;j<B;j++)sqB[c*j*j%B]=1;
    let total=0,short=0,ok=0,max=0;
    const found=[];
    for(let i=start;i<end;i++){
      if(!sqA[i])continue;
      const t=(modulus-BigInt(i)*u%modulus)%modulus;
      let low=Number(t%100000000n),high=Number(t/100000000n),rb=i;
      for(let r=i;r<m;r+=A){
        if(sqB[rb]&&9*r%m!==0){
          total++;
          const d0=table[low%100000],d1=table[Math.floor(low/10000)+(high%10)*10000];
          const d2=table[high%100000],d3=table[Math.floor(high/10000)];
          const z0=m*d0, z1=m*d1+Math.floor(z0/10000);
          const z2=m*d2+Math.floor(z1/10000),z3=m*d3+Math.floor(z2/10000);
          const top=z3%10000;
          let e=-1;
          if(top===9999)e=(10000-z2%10000)*100000000-(z1%10000)*10000-z0%10000;
          else if(top===0&&z2%10000===0&&z1%10000===0&&z0%10000===0)e=0;
          if(e>=0&&e<=m&&sqA[e%A]&&sqB[e%B]){
            short++;const [pass,steps]=physical(m,r,e);max=Math.max(max,steps);
            if(pass){ok++;found.push([r,e]);}
          }
        }
        low+=stepL;high+=stepH;if(low>=100000000){low-=100000000;high++;}if(high>=1000000000)high-=1000000000;
        rb+=A;if(rb>=B)rb-=B;
      }
    }
    results.push({start,end,c,total,short,ok,max,found});
  }
  return results;
}

function modularSquares(n,c){const a=new Uint8Array(n);for(let i=0;i<n;i++)a[c*i*i%n]=1;return a;}
function forward487(){
  const p=487,A=81*81,B=p*p,m=A*B, M=BigInt(m),tx=10n**12n;
  const rows=[];
  for(const c of [2,5]){
    const as=modularSquares(A,c),bs=modularSquares(B,c);
    let num=0,near=0,actual=0,worst=0,tries=0;const yes=[];
    function visit(r){
      tries++;
      if(!as[r%A]||!bs[r%B]||9*r%m===0)return;
      num++;
      let prev=(10-r%10)*(m%10)%10, x=r,z=0;
      for(let k=0;k<12;k++){const ch=Math.floor(10*x/m);x=10*x%m;z=z*10+Math.abs(ch-prev);prev=ch;}
      const lo=(M*BigInt(z)+tx-1n)/tx, hi=M*(BigInt(z)+1n)/tx;
      if(lo>hi)return;
      const e=Number(lo);
      if(!as[e%A]||!bs[e%B])return;
      near++;x=r;let y=e%m;prev=(10-r%10)*(m%10)%10;let n=0;
      do{
        const ch=Math.floor(10*x/m),dy=e===m?9:Math.floor(10*y/m);++n;
        if(Math.abs(prev-ch)!==dy){worst=Math.max(worst,n);return;}
        prev=ch;x=10*x%m;y=10*y%m;
        if(n>1458)throw Error("period too large");
      }while(x!==r||y!==e%m);
      worst=Math.max(worst,n);actual++;yes.push([r,e]);
    }
    for(let r=1;r<m;r+=p)visit(r);
    for(let r=0;r<m;r+=B)visit(r);
    rows.push({c,tries,num,near,actual,worst,yes});
  }
  return rows;
}

function run487() {
  const rows = screen(81 * 81, 487 * 487, 0, 81 * 81);
  const direct = forward487();
  const count = name => rows.reduce((sum, row) => sum + row[name], 0);
  if (count("total") !== 582479316 || count("short") !== 12 || count("ok") !== 0) {
    throw Error("backwards receipt changed");
  }
  if (direct.some(row => row.tries !== 3201768 || row.actual !== 0) ||
      direct[0].num !== 1200964 || direct[1].num !== 2457 ||
      direct[0].near !== 325 || direct[1].near !== 0 || direct[0].worst !== 15) {
    throw Error("forwards receipt changed");
  }
  return {backward: rows, forward: direct};
}

console.log(JSON.stringify(run487(), null, 2));
