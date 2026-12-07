// Reconstruct the modular-axis strip atlas with small memory. Each bucket is independent.
function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function atlasBuckets(height, first, last) {
  const p=2003, stride=3*p, radix=65536;
  if (!Number.isInteger(height)||height<1||height>60000||first<0||last>p||first>last) throw Error("invalid range");
  const cubes=Array.from({length:height+1},(_,x)=>x*x*x);
  const residues=Array.from({length:p},(_,x)=>x*x*x%p);
  const root=new Int32Array(p).fill(-1);
  for(let i=0;i<p;i++){if(root[residues[i]]!==-1) throw Error("cube permutation");root[residues[i]]=i;}
  const strips=new Set();let pairs=0, triples=0;
  for(let k=first;k<last;k++){
    const buf=[];
    for(let a=1;a<=height;a++){
      let b=root[(residues[a%p]+k)%p];
      b+=p*((((a-b)%3+3)%3)*2%3);
      b+=stride*Math.ceil((a+1-b)/stride);
      for(;b<=height;b+=stride){
        const gap=cubes[b]-cubes[a], code=((gap-k)/p)*radix+a;
        if(!Number.isSafeInteger(code))throw Error("inexact encoding");
        buf.push(code);
      }
    }
    pairs+=buf.length;
    const data=Float64Array.from(buf).sort();
    for(let i=0,j;i<data.length;i=j){
      const bucket=Math.floor(data[i]/radix);
      for(j=i+1;j<data.length&&Math.floor(data[j]/radix)===bucket;j++){}
      if(j-i<3)continue;
      const reps=[];for(let s=i;s<j;s++){
        const a=data[s]-bucket*radix, rhs=cubes[a]+p*bucket+k;
        const b=Math.round(Math.cbrt(rhs));if(cubes[b]!==rhs)throw Error("root");
        reps.push([a,b]);
      }
      for(let t=0;t<reps.length;t++)for(let u=t+1;u<reps.length;u++)for(let v=u+1;v<reps.length;v++){
        triples++;
        const six=[...reps[t],...reps[u],...reps[v]];
        if(new Set(six).size===6){const g=six.reduce(gcdNumber);strips.add(six.map(x=>x/g).join("\t"));}
      }
    }
  }
  return {height, first, last, pairs, triples, strips:[...strips]};
}
// All decisions about rational squares, cubes and positivity use exact integers.
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function modularScreen(D,E,primes){
  const screens=[];
  for(const p of primes){
    const d=Number(D%BigInt(p)),e=Number(E%BigInt(p));
    if(!d||!e||d===e)continue;
    const cube=Array.from({length:p},(_,i)=>i*i*i%p);
    const scaledCube=new Set(cube.map(x=>(d*x)%p));
    const good=new Uint8Array(p+1);
    for(let u=0;u<=p;u++){
      const a=u===p?1:u,b=u===p?0:1;
      // The primitive reference root may be infinite modulo p.
      if((e*a-d*b)%p===0){good[u]=1;continue;}
      for(let m=0;m<p;m++){
        const h=(p+cube[(m+a)%p]-cube[m])%p;
        const k=(p+cube[(m+b)%p]-cube[m])%p;
        if((e*h-d*k)%p===0&&scaledCube.has(h)){good[u]=1;break;}
      }
    }
    const inv=new Uint16Array(p);inv[1]=1;
    for(let j=2;j<p;j++)inv[j]=p-(Math.floor(p/j)*inv[p%j])%p;
    const table=new Uint8Array(p*p);
    for(let a=0;a<p;a++)for(let b=0;b<p;b++)table[a*p+b]=b?good[(a*inv[b])%p]:good[p];
    screens.push({p,table,weight:good.reduce((a,b)=>a+b)/(p+1)});
  }
  return screens.sort((s,t)=>s.weight-t.weight);
}
function exactSlope(strip,a,b){
  const [i,j,k,l,m,n]=strip.map(BigInt);
  const D=k**3n-i**3n,E=m**3n-i**3n;
  const A=3n*(E*a-D*b), B=3n*(E*a*a-D*b*b), C=E*a**3n-D*b**3n;
  if(A<=0n||C>=0n)return null;
  const disc=B*B-4n*A*C,rt=rootFloor(disc,2);
  if(rt*rt!==disc)return null;
  let top=rt-B,bot=2n*A,g=gcdBig(top,bot);top/=g;bot/=g;
  if(top<=0n)throw Error("positive root");
  let raw=[top,top+a*bot,top+b*bot], w=raw[1]**3n-raw[0]**3n;
  g=gcdBig(w,D);
  const num=w/g,den=D/g,s=rootFloor(num,3),t=rootFloor(den,3);
  if(s**3n!==num||t**3n!==den)return {quadratic:true};
  const q=s,xyz=raw.map(v=>v*t);
  if(xyz[1]**3n-xyz[0]**3n!==D*q**3n||xyz[2]**3n-xyz[0]**3n!==E*q**3n)throw Error("gap mismatch");
  const values=[i,j,k,l,m,n].map(v=>v*q).concat(xyz);
  const unique=new Set(values).size;
  return {quadratic:true,roots:xyz.map(String),q:String(q),distinct:unique};
}
function positiveDivisors(n){
  const ds=[];for(let v=1;v<=Math.floor(n/v);v++)if(n%v===0){ds.push(v);if(v*v!==n)ds.push(n/v);}
  return ds.sort((a,b)=>a-b);
}
function searchStrip(strip,mode,bound){
  const [i,j,k,l,m,n]=strip;
  const dn=k**3-i**3,en=m**3-i**3;
  if(j**3-i**3!==l**3-k**3||j**3-i**3!==n**3-m**3||!(dn>0&&en>dn))throw Error("strip");
  const D=BigInt(dn),E=BigInt(en);
  const screens=modularScreen(D,E,[7,13,19,31,37,43,61,67,73,79,97]);
  const out={strip,mode,bound,examined:0,modular_survivors:0,primitive_survivors:0,ratio_squares:0,closures:[]};
  function visit(a,b){
    out.examined++;
    for(const {p,table} of screens)if(!table[a%p*p+b%p])return;
    out.modular_survivors++;
    if(gcdNumber(a,b)!==1)return;
    out.primitive_survivors++;
    const result=exactSlope(strip,BigInt(a),BigInt(b));
    if(!result)return;
    out.ratio_squares++;
    if(result.roots)out.closures.push({a,b,...result});
  }
  if(mode==="slope-box"){
    for(let b=2;b<=bound;b++)for(let a=1;a<b;a++)visit(a,b);
  }else if(mode==="missing-pair"){
    // Disjoint union of the three divisibility conditions.
    // Set max b = 3E from 1 - (D/E)^(1/3) >= (1-D/E)/3.
    if(3*en>=2**52)throw Error("enumeration bound");
    for(const b of positiveDivisors(en))for(let a=1;a<b;a++)visit(a,b);
    for(const a of positiveDivisors(dn)){
      const maxB=Number((BigInt(a)*E-1n)/D);
      for(let b=a+1;b<=maxB;b++)if(en%b)visit(a,b);
    }
    for(const c of positiveDivisors(en-dn)){
      const maxB=Number(3n*BigInt(c)*E/(E-D));
      for(let b=c+1;b<=maxB;b++)if(en%b&&dn%(b-c))visit(b-c,b);
    }
  }else throw Error("mode");
  return out;
}
if (typeof require !== "undefined" && require.main===module) {
  const fs=require("node:fs");
  const [mode,input,limitArg]=process.argv.slice(2);
  if(mode==="atlas"){const H=Number(input);const r=atlasBuckets(H,0,2003);const rows=r.strips.map(s=>s.split("\t").map(Number));rows.sort((a,b)=>{for(let i=0;i<6;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});fs.writeFileSync(limitArg,rows.map(s=>s.join("\t")+"\n").join(""));console.log(JSON.stringify({height:H,pairs:r.pairs,triples:r.triples,strips:rows.length}));}
  else {const rows=fs.readFileSync(input,"utf8").trim().split(/\r?\n/).map(s=>s.trim().split(/\s+/).map(Number));console.log(JSON.stringify(rows.map(s=>searchStrip(s,mode,limitArg===undefined?null:Number(limitArg))),null,2));}
}

module.exports={gcdNumber,gcdBig,rootFloor,positiveDivisors,modularScreen,exactSlope,searchStrip};
