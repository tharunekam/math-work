"use strict";
function rootOfUnityRing(order) {
  if(order!==3&&order!==5)throw Error("expected a prime of order three or five");
  const dim=order-1,zero=Array(dim).fill(0n),one=[1n,...Array(dim-1).fill(0n)];
  const equal = (a,b) => a.every((x,i)=>x===b[i]);
  const add = (a,b) => a.map((x,i)=>x+b[i]);
  const neg = a => a.map(x=>-x);
  const scale = (a,c) => a.map(x=>x*c);
  function multiply(a,b) {
    const c=Array(2*dim-1).fill(0n);
    for(let i=0;i<dim;i++) for(let j=0;j<dim;j++) c[i+j]+=a[i]*b[j];
    for(let k=2*dim-2;k>=dim;k--) for(let d=1;d<=dim;d++) c[k-d]-=c[k];
    return c.slice(0,dim);
  }
  const powers=Array.from({length:order},(_,j)=>Array.from({length:dim},(_,i)=>j===dim?-1n:(i===j?1n:0n)));
  const root = n => powers[(n%order+order)%order];
  const conjugate = (a,j) => a.reduce((v,x,i)=>add(v,scale(root(i*j),x)),zero);
  const rationalizer = a => Array.from({length:order-2},(_,i)=>i+2).reduce((b,j)=>multiply(b,conjugate(a,j)),one);
  function gcdInt(a,b) {
    a=a<0n?-a:a; b=b<0n?-b:b;
    while(b) [a,b]=[b,a%b];
    return a;
  }
  const trim = a => {while(a.length&&equal(a[a.length-1],zero))a.pop();return a};
  const plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||zero,b[i]||zero)));
  const minus=(a,b)=>plus(a,b.map(neg));
  function times(a,b) {
    if(!a.length||!b.length)return [];
    const c=Array(a.length+b.length-1).fill(zero);
    for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++) c[i+j]=add(c[i+j],multiply(a[i],b[j]));
    return trim(c);
  }
  const shift=(a,n)=>a.length?[...Array(n).fill(zero),...a]:[];
  function primitive(a) {
    a=trim(a);
    if(!a.length)return [];
    const lead=a[a.length-1];
    if(lead.slice(1).some(x=>x!==0n)){
      const b=rationalizer(lead);
      a=a.map(x=>multiply(x,b));
    }
    let g=a.flat().reduce(gcdInt,0n);
    if(a[a.length-1][0]<0n)g=-g;
    return g===1n?a:a.map(c=>c.map(x=>x/g));
  }
  function rem(a,b) {
    if(!b.length)throw Error("division by zero polynomial");
    a=primitive(a); b=primitive(b);
    while(a.length>=b.length){
      const ca=a[a.length-1][0],cb=b[b.length-1][0];
      a=primitive(minus(a.map(x=>scale(x,cb)),shift(b.map(x=>scale(x,ca)),a.length-b.length)));
    }
    return a;
  }
  function gcd(a,b){
    a=primitive(a); b=primitive(b);
    if(a.length<b.length)[a,b]=[b,a];
    while(b.length) [a,b]=[b,rem(a,b)];
    return a;
  }
  function quo(a,b) {
    a=primitive(a);b=primitive(b);
    if(b.length<=1)return a;
    let q=[];
    while(a.length>=b.length){
      const ca=a[a.length-1],cb=b[b.length-1][0],k=a.length-b.length;
      q=plus(q.map(x=>scale(x,cb)),shift([ca],k));
      a=minus(a.map(x=>scale(x,cb)),shift(b.map(x=>multiply(x,ca)),k));
    }
    if(a.length)throw Error("inexact polynomial quotient");
    return primitive(q);
  }
  function without(a,b){
    if(!a.length)return [];
    a=primitive(a);
    while(a.length>1){const c=gcd(a,b);if(c.length<=1)break;a=quo(a,c)}
    return a;
  }
  const constPoly = n => [scale(one,BigInt(n))];
  const pack = a=>a.map(x=>x.map(String).join(",")).join(";");
  return {zero,one,root,scale,multiply,plus,minus,times,shift,primitive,gcd,quo,without,constPoly,pack};
}

function integerPolynomials(){
  const trim=a=>{while(a.length&&a[a.length-1]===0n)a.pop();return a};
  const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
  const sub=(a,b)=>add(a,b.map(x=>-x));
  const shift=(a,n)=>a.length?[...Array(n).fill(0n),...a]:[];
  function mul(a,b){if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);
    for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)if(b[j])c[i+j]+=a[i]*b[j];
    return trim(c)}
  function igcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
  function prim(a){a=trim(a);if(!a.length)return [];let g=a.reduce(igcd,0n);if(a.at(-1)<0n)g=-g;return g===1n?a:a.map(x=>x/g)}
  function rem(a,b){a=prim(a);b=prim(b);if(!b.length)throw Error("zero divisor");
    while(a.length>=b.length){const ca=a.at(-1),cb=b.at(-1),g=igcd(ca,cb);
      a=prim(sub(a.map(x=>x*(cb/g)),shift(b.map(x=>x*(ca/g)),a.length-b.length)))}return a}
  function gcd(a,b){a=prim(a);b=prim(b);while(b.length)[a,b]=[b,rem(a,b)];return a}
  function quo(a,b){a=prim(a);b=prim(b);if(b.length<=1)return a;let q=[];
    while(a.length>=b.length){const ca=a.at(-1),cb=b.at(-1),k=a.length-b.length;
      q=add(q.map(x=>x*cb),shift([ca],k));
      a=sub(a.map(x=>x*cb),shift(b.map(x=>x*ca),k))}
    if(a.length)throw Error("inexact quotient");return prim(q)}
  function without(a,b){if(!a.length)return [];a=prim(a);
    while(a.length>1){const d=gcd(a,b);if(d.length<=1)break;a=quo(a,d)}return a}
  const cyclo=[];
  function phi(n){if(cyclo[n])return cyclo[n];let a=sub(shift([1n],n),[1n]);
    for(let i=1;i<n;i++)if(n%i===0)a=quo(a,phi(i));return cyclo[n]=a}
  return {add,sub,mul,shift,prim,gcd,quo,without,phi};
}

function progressionExtensions(R,k) {
  const {add,sub,mul,shift,prim,gcd,without,phi}=R;
  const mon=d=>shift([1n],d),S=mon(16),trace=d=>add(mon(16+d),mon(16-d));
  const old=Array.from({length:8},(_,i)=>sub(add(S,S),trace(2*i+2)));
  const exponents=[...new Set(Array.from({length:9},(_,i)=>Math.abs(2*i-k)))].sort((a,b)=>a-b);
  const proj=exponents.map(trace);
  let forbidden=mon(1);
  for(let d=1;d<=32;d++)if((d%2?d:d/2)<=16)forbidden=mul(forbidden,phi(d));
  const records=new Set(),seeds=[];
  for(let v=0;v<8;v++)for(let w=0;w<8;w++){
    if(v===w)continue;
    const N=sub(old[w],old[v]),D=sub(proj[0],proj[1]);
    const host=sub(N,D);
    if(k%2===0&&!host.length)continue;
    const invalid=mul(forbidden,mul(N,D)),exclude=k%2===0?mul(invalid,host):invalid;
    const clean=p=>without(p,exclude),DD=mul(D,D),ND=mul(N,D),base=mul(S,add(DD,mul(N,N)));
    const rel=proj.map(T=>old.map(O=>sub(sub(base,mul(ND,T)),mul(DD,O))));
    let candidates=[clean(rel[0][v])];
    for(let i=2;i<proj.length&&candidates.length;i++){
      const ph=rel[i].filter((_,j)=>j!==v&&j!==w);
      if(ph.some(p=>!p.length))continue;
      const keep=new Map();
      for(const p of candidates)if(!p.length||p.length>1)for(const f of ph){
        const q=p.length?gcd(p,f):clean(f);if(q.length>1)keep.set(q.join(','),q)}
      candidates=[...keep.values()];
    }
    for(const P of candidates)if(!P.length||P.length>1){
      if(!P.length)throw Error("generic nonhost progression point");
      records.add(P.join(','));seeds.push([v,w,P.join(',')]);
    }
  }
  return {k,records:[...records],seeds};
}

function matchSpokes(R,s,old,proj,bad,hostAtOne,holes){
  const {plus,minus,times,gcd,without,pack}=R;
  const verdict=new Set();
  let seeds=0;
  const first=[];
  for(let a=0;a<holes+2;a++)for(let b=a+1;b<holes+2;b++)first.push([a,b]);
  for(const [a,b] of first) for(let v=0;v<old.length;v++) for(let w=0;w<old.length;w++){
    if(v===w)continue;
    seeds++;

    const N=minus(old[w],old[v]),D=minus(proj[a],proj[b]);
    const host=minus(N,D);
    if(!N.length||!D.length||(hostAtOne&&!host.length))continue;
    const DD=times(D,D),ND=times(N,D),base=times(s,plus(DD,times(N,N)));
    const rel=proj.map(q=>old.map(o=>minus(minus(base,times(q,ND)),times(o,DD))));
    let genericRoot=rel[a][v];
    const invalid=times(bad,times(N,D));
    const exclude=hostAtOne?times(invalid,host):invalid;
    const clean=u=>without(u,exclude);
    genericRoot=clean(genericRoot);
    if(genericRoot.length===1)continue;
    const others=proj.map((_,i)=>i).filter(i=>i!==a&&i!==b);
    for(let omit=0;omit<(1<<others.length);omit++){
      if(others.filter((_,i)=>omit&(1<<i)).length!==holes)continue;
      const test=others.filter((_,i)=>!(omit&(1<<i)));
      const visit=(P,k)=>{
        if(P.length===1)return;
        if(k===test.length){
          if(!P.length)throw Error("generic candidate survived");
          verdict.add(pack(P));return;
        }
        const pol=rel[test[k]].filter((_,i)=>i!==v&&i!==w);
        if(pol.some(f=>!f.length)){visit(P,k+1);return}
        const seen=new Map();
        for(const f of pol){
          const q=P.length?gcd(P,f):clean(f);
          if(q.length>1)seen.set(pack(q),q);
        }
        for(const q of seen.values())visit(q,k+1);
      };
      visit(genericRoot,0);
    }
  }
  return {seeds,polynomials:[...verdict].sort()};
}

function twoLayerTest(order,axis) {
  const R=rootOfUnityRing(order),{one,root,plus,minus,times,shift,pack}=R;
  const scale=order===3?4:2;
  const s=shift([one],scale);
  const mono=(k,j)=>shift([root(j)],k);
  const trace=(k,j)=>plus(mono(scale+k,j),mono(scale-k,-j));
  const chord=(k,j)=>minus(plus(s,s),trace(k,j));
  const old=[],proj=[];
  for(let j=1;j<=(order-1)/2;j++)old.push(chord(0,j));
  const layers=order===3?3:2;
  for(let k=1;k<layers;k++)for(let j=0;j<order;j++)old.push(chord(2*k,j));
  for(let k=0;k<layers;k++)for(let j=0;j<order;j++){
    const T=trace(2*k-axis,j);
    if(!proj.some(P=>pack(P)===pack(T)))proj.push(T);
  }
  let bad=shift([one],1);
  for(let d=1;d<=2*(layers-1);d++)bad=times(bad,minus(shift([one],2*order*d),[one]));
  const holes=order===5&&axis===0?2:1;
  const r=matchSpokes(R,s,old,proj,bad,axis%2===0,holes);
  const expected=[];
  if(axis===1){
    const degree=order===5?2:4;
    for(let j=0;j<order;j++){
      let P=[];
      for(let d=0;d<=degree;d++)P=plus(P,shift([root((degree-d)*j)],2*d));
      expected.push(pack(P));
    }
  }
  if(r.polynomials.join("|")!==expected.sort().join("|"))throw Error("unexpected coset factors");
  return {order,axis,seeds:r.seeds,factors:r.polynomials.length};
}
function checkAll(){
  const R=integerPolynomials();
  for(let k=1;k<=8;k++){
    const a=progressionExtensions(R,k);
    const expected=k%2?[R.mul(R.phi(17),R.phi(34)).join(',')]:[];
    if(a.records.join("|")!==expected.join("|"))throw Error("unexpected progression factors");
    console.log("progression",k,"seeds",56,"nonhost factors",a.records.length);
  }
  for(const order of [3,5])for(let axis=0;axis<=(order===3?2:1);axis++)console.log(twoLayerTest(order,axis));
}
checkAll();