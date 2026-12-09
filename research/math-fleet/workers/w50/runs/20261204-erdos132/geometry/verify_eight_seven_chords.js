"use strict";
// Algebraic elimination for eight points on the unit circle with at most seven internal chords.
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
function circleField(order) {
  const cyclo=integerPolynomials().phi(order),dim=cyclo.length-1;
  const zero=Array(dim).fill(0n),one=[1n,...Array(dim-1).fill(0n)];
  const equal = (a,b) => a.every((x,i)=>x===b[i]);
  const add = (a,b) => a.map((x,i)=>x+b[i]);
  const neg = a => a.map(x=>-x);
  const scale = (a,c) => a.map(x=>x*c);
  function multiply(a,b) {
    const c=Array(2*dim-1).fill(0n);
    for(let i=0;i<dim;i++) for(let j=0;j<dim;j++) c[i+j]+=a[i]*b[j];
    for(let k=2*dim-2;k>=dim;k--) for(let d=0;d<dim;d++) c[k-dim+d]-=cyclo[d]*c[k];
    return c.slice(0,dim);
  }
  const powers=[one];const generator=dim===1?[-cyclo[0]]:[0n,1n,...Array(dim-2).fill(0n)];
  for(let j=1;j<order;j++)powers.push(multiply(powers.at(-1),generator));
  const root=n=>powers[(n%order+order)%order];
  const conjugate=(a,j)=>a.reduce((v,x,i)=>add(v,scale(root(i*j),x)),zero);
  const conjugations=Array.from({length:order-2},(_,i)=>i+2).filter(i=>gcdInt(BigInt(i),BigInt(order))===1n);
  const rationalizer=a=>conjugations.reduce((b,j)=>multiply(b,conjugate(a,j)),one);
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
function matchOutside(R,s,old,proj,bad,holes,includeGeneric=false){
  const {plus,minus,times,gcd,without,pack}=R;
  const verdict=new Map();
  let seeds=0;
  const first=[];
  for(let a=0;a<holes+2;a++)for(let b=a+1;b<holes+2;b++)first.push([a,b]);
  for(const [a,b] of first) for(let v=0;v<old.length;v++) for(let w=0;w<old.length;w++){
    if(v===w)continue;
    const index=seeds++;

    const N=minus(old[w],old[v]),D=minus(proj[a],proj[b]);
    const host=times(minus(N,D),plus(N,D));
    if(!N.length||!D.length||!host.length)continue;
    const DD=times(D,D),ND=times(N,D),base=times(s,plus(DD,times(N,N)));
    const oldProducts=old.map(o=>times(o,DD));
    const rel=proj.map(q=>{const spoke=minus(base,times(q,ND));return oldProducts.map(z=>minus(spoke,z));});
    let genericRoot=rel[a][v];
    const invalid=times(bad,times(N,D));
    const exclude=times(invalid,host);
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
          if(!P.length&&!includeGeneric)throw Error("generic");
          const key=[pack(P),pack(N),pack(D)].join("|");verdict.set(key,{p:pack(P),n:pack(N),d:pack(D)});return;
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
  return {seeds,records:[...verdict.values()]};
}
function axialCircleFamily(order,layers,omitted,axis,phase,R,pinnedCount=8,includeGeneric=false,freshLimit=null){
  const {one,root,plus,minus,times,shift,pack}=R;
  const exponent=2*(layers-1),s=shift([one],exponent);
  const mono=(k,j)=>shift([root(j)],k);
  const traced=(k,j)=>plus(mono(exponent+k,j),mono(exponent-k,-j));
  const pins=[];
  for(let l=0;l<layers;l++)for(let j=0;j<order;j++)if(!omitted.includes(l*order+j))pins.push([l,j]);
  if(pins.length!==pinnedCount)throw Error("incorrect pin count");
  if(!pins.some(([a,b],i)=>pins.slice(i+1).some(([c,d])=>a+c===axis&&(b+d)%order===phase)))return null;
  const old=[],proj=[];
  const include=(array,x)=>{if(!array.some(P=>pack(P)===pack(x)))array.push(x)};
  for(let i=0;i<pins.length;i++){const [a,b]=pins[i];
    include(proj,traced(2*a-axis,2*b-phase));
    for(let j=0;j<i;j++){const [c,d]=pins[j];include(old,minus(plus(s,s),traced(2*(a-c),2*(b-d))))}
  }
  let bad=shift([one],1);
  for(let d=1;d<=2*(layers-1);d++)bad=times(bad,minus(shift([one],2*order*d),[one]));
  return matchOutside(R,s,old,proj,bad,freshLimit??(8-old.length),includeGeneric);
}
function offaxisCircleFamily(order,layers,omitted,R,pinnedCount=8,collect=null,freshLimit=null,includeGeneric=false) {
  const {one,zero,root,plus,minus,times,shift,gcd,without,pack}=R;
  const scale=layers-1,S=shift([one],scale),A=[],B=[],coords=[],old=[];
  for(let a=0;a<layers;a++)for(let j=0;j<order;j++)if(!omitted.includes(a*order+j)){
    coords.push([a,j]);A.push(shift([root(j)],scale+a));B.push(shift([root(-j)],scale-a));
  }
  const diffs=[];
  for(let i=0;i<pinnedCount;i++)for(let j=0;j<i;j++){
    const [a,b]=coords[i],[c,d]=coords[j];
    const value=minus(plus(S,S),plus(shift([root(b-d)],scale+a-c),shift([root(d-b)],scale+c-a)));
    if(!old.some(v=>pack(v)===pack(value)))old.push(value);
    diffs.push([minus(B[i],B[j]),minus(A[i],A[j])]);
  }
  const holes=freshLimit??(8-old.length),anchorCount=3+holes,output=new Set();let total=0;
  let bad=shift([one],1);for(let k=1;k<=2*(layers-1);k++)bad=times(bad,minus(shift([one],k*order),[one]));
  const ix=Array.from({length:pinnedCount},(_,i)=>i);
  for(let a=0;a<anchorCount;a++)for(let b=a+1;b<anchorCount;b++)for(let c=b+1;c<anchorCount;c++){
    const T=minus(B[b],B[a]),U=minus(A[b],A[a]),V=minus(B[c],B[a]),W=minus(A[c],A[a]);
    const D=minus(times(T,W),times(U,V)),DD=times(D,D);
    const others=ix.filter(i=>i!==a&&i!==b&&i!==c);
    const tests=[];
    for(let omit=0;omit<1<<others.length;omit++){
      let s=others.filter((_,i)=>!(omit>>i&1));
      if(s.length===pinnedCount-3-holes)tests.push(s);
    }
    for(let l=0;l<old.length;l++)for(let m=0;m<old.length;m++)for(let n=0;n<old.length;n++){
      if(l===m||m===n||l===n)continue;total++;
      const E=minus(old[l],old[m]),F=minus(old[l],old[n]);
      const X=minus(times(E,W),times(U,F)),Y=minus(times(T,F),times(V,E));
      const circle=minus(times(X,Y),DD);
      if(!circle.length)continue;
      const axes=diffs.map(([t,u])=>plus(times(X,t),times(Y,u)));
      if(axes.some(p=>!p.length))continue;
      const Q=times(S,plus(DD,times(X,Y)));
      const oldProducts=old.map(o=>times(DD,o));
      const equations=A.map((v,i)=>{
        const spoke=minus(Q,times(D,plus(times(X,B[i]),times(Y,v))));
        return oldProducts.map(z=>minus(spoke,z));
      });
      let possible=without(equations[a][l],bad);
      if(possible.length===1)continue;
      const labels=old.map((_,i)=>i).filter(i=>i!==l&&i!==m&&i!==n);
      for(const test of tests){
        function visit(P,i,unused){
          if(P.length===1)return;
          if(i===test.length){
            if(!P.length){output.add("GENERIC");if(includeGeneric&&collect)collect({p:"",x:pack(X),y:pack(Y),d:pack(D)});return}
            P=without(P,circle);for(const p of axes)P=without(P,p);
            if(P.length>1){output.add(pack(P));if(collect)collect({p:pack(P),x:pack(X),y:pack(Y),d:pack(D)});}return;
          }
          for(const e of unused){const f=equations[test[i]][e],q=f.length?(P.length?gcd(P,f):without(f,bad)):P;
            if(q.length!==1)visit(q,i+1,unused.filter(v=>v!==e))}
        }
        visit(possible,0,labels);
      }
    }
  }
  return {order,layers,omitted,old:old.length,total,polynomials:[...output]};
}
function rootAtoms(R,strings){
 const {gcd,quo,scale,primitive,pack}=R,parse=s=>s?s.split(";").map(x=>x.split(",").map(BigInt)):[];
 let atoms=[];
 for(const s of new Set(strings)){
   let Q=parse(s);
   const derivative=Q.slice(1).map((x,i)=>scale(x,BigInt(i+1)));
   Q=quo(Q,gcd(Q,derivative));
   const next=[];
   for(const A of atoms){
     if(Q.length<2){next.push(A);continue}
     const D=gcd(A,Q);if(D.length<=1){next.push(A);continue}
     next.push(D);const rem=quo(A,D);if(rem.length>1)next.push(rem);Q=quo(Q,D);
   }
   if(Q.length>1)next.push(Q);atoms=next;
 }
 return atoms;
}
function candidatesAtAtoms(data,R){
 const {gcd,quo,minus,times,pack}=R,parse=s=>s?s.split(";").map(x=>x.split(",").map(BigInt)):[];
 const rows=data.results.map(r=>({...r,P:parse(r.p),N:parse(r.n),D:parse(r.d)}));
 const outcomes=[];
 function visit(P){
   const sites=[];
   for(const r of rows){
     if(gcd(P,r.P).length!==P.length)continue;
     let seen=false;
     for(const s of sites)if(s.axis===r.axis&&s.phase===r.phase){
       const match=gcd(P,minus(times(r.N,s.D),times(s.N,r.D)));
       if(match.length===P.length){seen=true;break}
       if(match.length>1){visit(match);visit(quo(P,match));return}
     }
     if(!seen)sites.push(r);
   }
   outcomes.push({polynomial:pack(P),sites:sites.map(({axis,phase,n,d})=>({axis,phase,n,d}))});
 }
 for(const p of rootAtoms(R,rows.map(r=>r.p)))visit(p);
 return outcomes;
}
function extendRootAtoms(data,R){
  const {one,root,scale,multiply,plus,minus,times,shift,pack,primitive,gcd,quo}=R;
  const parse=s=>s?s.split(";").map(x=>x.split(",").map(BigInt)):[];
  const degree=2*(data.k-1),S=shift([one],degree),rows=[];
  const constant=[one];
  const mono=(k,j)=>shift([root(j)],k);
  for(let l=0;l<data.k;l++)for(let j=0;j<data.h;j++)if(!data.miss.includes(l*data.h+j))
    rows.push([mono(degree+2*l,2*j),mono(degree-2*l,-2*j),S]);
  const pinnedCount=data.pinnedCount??8, paletteMax=data.paletteMax??8;
  if(rows.length!==pinnedCount)throw Error("incorrect pin count");
  function difference(a,b){
    const D=times(a[2],b[2]);
    return [times(minus(times(a[0],b[2]),times(b[0],a[2])),
                  minus(times(a[1],b[2]),times(b[1],a[2]))),times(D,D)];
  }
  const leaves=[];
  function run(P,sites){
    const points=data.omitCenter?[...rows]:[...rows,[[],[],constant]];
    for(const q of sites){
      if(q.x!==undefined){points.push([parse(q.x),parse(q.y),parse(q.d)]);continue;}
      const N=parse(q.n),D=parse(q.d);
      points.push([times(N,mono(degree+q.axis,q.phase)),times(N,mono(degree-q.axis,-q.phase)),times(D,S)]);
    }
    // Reduce each numerator and denominator modulo P without changing their ratio.
    const lead=P.at(-1)[0];
    function reduce(a){
      let d=1n;
      while(a.length>=P.length){
        const coef=a.at(-1),k=a.length-P.length;
        a=minus(a.map(x=>scale(x,lead)),shift(P.map(x=>multiply(x,coef)),k));d*=lead;
      }
      return [a,d];
    }
    function short(a){
      const [x,d]=reduce(a[0]),[y,e]=reduce(a[1]);
      if(!y.length)throw Error("vanishing point denominator");
      return [x.map(t=>scale(t,e)),y.map(t=>scale(t,d))];
    }
    const spectra=[],memo=new Map();
    const SPLIT={};
    function label(i,j){
      if(i===j)throw Error("diagonal");
      const key=Math.min(i,j)*points.length+Math.max(i,j);
      if(memo.has(key))return memo.get(key);
      const val=short(difference(points[i],points[j]));
      let answer=spectra.length;
      for(let s=0;s<spectra.length;s++){
        const old=spectra[s],delta=minus(times(val[0],old[1]),times(old[0],val[1]));
        const Q=gcd(P,delta);
        if(Q.length===P.length){answer=s;break}
        if(Q.length>1){SPLIT.poly=Q;throw SPLIT}
      }
      if(answer===spectra.length)spectra.push(val);memo.set(key,answer);return answer;
    }
    const union=(a,b)=>[...new Set([...a,...b])];
    try{
      const host=[];for(let i=0;i<pinnedCount;i++)for(let j=0;j<i;j++)host.push(label(i,j));
      const base=[...new Set(host)];
      if(base.length>paletteMax){leaves.push({p:pack(P),maximum:pinnedCount,wide:true});return}
      const extra=points.map((_,i)=>i).slice(pinnedCount);
      const banks=new Map();
      for(const x of extra)banks.set(x,union(base,Array.from({length:pinnedCount},(_,i)=>label(x,i))));
      let maximum=pinnedCount,visits=0;
      function thirteenAllowed(picked) {
        const vertices=[...Array.from({length:pinnedCount},(_,i)=>i),...picked];
        if(vertices.length!==13)return true;
        const total=1<<13, masks=new Uint16Array(total), sizes=new Uint8Array(total),byLabel=new Map();
        function edgeColor(i,j){
          const tag=label(vertices[i],vertices[j]);if(!byLabel.has(tag))byLabel.set(tag,byLabel.size);
          return 1<<byLabel.get(tag);
        }
        for(let set=1;set<total;set++){
          const bit=set&-set,i=31-Math.clz32(bit),rest=set^bit;
          sizes[set]=sizes[rest]+1;if(sizes[set]>12)continue;
          let known=masks[rest];
          for(let v=rest;v;v&=v-1)known|=edgeColor(i,31-Math.clz32(v&-v));
          masks[set]=known;if(sizes[set]!==8&&sizes[set]!==12)continue;
          let count=0;for(let v=known;v;v&=v-1)count++;
          if(count<(sizes[set]===8?7:8))return false;
        }
        return true;
      }
      function expand(picked,remaining,colors){
        if(data.checkThirteenSubboards&&!thirteenAllowed(picked))return;
        maximum=Math.max(maximum,pinnedCount+picked.length);visits++;
        for(let j=0;j<remaining.length;j++){
          const x=remaining[j],vals=union(union(colors,banks.get(x)),picked.map(y=>label(x,y)));
          if(vals.length<=paletteMax)expand([...picked,x],remaining.slice(j+1),vals);
        }
      }
      expand([],extra.filter(x=>banks.get(x).length>=(data.minPinnedLabels??0)&&banks.get(x).length<=paletteMax),base);
      leaves.push({p:pack(P),candidates:sites.length,distinct:spectra.length,visits,maximum,...(data.criticalSize&&maximum>=data.criticalSize?{sites}:{} )});
    }catch(e){
      if(e!==SPLIT)throw e;
      run(SPLIT.poly,sites);run(quo(P,SPLIT.poly),sites);
    }
  }
  for(const atom of data.a){
    if(atom.sites.length<(data.orderCap??16)-pinnedCount){leaves.push({p:atom.polynomial,candidates:atom.sites.length,maximum:pinnedCount+(data.omitCenter?0:1)+atom.sites.length,short:true});continue}
    run(parse(atom.polynomial),atom.sites);
  }
  return leaves;
}

function rationalCircleField(order){
 if(order!==1&&order!==2)throw Error("rational roots only");
 const P=integerPolynomials();
 return {one:1n,zero:0n,root:j=>order===1||j%2===0?1n:-1n,
   scale:(a,n)=>a*n,multiply:(a,b)=>a*b,plus:P.add,minus:P.sub,times:P.mul,shift:P.shift,
   primitive:P.prim,gcd:P.gcd,quo:P.quo,without:P.without,constPoly:n=>[BigInt(n)],pack:p=>p.map(String).join(";")};
}

module.exports={integerPolynomials,circleField,rationalCircleField,offaxisCircleFamily,axialCircleFamily,rootAtoms,candidatesAtAtoms,extendRootAtoms};
if(require.main===module){
const families = [[2,4,[]],[3,3,[0]],[3,3,[3]],[5,2,[0,1]],[5,2,[0,2]],[5,2,[0,5]],[4,2,[]]];
const expectedBounds=[11,9,10,9,9,9,14];
for(const [index,[h,k,miss]] of families.entries()){
  const off=offaxisCircleFamily(h,k,miss,circleField(h));
  if(off.polynomials.length)throw Error("off-axis residual");
  const ring=circleField(2*h),results=[];let seeds=0;
  for(let axis=0;axis<=2*(k-1);axis++)for(let phase=0;phase<h;phase++){
    const q=axialCircleFamily(h,k,miss,axis,phase,ring);if(!q)continue;
    seeds+=q.seeds;
    for(const r of q.records)results.push({...r,axis,phase});
  }
  const atoms=candidatesAtAtoms({h,k,miss,results},ring);
  const end=extendRootAtoms({h,k,miss,a:atoms},ring);
  const maximum=Math.max(9,...end.map(r=>r.maximum));
  if(maximum!==expectedBounds[index])throw Error("population mismatch");
  const histogram={};for(const row of end)histogram[row.maximum]=(histogram[row.maximum]||0)+1;
  console.log(JSON.stringify({h,k,miss,old:off.old,offAxisSeeds:off.total,axialSeeds:seeds,axialRecords:results.length,atoms:atoms.length,finalAtoms:end.length,histogram,maximum}));
}

}
