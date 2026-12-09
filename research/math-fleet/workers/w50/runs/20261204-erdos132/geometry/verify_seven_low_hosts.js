"use strict";
function sevenCalibrated(input,sets,joinFreeShell=false) {
  const order=input.n,n=order/2,{exp,degree}=input,p=BigInt(input.p),k=BigInt(input.k),w=BigInt(input.w),g=BigInt(input.g);
  const mod=x=>(x%p+p)%p;
  function power(a,j){let r=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)r=r*a%p;return r}
  const F=1n<<BigInt(exp);
  if(p!==k*F+1n||k%2n!==1n||k>=F||power(w,(p-1n)/2n)!==p-1n||p<=4096n**BigInt(degree))throw Error("Proth or norm bound");
  const U=Array.from({length:order},(_,i)=>power(g,BigInt(i)));
  if(new Set(U).size!==order||power(g,BigInt(order))!==1n)throw Error("root order");
  const pack=(a,b)=>mod(a)+p*mod(b);
  const plus=(x,y)=>pack(x%p+y%p,x/p+y/p),minus=(x,y)=>pack(x%p-y%p,x/p-y/p);
  const mul=(x,y)=>pack(x%p*(y%p)+w*(x/p)*(y/p),(x%p)*(y/p)+(x/p)*(y%p));
  const dist=(a,b)=>mul(minus(a[0],b[0]),minus(a[1],b[1]));
  function squareRoot(delta){
    if(delta===0n)return 0n;
    let v=delta,extension=false;
    if(power(v,(p-1n)/2n)!==1n){v=mod(v*power(w,p-2n));extension=true}
    let r=power(v,(k+1n)/2n),t=power(v,k),c=power(w,k),m=exp;
    while(t!==1n){let i=1,s=t*t%p;while(s!==1n&&i<m){s=s*s%p;i++}
      if(i>=m)throw Error("square root failure");
      const b=power(c,1n<<BigInt(m-i-1));r=r*b%p;t=t*b%p*b%p;c=b*b%p;m=i;}
    const root=extension?pack(0n,r):r;if(mul(root,root)!==delta)throw Error("bad root");return root;
  }
  if(input.octagonFree){
    if(n!==8)throw Error("regular octagon only");
    const old=Array.from({length:4},(_,i)=>mod(2n-U[2*i+2]-U[(order-2*i-2)%order]));
    const all=new Set([2n*power(3n,p-2n)%p]);
    for(const a of old)for(const b of old)all.add(a*power(b,p-2n)%p);
    const kept=[];
    for(const u of all)for(const t of [squareRoot(u),minus(0n,squareRoot(u))]){
      const fresh=Array.from({length:4},(_,i)=>{const T=mod(U[2*i+1]+U[order-2*i-1]);return minus(plus(1n,u),mul(t,T))});
      if(fresh.some(x=>old.includes(x))||new Set(fresh).size!==4)continue;
      const palette=new Set([...old,...fresh]);
      if(old.every(x=>palette.has(mul(x,u))))kept.push([String(u),String(t)]);
    }
    return {scales:all.size,kept}
  }
  const host=Array.from({length:n},(_,i)=>[U[2*i],U[(order-2*i)%order]]);
  const old=Array.from({length:n>>1},(_,i)=>dist(host[0],host[i+1]));
  const pointKey=(x,y)=>x+","+y,candidates=new Map();
  const add=(x,y)=>candidates.set(pointKey(x,y),[x,y]);for(const [x,y] of host)add(x,y);add(0n,0n);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const [za,wa]=host[a],[zb,wb]=host[b],[zc,wc]=host[c],T=wb-wa,U=zb-za,V=wc-wa,W=zc-za,det=mod(T*W-U*V);
    if(!det)throw Error("collinear pins");const inv=power(det,p-2n);
    for(const va of old)for(const vb of old)for(const vc of old){
      const x=mod(((va-vb)*W-(va-vc)*U)*inv),y=mod((T*(va-vc)-V*(va-vb))*inv);
      if(dist([x,y],host[a])===va)add(x,y);
    }
  }
  if(input.pairGrade){
  if(p<=256n**BigInt(4*degree))throw Error("two-pin norm bound");
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(const R of old)for(const S of old){
    const delta=dist(host[a],host[b]),inv=power(delta,p-2n);
    const sum=mod(delta+R-S),disc=mod(sum*sum-4n*delta*R),root=squareRoot(disc);
    for(const sign of [root,minus(0n,root)]){
      const eta=mul(plus(sum,sign),(p+1n)/2n),conj=minus(sum,eta);
      const x=plus(host[a][0],mul(mul(minus(host[b][0],host[a][0]),eta),inv));
      const y=plus(host[a][1],mul(mul(minus(host[b][1],host[a][1]),conj),inv));
      if(dist([x,y],host[a])!==R||dist([x,y],host[b])!==S)throw Error("two-pin intersection");
      add(x,y);
    }
  }
  }
  const cramerSize=candidates.size;
  for(let j=0;j<n;j++)for(let i=0;i<n;i++)for(const v of old){
    const a=(2*i-j+order)%order,T=mod(U[a]+U[(order-a)%order]);
    const r=squareRoot(mod(T*T-4n*(1n-v)));
    for(const a of [r,minus(0n,r)]){
      const t=mul(plus(T,a),(p+1n)/2n);
      if(plus(minus(mul(t,t),mul(T,t)),mod(1n-v))!==0n)throw Error("bad quadratic");
      add(mul(t,U[j]),mul(t,U[(order-j)%order]));
    }
  }
  const points=[...candidates.values()],index=new Map(points.map((v,i)=>[pointKey(...v),i]));
  const hostIndices=host.map(v=>index.get(pointKey(...v))),center=index.get("0,0");
  const regular=new Set([...hostIndices,center]);

  const answers=[];
  for(const ix of sets){
    const B=ix.map(i=>hostIndices[i]);
    const pool=[],oldSet=new Set(old),union=(a,b)=>[...new Set([...a,...b])];
    for(let q=0;q<points.length;q++){
      if(regular.has(q))continue;
      const fresh=[...new Set(B.map(j=>dist(points[q],points[j])).filter(x=>!oldSet.has(x)))];
      if(fresh.length+old.length<=8)pool.push({index:q,fresh});
    }
    let maximum=0,visits=0;
    const need=n===7?3:4;
    const shell=joinFreeShell?require('./thirteen-low-circle-shells.js').lowShellCheck({n,p,order,U,host,points,B,oldSet,dist,mod,mul,plus,minus,power}):null;
    function grow(picked,free,colors){
      visits++;maximum=Math.max(maximum,picked.length);
      if(shell&&picked.length===need){shell.visit(picked,colors);return;}
      for(let i=0;i<free.length&&(shell?picked.length+free.length-i>=need:picked.length+free.length-i>maximum);i++){
        const x=free[i],other=picked.map(y=>dist(points[x.index],points[y.index])).filter(v=>!oldSet.has(v));
        const palette=union(union(colors,x.fresh),other);
        if(palette.length+old.length<=8)grow([...picked,x],free.slice(i+1),palette);
      }
    }
    grow([],pool,[]);
    answers.push({ix,individual:pool.length,maximum,visits,...(shell?shell.result():{})});
  }
  return {n,cramerSize,total:points.length,answers};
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
function heptagonScale(R){
  const {one,root,scale,plus,minus,multiply,times,gcd,pack,without,primitive}=R;
  const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]);
  const trace=k=>add(root(k),root(-k)),T=[0,1,2,3].map(trace),O=T.slice(1).map(v=>sub(scale(one,2n),v));
  const keys=new Set(),maps=[];
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(a!==b)for(let c=0;c<4;c++)if(c!==a&&c!==b){
    const A=sub(T[b],T[a]),B=sub(T[c],T[a]);
    for(let e=0;e<4;e++)for(let f=0;f<4;f++)if(e!==f)for(let g=0;g<4;g++)if(g!==e&&g!==f){
      const E=sub(T[f],T[e]),F=sub(T[g],T[e]);
      if(sub(multiply(A,F),multiply(B,E)).every(x=>x===0n)){
        maps.push([a,b,c,e,f,g]);if(a!==e||b!==f||c!==g)throw Error("nonidentity triple map");
      }
    }
  }
  const eq=O.map(o=>[...O.map(v=>[scale(v,-1n),scale(one,0n),o]),
                   ...T.map(v=>[scale(one,-1n),v,sub(o,one)])]);
  const tsq1=[scale(one,-1n),scale(one,0n),one];
  for(let i=0;i<3;i++)for(let j=0;j<i;j++)for(const a of eq[i])for(const b of eq[j]){
    const q=without(gcd(a,b),tsq1);
    if(q.length>1)keys.add(pack(q));
  }
  return {identityTripleMatches:maps.length,extraScalePolynomials:[...keys]};
}
function octagonScale(R,steps=[1,2,3,4]){
  const {one,root,scale,plus,minus,gcd,without,pack}=R;
  const t=i=>root(i).map((x,j)=>x+root(-i)[j]),sub=(a,b)=>a.map((x,j)=>x-b[j]);
  const T=[1,3,5,7].map(t),O=[2,4,6,8].map(i=>sub(scale(one,2n),t(i)));
  const holes=steps.map(k=>O[k-1]).map(o=>[...O.map(v=>[scale(v,-1n),scale(one,0n),o]),
                       ...T.map(v=>[scale(one,-1n),v,sub(o,one)])]);
  const circle=[scale(one,-1n),scale(one,0n),one],out=new Set();
  function visit(P,i){if(i===steps.length){out.add(pack(P));return;}for(const pol of holes[i]){const q=P?gcd(P,pol):without(pol,circle);if(q.length>1)visit(q,i+1);}}
  visit(null,0);return [...out];
}
const inputs=[
  {
    "n": 14,
    "degree": 6,
    "p": "6063680276383533617865372582818605757954875359352257339457537",
    "k": "483",
    "exp": 193,
    "w": "5",
    "g": "4847077983506453266976176352938223066355502557846395348145302",
    "pairGrade": true
  },
  {
    "n": 16,
    "degree": 8,
    "p": "20757778578737256449508514988033",
    "k": "131",
    "exp": 97,
    "w": "3",
    "g": "4941558748216319771680404655844"
  },
  {
    "n": 18,
    "degree": 6,
    "p": "1445044143758111435390977",
    "k": "153",
    "exp": 73,
    "w": "5",
    "g": "61705071292003549733924"
  },
  {
    "n": 20,
    "degree": 8,
    "p": "49913742383986532683932688711681",
    "k": "315",
    "exp": 97,
    "w": "11",
    "g": "27826562785754574430783881152719"
  },
  {
    "n": 22,
    "degree": 10,
    "p": "7398483024538841748582590097520397910017",
    "k": "2783",
    "exp": 121,
    "w": "3",
    "g": "6218977970791870959135825815358022535701"
  }
];
module.exports={circleField,octagonScale,sevenCalibrated,inputs};
if(require.main===module){
const fs=require("node:fs"),path=require("node:path");
const lock=JSON.parse(fs.readFileSync(path.join(__dirname,"seven-low-hosts.json"),"utf8"));
for(const [i,input] of inputs.entries()){
  const q=sevenCalibrated(input,lock[i].answers.map(r=>r.ix));
  if(JSON.stringify(q)!==JSON.stringify(lock[i]))throw Error("calibrated census mismatch");
  console.log(JSON.stringify(q));
}
const triple=heptagonScale(circleField(7));
if(triple.identityTripleMatches!==24||triple.extraScalePolynomials.length||octagonScale(circleField(16)).length)throw Error("unaccounted uncalibrated shell");
console.log("Seven- and eight-fold uncalibrated scale eliminations both empty off the unit circle.");

}
