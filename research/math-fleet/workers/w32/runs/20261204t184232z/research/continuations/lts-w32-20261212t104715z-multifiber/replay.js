function replay(cases){
const abs=x=>x<0n?-x:x, norm=([x,y])=>x*x+y*y, prod=([x,y],[a,b])=>[x*a-y*b,x*b+y*a],gcd=(a,b)=>b?gcd(b,a%b):abs(a),det=([x,y],[u,v])=>x*v-y*u;
let fields=0,edges=0,triples=0,designated=0,seedChecks=0;
const seen=new Set(), buffers=[[1,6],[5,4],[7,2],[5,6],[3,8],[5,8]].map(x=>x.map(BigInt));
for(const e of cases){
 const {gamma,D,R,label,cs,g}=e,[u,v]=gamma, key=[u,v,R].join(",");
 if(!seen.has(key)){
  seen.add(key);
  const byNorm=new Map();
  for(let y=1-2*Math.ceil(R/2);y<=R;y+=2)for(let x=-2*Math.floor(R/2);x<=R;x+=2){
   if(x*x+y*y>R*R)continue;
   const X=u-u*x-v*y,Y=v-v*x+u*y; // use correct direct gamma - bar(gamma)*c below
   const d=(u-u*x-v*y)**2+(v-u*y+v*x)**2;
   if(gcd(BigInt(d),BigInt(D))!==1n)continue;
   if(!byNorm.has(d))byNorm.set(d,[]);
   byNorm.get(d).push([x,y]);
  }
  let max=0,bestL=Infinity;
  for(const [l,points] of byNorm){
   const c=new Set(points.map(([x,y])=>x>0||(x===0&&y>0)?x+","+y:(-x)+","+(-y)));
   if(c.size>max||(c.size===max&&l<bestL)){max=c.size;bestL=l}
   for(let i=1;i<points.length;i++)for(let j=i+1;j<points.length;j++){
    const [x,y]=points[0],[a,b]=points[i],[c,d]=points[j],t=(a-x)*(d-y)-(b-y)*(c-x);
    if(!t||t%(4*D*D)!==0||27*R**4<64*D**4)throw Error("determinant theorem");
    triples++;
   }
  }
  if(max!==cs.length||bestL!==label)throw Error("seed max mismatch "+key+" "+[max,bestL,cs.length,label]);
  seedChecks++;
 }
 let words=[];for(let mask=0;mask<2**g;mask++){let w=[1n,0n];for(let j=0;j<g;j++){const [a,b]=buffers[j];w=prod(w,[a,mask&(1<<j)?-b:b])}words.push(w)}
 for(const control of [false,true]){
  let A=[],wits=[];
  for(const w of words){
   const pin=prod(w,[BigInt(u),BigInt(v)]), tag=prod(w,[BigInt(u),BigInt(-v)]),k=A.length;
   A.push(pin,pin.map(x=>-x));let idx=[];
   for(let [x,y] of cs){if(control)y=-y;const [a,b]=prod(tag,[BigInt(x),BigInt(y)]);idx.push(A.length);A.push([b,-a],[-b,a])}wits.push([k,idx]);
  }
  const n=A.length, S=new Set(A.map(String));if(S.size!==n||A.some(([x,y])=>S.has(String([-y,x]))))throw Error("card/disjoint");
  let K=new Set(),G=0n,R2=0n,maxFiber=0,trip=0,des=0;
  const matrix=A.map(a=>A.map(b=>{const d=norm(a)+norm(b)+2n*det(a,b);K.add(d);G=gcd(G,d);edges++;return d}));
  for(const a of A)if(norm(a)>R2)R2=norm(a);
  for(const row of matrix){const f={};for(const d of row)f[d]=(f[d]||0)+1;for(const m of Object.values(f)){maxFiber=Math.max(maxFiber,m);trip+=m*(m-1)*(m-2)/6}}
  for(const [i,js] of wits)if(js.every(j=>matrix[i][j]===matrix[i][js[0]])){des++;if(!control&&matrix[i][js[0]]!==BigInt(label)*norm(words[0]))throw Error("label")}
  const Q=BigInt(D)*norm(words[0]),got={n,K:K.size,gcd:String(G),Q:String(Q),radius2:String(R2),subperiod:R2<Q*Q,edges:n*n,triples:trip,maxFiber,designated:des};
  const want=control?e.control:e.constructed;for(const [k,v] of Object.entries(got)){if(v!==want[k])throw Error("field "+key+" "+k);fields++}
  designated+=des;
 }
}
return {cases:2*cases.length,edges,fields,seedChecks,determinantChecks:triples,designated};
}
console.log(JSON.stringify(replay(require('./multifiber.json')),null,2));
