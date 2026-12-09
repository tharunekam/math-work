function run(){
 const P=[[5,2,1],[13,3,2],[17,4,1],[101,10,1],[109,10,3],[113,8,7]],q=P.reduce((a,p)=>a*p[0],1),W=[0,3,5,6].flatMap(a=>[0,3,5,6].map(b=>a+8*b));
 const N=z=>z[0]*z[0]+z[1]*z[1], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], conj=a=>[a[0],-a[1]],gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)},mod=(a,p)=>((a%p)+p)%p,word=(w,mask=63)=>P.reduce((a,p,i)=>mask>>i&1?mul(a,[p[1],w>>i&1?-p[2]:p[2]]):a,[1,0]),key=z=>z.join(","),res=(z,g)=>key(mul(z,conj(g)).map(x=>mod(x,N(g)))),check=(x,m)=>{if(!x)throw Error(m)};
 let out=[],total=0,cellchecks=0,pinchecks=0;
 for(const [R,h] of [[8,8],[12,16],[16,32]])for(const mode of ["quotient","physical-strip"]){
  let U=[],V=[],A=[],B=[];
  for(const w of W){const g=word(w),make=c=>{let z=[];for(let i=-R;i<=R;i++)for(let j=-R;j<=R;j++){let u=[i,j];if(N(u)<=R*R&&mod(i+j,2)===c&&gcd(N(u),q)===1)z.push(u)}z.sort((a,b)=>{let aa=mul(g,a),bb=mul(g,b);return mode==="physical-strip"?(Math.abs(aa[1])-Math.abs(bb[1])||N(a)-N(b)||a[0]-b[0]||a[1]-b[1]):(mod(a[0]+2*a[1],7)-mod(b[0]+2*b[1],7)||N(a)-N(b)||a[0]-b[0]||a[1]-b[1])});check(z.length>=h,"quota");return z.slice(0,h)};U.push(make(0));V.push(make(1));A.push(U.at(-1).map(u=>mul(g,u)));B.push(V.at(-1).map(v=>mul(g,v)))}
  check(new Set(A.flat().concat(B.flat()).map(key)).size===2*W.length*h,"disjoint");
  const palette=new Set(),row=new Map(),rowbounds=[],pinmin=[];let G=0,maxFiber=0,totalOrdered=0,small=0,large=0;
  for(let i=0;i<W.length;i++){const rowset=new Map();let low=0,rv=0;const pin=new Map();
   for(let j=0;j<W.length;j++){let mask=W[i]^W[j],e=P.reduce((a,p,t)=>mask>>t&1?a*p[0]:a,1),alpha=word(W[i],mask),beta=word(W[j],mask),g=word(W[i],63^mask);const us=U[i],vs=V[j],rr=new Set(us.map(u=>res(u,beta))).size,ss=new Set(vs.map(v=>res(v,alpha))).size;let diff=new Set(),labels=new Set();check(N(alpha)===e&&N(g)===q/e,"factor");
    for(let a=0;a<h;a++){const fiber=new Map();for(let b=0;b<h;b++){const x=sub(mul(alpha,us[a]),mul(beta,vs[b])),k=N(sub(A[i][a],B[j][b]));check(k===N(x)*(q/e)&&gcd(q,k)===q/e,"exact mismatch");for(let t of [0,3])check(P.slice(t,t+3).some(p=>k%p[0]===0),"block");const code=res(vs[b],alpha);if(fiber.has(k))check(fiber.get(k)===code,"pinned residue");fiber.set(k,code);pinchecks++;if(a===0)pin.set(k,(pin.get(k)||0)+1);diff.add(key(x));labels.add(k);palette.add(k);G=gcd(G,k)}
    check(fiber.size>=ss,"residue bound")}
    check(diff.size>=h*(rr+ss)-rr*ss,"difference cell count");cellchecks++;if(e>R*R){large++;check(ss*9>=h,"large occupancy")}else{small++;check(rr*9*R*R>=h*e&&ss*9*R*R>=h*e,"small occupancy")}
    for(const k of labels){check(!rowset.has(k),"row disjoint mismatch labels");rowset.set(k,j)}
    low+=h*(rr+ss)-rr*ss;rv+=diff.size;
   }rowbounds.push([low,rv,rowset.size]);pinmin.push(pin.size);for(const c of pin.values()){maxFiber=Math.max(maxFiber,c);totalOrdered+=c*(c-1)}
  }
  let n=W.length*h;total+=n*n;out.push({mode,R,h,n,K:palette.size,gcd:G,smallWordPairs:small,largeWordPairs:large,minRowPalette:Math.min(...rowbounds.map(a=>a[2])),minPin:Math.min(...pinmin),maxFiberFirstPins:maxFiber,orderedFirstPins:totalOrdered,minDiffCellSum:Math.min(...rowbounds.map(a=>a[0])),maxNorm:Math.max(...A.flat().concat(B.flat()).map(N))})
 }
 return {q,words:W,results:out,totalPairs:total,cellchecks,pinchecks}
}
console.log(JSON.stringify(run(),null,2));
