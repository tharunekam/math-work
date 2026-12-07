function polynomialCurve(prime) {
 const mod=x=>((x%prime)+prime)%prime;
 function trim(a){while(a.length&&!a[a.length-1])a.pop();return a;}
 function add(a,b){const r=Array(Math.max(a.length,b.length));for(let i=0;i<r.length;i++)r[i]=mod((a[i]||0)+(b[i]||0));return trim(r);}
 const sc=(a,b)=>trim(a.map(x=>mod(b*x))),sub=(a,b)=>add(a,sc(b,-1));
 function mul(a,b){if(!a.length||!b.length)return[];const r=Array(a.length+b.length-1).fill(0);for(let j=0;j<b.length;j++)if(b[j])for(let i=0;i<a.length;i++)r[i+j]+=a[i]*b[j];return trim(r.map(mod));}
 const sq=a=>mul(a,a);const inv=Array(prime).fill(0);for(let i=1;i<prime;i++)for(let j=1;j<prime;j++)if(i*j%prime===1){inv[i]=j;break;}
 function divide(a,b){const v=a.slice(),r=Array(Math.max(0,a.length-b.length+1)).fill(0),n=b.length-1,iv=inv[b[n]];while(v.length>=b.length){const j=v.length-b.length,scale=v.at(-1)*iv%prime;r[j]=scale;for(let i=0;i<=n;i++)v[i+j]=mod(v[i+j]-scale*b[i]);trim(v);}return[trim(r),v];}
 function gcd(a,b){while(b.length)[a,b]=[b,divide(a,b)[1]];return sc(a,inv[a.at(-1)]);}
 function rational(n,d){if(!d.length)throw Error('infinite');const g=gcd(n,d),u=divide(n,g),v=divide(d,g);if(u[1].length||v[1].length)throw Error('gcd');return[u[0],v[0]];}
 const D=[8,10,-1].map(mod),N=[-8,-6,1].map(mod),F=[64,0,76,0,1].map(mod),G=[-40,-2,5].map(mod),GF=mul(F,G),D2=sq(D);
 const P=sc(mul(mul(mul(D,[-4,1].map(mod)),[2,1]),F),6),Q=sc(mul(mul(D,[0,1]),sq(G)),4),PQ=mul(P,Q);
 const inputs=[[[],mul(D2,D)],[[-56,2,1].map(mod),[18432,-7680,4224,-288,-336,48].map(mod)],[add(sc(N,4),D),sc(mul(mul(add(sc(N,2),D),add(sc(N,3),D)),add(sc(N,4),sc(D,3))),4)]];
 const points=inputs.map(([x,y])=>[mul(GF,add(D,x)),mul(GF,y)]);
return {mod,trim,add,sc,sub,mul,sq,inv,divide,gcd,rational,D,N,F,G,GF,D2,P,Q,PQ,inputs,points};
}


function polynomialGram(prime,rounds){
 const {mod,trim,add,sc,sub,mul,sq,inv,divide,gcd,rational,D,N,F,G,GF,D2,P,Q,PQ,inputs,points}=polynomialCurve(prime);
 function height(pair){
  let[n,d]=pair;const degrees=[];for(let i=0;i<rounds;i++){
   const f=sq(sub(sq(n),mul(PQ,sq(d)))),g=sc(mul(mul(n,d),mul(sub(n,mul(P,d)),sub(n,mul(Q,d)))),4);
   [n,d]=rational(f,g);degrees.push(Math.max(n.length,d.length)-1);
  }return degrees;
 }
 const raw=[];for(let i=0;i<3;i++)for(let j=i;j<3;j++){
  const[x,y]=points[i],[u,w]=points[j];if(i===j)raw.push([i,j,height([x,[1]])]);else{const dx=sq(sub(u,x)),dy=sq(sub(w,y)),N=add(dy,mul(dx,sub(add(P,Q),add(x,u))));raw.push([i,j,height(rational(N,dx))]);}
 }return {prime,rounds,raw};
}

function reducedSections(prime,words){
 const {mod,trim,add,sc,sub,mul,sq,inv,divide,gcd,rational,D,N,F,G,GF,D2,P,Q,PQ,inputs,points}=polynomialCurve(prime);
 const one=[1];function norm(n,d){let[u,v]=rational(n,d);const c=inv[v.at(-1)];return[sc(u,c),sc(v,c)];}
 const fixed=a=>[a,one],plus=(a,b)=>norm(add(mul(a[0],b[1]),mul(b[0],a[1])),mul(a[1],b[1])),minus=(a,b)=>plus(a,[sc(b[0],-1),b[1]]),times=(a,b)=>norm(mul(a[0],b[0]),mul(a[1],b[1])),div=(a,b)=>norm(mul(a[0],b[1]),mul(a[1],b[0])),negative=a=>[sc(a[0],-1),a[1]];
 const A=fixed(sc(add(P,Q),-1)),B=fixed(mul(P,Q)),T=[null,[fixed([]),fixed([])],[fixed(P),fixed([])],[fixed(Q),fixed([])]],generators=points.map(([x,y])=>[fixed(x),fixed(y)]);
 function padd(a,b){if(!a||!b)return a||b;const[x,y]=a,[u,v]=b;let slope,dx=minus(u,x);if(!dx[0].length){if(!plus(y,v)[0].length)return null;const num=plus(B,plus(times(fixed([3]),times(x,x)),times(fixed([2]),times(A,x))));slope=div(num,times(fixed([2]),y));}else slope=div(minus(v,y),dx);const X=minus(minus(minus(times(slope,slope),A),x),u);return[X,minus(times(slope,minus(x,X)),y)];}
 const negp=p=>p&&[p[0],negative(p[1])];const memo=new Map;
 function mult(i,k){if(k<0)return negp(mult(i,-k));const key=i+'/'+k;if(memo.has(key))return memo.get(key);let r;if(!k)r=null;else if(k===1)r=generators[i];else{const z=mult(i,Math.floor(k/2));r=padd(z,z);if(k%2)r=padd(r,generators[i]);}memo.set(key,r);return r;}
 const output=[];for(const w of words){let R=null;for(let i=0;i<3;i++)R=padd(R,mult(i,w[i]));R=padd(R,T[w[3]]);if(!R){output.push({word:w,infinity:true});continue;}output.push({word:w,x:R[0]});}
 return output;
}


export {polynomialCurve,reducedSections};
