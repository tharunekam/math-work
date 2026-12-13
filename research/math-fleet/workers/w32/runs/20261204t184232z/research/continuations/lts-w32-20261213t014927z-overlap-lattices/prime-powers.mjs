function stress(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,sub=([a,b],[c,d])=>[a-c,b-d],key=z=>z.join(",");
 const split=p=>{for(let x=1;x*x<p;x++){let y=Math.floor(Math.sqrt(p-x*x));if(x*x+y*y===p)return [BigInt(x),BigInt(y)]}throw Error("split")};
 const pow=(z,e)=>{let q=[1n,0n];for(let i=0;i<e;i++)q=mul(q,z);return q};
 const div=(z,h)=>{let q=mul(z,conj(h)),d=norm(h);if(q[0]%d||q[1]%d)throw Error("Gaussian divisibility");return q.map(x=>x/d)};
 const cases=[[[5,13],[2,3],9,8],[[5,13],[3,3],18,12],[[5,101],[2,3],40,12],[[13,17,101],[1,2,3],50,10],[[5,13,101],[2,2,3],60,8],[[5,13,101],[2,3,4],100,8]];
 let out=[];
 for(const [ps,es,r,m] of cases){
   const P=ps.reduce((v,p,j)=>v*BigInt(p)**BigInt(es[j]),1n),pi=ps.map(split);
   let words=[[]];for(const e of es)words=words.flatMap(w=>Array.from({length:e+1},(_,k)=>[...w,k]));
   const base=words.map(w=>w.reduce((z,e,j)=>mul(z,mul(pow(pi[j],e),pow(conj(pi[j]),es[j]-e))),[1n,0n]));
   const side=w=>w.reduce((s,t)=>s+t,0)%2;
   const candidates=[];for(let x=1;x<=r;x++)for(let y=1;y<=r;y++){const q=x*x+y*y;if(q>=r*r/4&&q<=r*r&&gcd(BigInt(q),P)===1n)candidates.push([BigInt(x),BigInt(y)])}
   candidates.sort((a,b)=>Number(norm(a)-norm(b)));
   let U=[[1n,0n],[2n,0n]],q=m/2-1;for(let i=0;i<q;i++){let z=candidates[Math.floor(i*(candidates.length-1)/(q-1))];U.push(z,conj(z))}
   let D=words.map(a=>words.map(b=>a.reduce((d,x,k)=>d*BigInt(ps[k])**BigInt(Math.abs(x-b[k])),1n)));
   const h=(a,b)=>a.reduce((z,x,k)=>mul(z,pow(x>=b[k]?pi[k]:conj(pi[k]),Math.abs(x-b[k]))),[1n,0n]);
   for(const control of [false,true]){
     let A=[],B=[];for(let w=0;w<words.length;w++)for(const z of U){const b=side(words[w]),u=b&&control?mul([0n,1n],z):z; (b?B:A).push({w,u,z:mul(base[w],u)})}
     if(A.length!==B.length||new Set([...A,...B].map(x=>key(x.z))).size!==A.length+B.length)throw Error("cardinality");
     const global=new Set(),BF=B.map(()=>new Map());let g=0n,checks=0,sameTag=0,crossTag=0,reflection=0,beyondReflection=0,crossRadial=0,maxA=0,maxB=0,maxCrossTag=0,pinsWithCrossTag=0;
     const audit=(a,opp,fibers)=>{
       let max=0,hasCross=false;
       for(const list of fibers.values()){
         max=Math.max(max,list.length);maxCrossTag=Math.max(maxCrossTag,new Set(list.map(i=>opp[i].w)).size);
         for(let x=0;x<list.length;x++)for(let y=x+1;y<list.length;y++){
           const b=opp[list[x]],c=opp[list[y]],d=D[a.w][b.w];if(d!==D[a.w][c.w])throw Error("mismatch decoder");
           if(b.w===c.w){sameTag++;const delta=sub(b.u,c.u);div(delta,mul([1n,1n],h(words[a.w],words[b.w])));if(norm(delta)%(2n*d))throw Error("parity")}
           else{crossTag++;hasCross=true;const reflected=key(mul(c.z,conj(a.z)))===key(mul(conj(b.z),a.z));if(reflected)reflection++;else beyondReflection++;if(norm(b.u)!==norm(c.u))crossRadial++}
         }
       }
       if(hasCross)pinsWithCrossTag++;return max;
     };
     for(const a of A){const AF=new Map();for(let j=0;j<B.length;j++){
       const b=B[j],L=norm(sub(a.z,b.z)),d=D[a.w][b.w];if(L===0n||gcd(L,P)!==P/d)throw Error("gcd label");
       const g0=h(words[a.w],words[b.w]),quot=norm(sub(mul(g0,a.u),mul(conj(g0),b.u)));
       if(L!==(P/d)*quot)throw Error("quotient identity");checks++;global.add(L);g=gcd(g,L);
       if(!AF.has(L))AF.set(L,[]);AF.get(L).push(j);
       if(!BF[j].has(L))BF[j].set(L,[]);BF[j].get(L).push(A.indexOf(a));
     }maxA=Math.max(maxA,audit(a,B,AF))}
     for(let j=0;j<B.length;j++)maxB=Math.max(maxB,audit(B[j],A,BF[j]));
     let rad2=0n;for(const a of [...A,...B])if(norm(a.z)>rad2)rad2=norm(a.z);
     out.push({ps,es,r,m,control,P:String(P),n:A.length,K:global.size,checks,gcd:String(g),subperiod:rad2<P*P,sameTag,crossTag,reflection,beyondReflection,crossRadial,maxA,maxB,maxCrossTag,pinsWithCrossTag})
   }
 }
 return out;
}
console.log(JSON.stringify(stress(), null, 2));
