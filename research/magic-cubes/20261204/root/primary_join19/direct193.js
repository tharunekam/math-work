function direct193(files,meta){
 const p=193,mod=x=>(x%p+p)%p,mb=x=>Number((x%193n+193n)%193n),assert=(x,s)=>{if(!x)throw Error(s)},key=P=>P?P.join(","):"O";
 const inv=x=>{let a=mod(x),t=1,n=p-2;assert(a,"zero denominator");while(n){if(n&1)t=t*a%p;a=a*a%p;n>>=1}return t};
 const add=(A,B)=>{if(!A)return B;if(!B)return A;const [x,y]=A,[u,v]=B;if(x===u&&mod(y+v)===0)return null;let m=x===u?mod(3*x*x*inv(2*y)):mod((v-y)*inv(u-x)),z=mod(m*m-x-u);return [z,mod(m*(x-z)-y)]};
 function mul(P,n){if(n<0n)return mul(P&&[P[0],mod(-P[1])],-n);let Q=null;while(n){if(n&1n)Q=add(Q,P);P=add(P,P);n>>=1n}return Q}
 function red(s){let [a,b="1"]=s.split("/");return [mb(BigInt(a)),mb(BigInt(b))]}
 const axes=[7,9,10].map((r,i)=>{let f=files[`base${r}.json`].text,d=mb(BigInt(f.match(/"D"\s*:\s*(\d+)/)[1]));assert(d,"bad prime");let G=JSON.parse(f).ordinary.map(P=>{let [[x,z],[y,w]]=P.map(red);if(!z){assert(!w,"pole");return null}assert(w,"pole");return [mod(x*inv(z)),mod(y*inv(w))]});assert(G.every(P=>!P||mod(P[1]**2-P[0]**3+432*d*d)===0),"curve");let lin=v=>v.reduce((P,n,j)=>add(P,mul(G[j],BigInt(n))),null),K=meta.stageK.at(-1).kernels[i].map(lin),L=[null],seen=new Set(["O"]);
 // Disjoint translates along each new generator until its first return.
 for(let P of K){let old=L.slice(),Q=P;while(!seen.has(key(Q))){for(let R of old){let T=add(Q,R),s=key(T);assert(!seen.has(s),"duplicate");seen.add(s);L.push(T)}Q=add(Q,P);assert(L.length<=p+1+2*Math.sqrt(p),"Hasse bound")}}
 assert(L.every(P=>K.every(Q=>seen.has(key(add(P,Q))))),"closure");
 const ratio=P=>!P?[p-1,1]:[mod(36*d+P[1]),mod(36*d-P[1])];
 return {lin,L,ratio}
 });
 const distinct=new Set(meta.checks.map(c=>JSON.stringify([c.coset,c.history])));assert(distinct.size===meta.checks.length,"duplicate histories");
 const results=meta.checks.map((c,j)=>{let Q=axes.map((a,i)=>{let P=a.lin(c.vs[i]);return a.L.map(R=>a.ratio(add(P,R)))}),count=0,n=0;for(let A of Q[0])for(let B of Q[1])for(let C of Q[2]){n++;if(mod(A[0]*B[0]*C[0]-A[1]*B[1]*C[1])===0)count++}assert(!count,"compatible triple");return {case:j,native_coset:c.coset,point_triples:n,compatible:count}});
 return {algorithm:"Successive disjoint-translate enumeration of each full kernel subgroup; direct homogeneous coordinate triple loop with no ratio division or witness lookup.",prime:p,image_sizes:axes.map(a=>a.L.length),distinct_terminal_histories:distinct.size,results};
}
