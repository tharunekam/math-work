const result = (function replay(){
 const assert=(x)=>{if(!x)throw Error("assertion")};
 const A=x=>336n*x*x+1n,B=x=>1008n*x*x+1n,Y=x=>504n*x*x+1n,R=x=>252n*x*x+1n,N=x=>452n*Y(x)**2n+52n;
 const vp=(x,p)=>{let e=0;for(let d=p;x%d===0n;d*=p)e++;return e};
 const exact=(f,l,e,r)=>{let p=BigInt(l),x=BigInt(r),m=p;assert(e>0&&f(x)%m===0n);for(let i=1;i<e;i++){let hits=[];for(let t=0n;t<p;t++)if(f(x+t*m)%(p*m)===0n)hits.push(x+t*m);assert(hits.length===1);x=hits[0];m*=p;}for(let t=0n;t<p;t++)if(f(x+t*m)%(p*m)!==0n)return [Number(x+t*m),Number(m*p)];throw Error("no exact lift");};
 let all=[],rows=[],M=0n;
 for(let a=1;a<=19;a++)for(let b=1;b<=19;b++)for(let c=0;c<=18;c++){let T=2*(a+1)*(b+1)*(c+2);if(T>167)continue;let K=5n**BigInt(a)*11n**BigInt(b)*113n**BigInt(c);all.push([a,b,c,T]);if(K>M)M=K;if(4*T<=167)rows.push([a,b,c,T]);}
 let lo=0n,hi=M;while(hi-lo>1n){let t=(lo+hi)/2n;if(A(t)>M)hi=t;else lo=t;}
 for(let i=0n;i<113n;i++)assert(A(i)%113n!==0n);
 for(let i=0n;i<5n;i++)assert(B(i)%5n!==0n);
 for(let i=0n;i<7n;i++)assert(5n*i**3n%7n!==1n);
 for(let i=0n;i<9n;i++)assert(55n*i**3n%9n!==4n&&11n*i**3n%9n!==1n);
 let profiles=[];const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
 for(const [a,b,c,T] of rows)for(const side of ["A","B"])for(const branch of [13,15])for(const extra of (T===16?["none","A","B"]:["none"])){
  let specs=[[2,1,64],[3,1,9],[7,1,7],[13,3,169],[17,branch===13?1:4,17],[5,...exact(A,5,a,2)],[11,...exact(side==="A"?A:B,11,b,side==="A"?3:5)],[113,...(c?exact(B,113,c,38):[1,113])]];
  if(extra!=="none")specs.push(extra==="A"?[173,...exact(A,173,1,15)]:[179,...exact(B,179,1,52)]);
  specs.sort((a,b)=>a[0]-b[0]);let ka=5n**BigInt(a)*(side==="A"?11n**BigInt(b):1n)*(extra==="A"?173n:1n),kb=113n**BigInt(c)*(side==="B"?11n**BigInt(b):1n)*(extra==="B"?179n:1n);
  for(const [l,x,m] of specs){let p=BigInt(l),t=BigInt(x),q=BigInt(m);assert(t%p!==0n);assert(vp(A(t),p)===vp(ka,p)&&vp(ka,p)<vp(q,p));assert(vp(B(t),p)===vp(kb,p)&&vp(kb,p)<vp(q,p));assert(vp(Y(t),p)===(l===13?1:0)&&vp(Y(t),p)<vp(q,p));assert(R(t)%p!==0n);if([2,3,5,7,11,13].includes(l))assert(N(t)%gcd(q,360360n)===0n);if(l===17)assert(N(t)%17n===BigInt(branch));}
  profiles.push([a,b,c,side,branch,extra,T*(extra==="none"?4:8),specs]);
 }
 return {initial_rows:all.length,max_core:String(M),threshold:String(hi),core_rows:rows,profiles};
})();
console.log(JSON.stringify(result));
