"use strict";
function replay(){
 const gcd=(a,b)=>{a=a<0n?-a:a; b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a||1n};
 const R=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let d=gcd(a,b);return [a/d,b/d]};
 const add=(a,b)=>R(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]),mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1],a[1]*b[0]),ge=(a,b)=>a[0]*b[1]>=b[0]*a[1],eq=(a,b)=>ge(a,b)&&ge(b,a),sq=a=>mul(a,a),max=(a,b)=>ge(a,b)?a:b, sum=x=>x.reduce(add,R(0)),z=R(0),one=R(1),two=R(2),four=R(4),half=R(1,2),quarter=R(1,4);
 const assert=(c,m)=>{if(!c)throw Error(m)};
 const out={synthetic_tables:0,actual_graphs:0,positive_graphs:0,actual_faces:0,deterministic_selectors:0,individual_debts:0,dirichlet_checks:0,triangular_checks:0,addition_checks:0,adaptive_budgets:0,negative_support_checks:0};
 const tri=(x,y)=>x[0]===0n&&y[0]===0n?z:div(sq(sub(x,y)),add(x,y));
 function debt(a,q){
   const m=a.length, b=q.map(sum);
   const price=t=>sub(sum(a.map((x,i)=>mul(x,t[i]))),sum(q.flatMap((row,i)=>row.map((x,j)=>mul(x,mul(t[i],t[j]))))));
   let B=z;for(let mask=0;mask<(1<<m);mask++){B=max(B,price(a.map((_,i)=>mask>>i&1?one:z)));out.deterministic_selectors++}
   const base=price(a.map(()=>half)),d=sub(B,base),t=a.map((x,i)=>!ge(x,z)?z:!b[i][0]||ge(x,mul(two,b[i]))?one:div(x,mul(two,b[i])));
   const h=t.map(x=>sub(x,half));
   const H=a.map((x,i)=>sub(mul(sub(x,b[i]),h[i]),mul(b[i],sq(h[i]))));
   const energy=mul(half,sum(q.flatMap((row,i)=>row.map((x,j)=>mul(x,sq(sub(t[i],t[j])))))));
   const neg=sum(a.map(x=>max(z,sub(z,x)))),D=sum(a.map((x,i)=>tri(max(x,z),b[i])));
   const negSupport=sum(b.filter((_,i)=>ge(z,a[i])));
   for(let i=0;i<m;i++){assert(ge(mul(four,H[i]),add(tri(max(a[i],z),b[i]),mul(two,max(z,sub(z,a[i]))))),"individual clipped debt");out.individual_debts++}
   assert(eq(sub(price(t),base),add(sum(H),energy))&&ge(d,add(sum(H),energy)),"dirichlet identity/cap");out.dirichlet_checks++;
   assert(ge(mul(four,d),add(add(D,mul(two,neg)),mul(four,energy))),"joint triangular and energy debt");out.triangular_checks++;
   assert(ge(mul(four,d),add(negSupport,mul(two,neg))),"negative support");out.negative_support_checks++;
   return {B,base,D,neg,energy,b};
 }
 let seed=2170123;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(let m=2;m<=7;m++)for(let k=0;k<350;k++){
   let a=Array.from({length:m},()=>R(rnd(25)-10,rnd(7)+1)),q=a.map(()=>a.map(()=>z));
   for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)q[i][j]=q[j][i]=R(rnd(10),rnd(7)+1);
   debt(a,q);out.synthetic_tables++;
 }
 for(let a=0;a<=10;a++)for(let b=0;b<=10;b++)for(let c=0;c<=10;c++){
   let x=R(a),y=R(b),s=R(c);assert(ge(add(tri(x,y),s),tri(add(x,s),y))&&ge(add(tri(x,y),s),tri(x,add(y,s))),"addition");out.addition_checks+=2;
 }
 function geometry(n){
   const N=1<<n,ax=Array.from({length:n},(_,i)=>i),vs=Array.from({length:N},(_,i)=>i),rows=ax.map(()=>Array(N)),squares=ax.map(()=>ax.map(()=>Array(N).fill(0n))),edges=[],faces=[];
   for(let i of ax)for(let x of vs)if(!(x>>i&1)){let b=1n<<BigInt(edges.length);edges.push(b);rows[i][x]=rows[i][x^(1<<i)]=b}
   for(let i of ax)for(let j of ax)if(i<j)for(let x of vs)if(!(x>>i&1)&&!(x>>j&1)){let b=rows[i][x]|rows[i][x^(1<<j)]|rows[j][x]|rows[j][x^(1<<i)];faces.push(b);for(let y of [x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)])squares[i][j][y]=squares[j][i][y]=b}
   const valid=g=>faces.every(b=>(g&b)!==b);
   function graph(g){
     assert(valid(g),"square-free input");out.actual_graphs++;
     let delta=sub(R(edges.filter(b=>g&b).length,edges.length),half),v=R(faces.filter(b=>!(g&b)).length,faces.length);if(!ge(delta,z)||!delta[0]||!v[0])return;
     out.positive_graphs++;let lambda=div(delta,v);
     function leaf(fixed,value){
       const V=vs.filter(x=>(x&fixed)===value),free=ax.filter(i=>!(fixed>>i&1));
       const a=ax.map(i=>R(2*V.filter(x=>g&rows[i][x]).length-V.length,2*n*V.length));
       const q=ax.map(i=>ax.map(j=>i===j?z:mul(lambda,R(V.filter(x=>!(g&squares[i][j][x])).length,n*(n-1)*V.length))));
       const af=free.map(i=>a[i]),qf=free.map(i=>free.map(j=>q[i][j])),d=debt(af,qf);
       out.actual_faces++;return {wt:R(V.length,N),a,q,free,af,qf,d};
     }
     const root=leaf(0,0);
     const trees=[[root]];
     for(let i of ax)if(n>=3)trees.push([leaf(1<<i,0),leaf(1<<i,1<<i)]);
     if(n>=4)for(let k=0;k<3;k++){let i=rnd(n),j=(i+1+rnd(n-1))%n;trees.push([leaf(1<<i,0),leaf((1<<i)|(1<<j),1<<i),leaf((1<<i)|(1<<j),(1<<i)|(1<<j))])}
     for(let L of trees){
       const E=f=>sum(L.map(l=>mul(l.wt,f(l))));
       const B=L.reduce((b,l)=>max(b,l.d.B),root.d.B),theta=sub(div(mul(four,B),delta),one);
       const arplus=E(l=>sum(l.a.filter((_,i)=>!l.free.includes(i)).map(x=>max(x,z))));
       const D=E(l=>sum(l.a.map((x,i)=>tri(max(x,z),sum(l.q[i])))));
       const Nneg=E(l=>sum(l.a.map(x=>max(z,sub(z,x)))));
       const energy=E(l=>l.d.energy);
       assert(ge(add(mul(theta,delta),mul(R(3),arplus)),add(add(D,mul(two,Nneg)),mul(four,energy))),"full adaptive directional debt");
       out.adaptive_budgets++;
     }
   }
   if(n===3){for(let g=0n;g<(1n<<BigInt(edges.length));g++)if(valid(g))graph(g)}
   else {for(let k=0;k<180;k++){let order=edges.slice();for(let i=order.length-1;i>0;i--){let j=rnd(i+1);[order[i],order[j]]=[order[j],order[i]]}let g=0n;for(let b of order)if(valid(g|b))g|=b;graph(g)}if(n===5)graph(0xb6df79ef7a97e95cbff4n)}
 }
 for(let n=3;n<=5;n++)geometry(n);
 return out;
}
console.log(JSON.stringify(replay(),null,2));
