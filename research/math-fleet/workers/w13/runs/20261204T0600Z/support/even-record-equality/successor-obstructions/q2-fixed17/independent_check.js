function replay(){
 const W=720720,B=92820,Q=[17,19,31];const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a};
 const tau=n=>{let z=1;for(let p=2;p*p<=n;p++){let k=1;while(n%p===0){n/=p;k++}z*=k}return z*(n>1?2:1)};
 const pow=(a,e,m)=>{let z=1;while(e){if(e%2)z=z*a%m;a=a*a%m;e=Math.floor(e/2)}return z};
 const inc=(m,k,w)=>m.set(k,(m.get(k)||0)+w);
 const tests=h=>{const P=Q.map((q,i)=>q**h[i]);const max=2*240*h.reduce((a,b)=>a*(b+1),1)-2;let out=[];for(let j=1;j<max;j++){const b=2*tau(gcd(W,j));if(b*h.reduce((a,b)=>a*(b+1),1)>j+2)out.push([j,b])}return [P,out]};
 const [P1,J1]=tests([1,1,1]),[P2,J2]=tests([2,2,1]);
 const failure=(c,P,J)=>{for(const [j,b] of J){let D=gcd(W,j);for(let i=0;i<3;i++)D*=gcd(c[i]-j,P[i]);if(2*tau(D)>j+2)return j}return 0};
 const T=Array.from({length:720},(_,i)=>i).filter(t=>gcd(t,720)===1&&[19,29].includes(t%30));
 const all=new Map(),pass=new Map(),f=new Map(),g=new Map(),lf=new Map(),rows=new Map();
 for(const t of T){const A=Q.map(q=>Array.from({length:q-1},(_,i)=>(2*pow(B,t-1,q)+2*pow(i+1,6,q)+q-2)%q));for(const a of A[0])for(const b of A[1])for(const c of A[2])inc(all,[a,b,c].join(","),1)}
 // Independently compute weights for surviving t groups (and verify all t=19 rows fail).
 for(const t of T){const A=Q.map(q=>Array.from({length:q-1},(_,i)=>(2*pow(B,t-1,q)+2*pow(i+1,6,q)+q-2)%q));const m=A.map(a=>new Set(a));for(const a of m[0])for(const b of m[1])for(const c of m[2])if(!failure([a,b,c],P1,J1))inc(g,t%30,A[0].filter(x=>x===a).length*A[1].filter(x=>x===b).length*A[2].filter(x=>x===c).length)}
 for(const [k,w] of all){const c=k.split(",").map(Number),j=failure(c,P1,J1);inc(f,j,w);if(!j)pass.set(k,w)}
 let cnt=0,weight=0;
 for(const [k,w] of pass){const c=k.split(",").map(Number);for(let a=0;a<17;a++)for(let b=0;b<19;b++){const j=failure([c[0]+17*a,c[1]+19*b,c[2]],P2,J2);inc(lf,j,w);if(!j){cnt++;weight+=w;inc(rows,k,1)}}}
 const ordered=m=>[...m].sort((a,b)=>Number(a[0])-Number(b[0]));
 return {base:{t:T.length,cells:all.size,classes:[...all.values()].reduce((a,b)=>a+b,0),surviving_cells:pass.size,surviving_classes:[...pass.values()].reduce((a,b)=>a+b,0),groups:ordered(g),failures:ordered(f)},lift:{tests:J2.length,cells:pass.size*323,classes:[...pass.values()].reduce((a,b)=>a+b,0)*323,surviving_cells:cnt,surviving_classes:weight,failures:ordered(lf),rows:[...rows].sort((a,b)=>a[0].localeCompare(b[0]))},square:[14,28,30].map(j=>[j,Array.from({length:288},(_,i)=>i+1).filter(a=>a%17&&(2*pow(a,6,289)+287)%289===j)])}
}
console.log(JSON.stringify(replay(),null,2));
