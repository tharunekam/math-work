// Exact independent replay: no packages needed. Run node secant-matching.mjs.
function replay(){
 const n=81, tr=Array.from({length:n},(_,x)=>[0,1,2,3].map(i=>Math.floor(x/3**i)%3));
 const sum=(a,b)=>tr[a].reduce((s,x,i)=>s+((x+tr[b][i])%3)*3**i,0);
 const neg=a=>sum(a,a), rep=a=>Math.min(a,neg(a));
 const pts=Array.from({length:n-1},(_,i)=>i+1).filter(x=>rep(x)===x);
 const pair=(a,b)=>[rep(sum(a,b)),rep(sum(a,neg(b)))];
 const bit=x=>1n<<BigInt(pts.indexOf(x));
 function maxmatch(edges){
   let adj=pts.map(()=>0n), mask=0n;
   for(const [a,b] of edges){let i=pts.indexOf(a),j=pts.indexOf(b);adj[i]|=bit(b);adj[j]|=bit(a);mask|=bit(a)|bit(b)}
   let memo=new Map();
   function rec(m){
     if(!m)return 0;
     if(memo.has(m))return memo.get(m);
     let j=-1,nb=0n,bestDeg=99;
     for(let i=0;i<40;i++)if(m&(1n<<BigInt(i))){
       let b=adj[i]&m,k=0;for(let t=b;t;t&=t-1n)k++;
       if(k<bestDeg){j=i;nb=b;bestDeg=k;if(k===0)break}
     }
     let rest=m&~(1n<<BigInt(j)),best=rec(rest);
     for(let b=nb;b;b&=b-1n){let q=b&-b;best=Math.max(best,1+rec(rest&~q))}
     memo.set(m,best);return best;
   }
   return rec(mask)
 }
 const maxes=[],counts=[];
 for(let a=0;a<=1;a++){
   const seed=a?[1,3,9,13,27]:[1,3,9,27];let mx=Array(11).fill(-1),ct=Array(11).fill(0);
   function allowed(S,x){return S.every((s,i)=>S.slice(i+1).every(t=>!pair(s,t).includes(x)))}
   function visit(S,start){
     let k=S.length;ct[k]++;
     let es=[];for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)if(!a||(i<4&&j>=4))es.push(pair(S[i],S[j]));
     if(Math.min(es.length,Math.floor(new Set(es.flat()).size/2))>mx[k])mx[k]=Math.max(mx[k],maxmatch(es));
     for(let i=start;i<pts.length;i++)if(!S.includes(pts[i])&&allowed(S,pts[i]))visit([...S,pts[i]],i+1);
   }
   visit(seed,0);counts.push(ct);maxes.push(mx);
 }
 const maxY=[maxes[0].map((x,i)=>i<4?i*(i-1)/2:x),maxes[1].map((x,i)=>i===4?0:x)];
 let bounds=[-1,-1],extreme=[[],[]];
 for(let a=0;a<=1;a++)for(let b=0;b<=109-a;b++)for(let c=0;c<=109-a-b;c++){
   const W=(13*a+4*b+c-40)/3;
   if(!Number.isInteger(W)||W<0||W>108)continue;
   for(let k=4*a;k<=10;k++){
     if(W>12*k)continue;
     const lo=Math.max(0,3*W+k-4*a-b-c);
     if(lo>Math.min(b,k*(k-1)/2-6*a,maxY[a][k]))continue;
     if(W>bounds[a]){bounds[a]=W;extreme[a]=[]}
     if(W===bounds[a])extreme[a].push([a,b,c,k,lo]);
   }
 }
 return {counts,maxes,bounds,extreme};
}
console.log(JSON.stringify(replay(),null,2));
