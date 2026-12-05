// Independent maximum clique test: each of the 36 affine lines is a vertex, edges mean disjoint nonshort footprints. Run node host-section-packing.mjs.
function packingReplay(){
 const T=Array.from({length:81},(_,x)=>[0,1,2,3].map(i=>Math.floor(x/3**i)%3));
 const add=(x,y)=>T[x].reduce((a,v,i)=>a+((v+T[y][i])%3)*3**i,0),neg=x=>add(x,x),rep=x=>Math.min(x,neg(x));
 const P=Array.from({length:80},(_,i)=>i+1).filter(x=>rep(x)===x);
 const dirs=[1,3,9,13],lines=new Map();
 for(let x=27;x<54;x++)for(const s of dirs){let l=[x,add(x,s),add(x,neg(s))].sort((a,b)=>a-b);lines.set(l.join(","),l)}
 const L=[...lines.values()];if(L.length!==36)throw Error("affine lines");
 const B=Array.from({length:36},(_,i)=>1n<<BigInt(i)),full=(1n<<36n)-1n;
 const bitIndex=new Map(B.map((b,i)=>[b,i]));
 function hasTen(S){
  let shorts=new Set(S.filter(x=>T[x][3]).map(x=>T[x][3]===1?x:neg(x)));
  let mask=L.map(l=>l.filter(x=>!shorts.has(x)).reduce((b,x)=>b|(1<<(x-27)),0));
  if(mask.some(m=>!m||(m&(m-1))===0))throw Error("cap line");
  const adj=mask.map((m,i)=>mask.reduce((b,n,j)=>i!==j&&!(m&n)?b|B[j]:b,0n));
  // Greedy coloring yields an upper bound on a clique in every prefix.
  function possible(p,k){
   if(k===0)return true;
   let vertices=[],colors=[],left=p,c=0;
   while(left){c++;let q=left;while(q){let b=q&-q,i=bitIndex.get(b);vertices.push(i);colors.push(c);left&=~b;q&=~(b|adj[i]);}}
   for(let i=vertices.length-1;i>=0;i--){if(colors[i]<k)return false;let v=vertices[i];if(possible(p&adj[v],k-1))return true;p&=~B[v];}
   return false;
  }
  return possible(full,10);
 }
 const counts=Array(11).fill(0),ten=Array(11).fill(0);
 function inspect(S){counts[S.length]++;if(hasTen(S))ten[S.length]++}
 inspect(dirs);
 function rec(S,start){inspect(S);for(let i=start;i<P.length;i++){
   const x=P[i];if(S.includes(x))continue;
   let ok=true;for(let j=0;j<S.length;j++)for(let k=j+1;k<S.length;k++)if(rep(add(S[j],S[k]))===x||rep(add(S[j],neg(S[k])))===x)ok=false;
   if(ok)rec([...S,x],i+1);
 }}
 rec([...dirs,27],0);
 return {counts,ten};
}
const result=packingReplay();console.log(JSON.stringify(result,null,2));if(result.ten.some(x=>x))process.exitCode=1;
