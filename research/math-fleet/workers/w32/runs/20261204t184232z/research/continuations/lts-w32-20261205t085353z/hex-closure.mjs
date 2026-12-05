const result = (function hexAudit(){
 const q=(x,y)=>x*x+x*y+y*y;
 const U=[1,4,7,13,16,19,25,28,31,37,43,49];
 function* subsets(a,k,i=0,s=[]){if(k===0){yield s;return}for(let j=i;j<=a.length-k;j++)yield*subsets(a,k-1,j+1,[...s,a[j]])}
 const pop=x=>{let k=0;while(x){x&=x-1n;k++}return k};
 function decide(S,t){
  let D=[];const R=2*Math.ceil(Math.sqrt(Math.max(...S)));
  for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(S.includes(q(x,y)))D.push([x,y]);
  let A=new Map();for(const [x,y] of D)for(const[u,v]of D)A.set(`${x+u},${y+v}`,[x+u,y+v]);
  let rows=[];for(const a of A.values()){let mask=0n;D.forEach((b,i)=>{if(S.includes(q(a[0]-b[0],a[1]-b[1])))mask|=1n<<BigInt(i)});if(pop(mask)>=t)rows.push([a,mask])}
  const all=(1n<<BigInt(D.length))-1n, seen=new Set([all]),todo=[all];
  let states=0;
  while(todo.length){let M=todo.pop();states++;let support=rows.filter(r=>(r[1]&M)===M);
   if(support.length>=t){
    let AA=[[0,0],...support.map(r=>r[0]).filter(a=>a[0]||a[1]).slice(0,t-1)],B=D.filter((_,i)=>M&(1n<<BigInt(i))).slice(0,t);
    let h={};for(let a of AA)for(let b of B){let d=q(a[0]-b[0],a[1]-b[1]);if(!S.includes(d))throw Error("bad witness");h[d]=(h[d]||0)+1}
    if(AA.length!==t||B.length!==t||Object.values(h).reduce((a,b)=>a+b,0)!==t*t)throw Error("bad count");
    return {states,witness:{A:AA,B,hist:h}}
   }
   for(let [,r]of rows){let I=M&r;if(!seen.has(I)&&pop(I)>=t){seen.add(I);todo.push(I)}}
  }
  return {states,witness:null}
 }
 let scopes=[],prefix=[];
 for(let k=2;k<=6;k++){for(let S of subsets(U,k)){let r=decide(S,2*k+1);scopes.push({S,t:2*k+1,...r})}let S=U.slice(0,k);for(let t=2*k;t>=1;t--){let r=decide(S,t);if(r.witness){prefix.push({S,t,...r});break}}}
 return {U,scopes,prefix}
})();
console.log(JSON.stringify(result,null,2));
