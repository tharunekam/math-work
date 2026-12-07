// Necessary quotient-degree condition for six concurrent hosts at section weight 44.
function replay(){
 const mod=x=>(x%3+3)%3,assert=(x,m)=>{if(!x)throw Error(m)},code=a=>a.reduce((s,x)=>3*s+x,0),dec=n=>Array.from({length:4},(_,i)=>Math.floor(n/3**(3-i))%3);
 const norm=a=>code(a.map(x=>mod(x*a.find(x=>x))));
 const P=Array.from({length:80},(_,i)=>i+1).filter(i=>norm(dec(i))===i),Q=[[1,0],[0,1],[1,1],[1,2]];
 const pair=Array.from({length:81},()=>[]);
 for(const a of P)for(const b of P)if(a!==b){const x=dec(a),y=dec(b);pair[a][b]=[norm(x.map((z,i)=>mod(z+y[i]))),norm(x.map((z,i)=>mod(z-y[i])))];}
 const host=m=>Q.map(q=>norm([mod(m[0]*q[0]+m[1]*q[1]),mod(m[2]*q[0]+m[3]*q[1]),...q]));
 const M=Array.from({length:81},(_,i)=>host(Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3)));
 const H=Q.map(q=>code(q.concat([0,0]))),A=host([0,0,0,0]),B=host([1,0,0,1]),disjoint=(a,b)=>a.every(x=>!b.includes(x));
 const C=M.filter(m=>disjoint(m,A)&&disjoint(m,B));assert(C.length===27,"third graph");
 let spreads=0,tests=0,survivors=0,maxedges=0,minDegreeMax=0;const hist={},survivorExamples=[];
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)if(disjoint(C[i],C[j]))for(let k=0;k<j;k++)if(disjoint(C[i],C[k])&&disjoint(C[j],C[k])){
  const lines=[H,A,B,C[i],C[j],C[k]],occ=new Set(lines.flat()),free=P.filter(p=>!occ.has(p));assert(free.length===16,"free points");spreads++;
  const cand=lines.map((l,g)=>g===0?[l.slice(0,3)]:l.map((_,i)=>l.filter((_,j)=>j!==i)));
  function scan(g,s){
   if(g===6){tests++;const degree=new Uint8Array(81);let edges=0;
    for(let i=0;i<s.length;i++)for(let j=0;j<i;j++){const [x,y]=pair[s[i]][s[j]];if(!occ.has(x)&&!occ.has(y)){degree[x]++;degree[y]++;edges++;}}
    maxedges=Math.max(maxedges,edges);const min=Math.min(...free.map(p=>degree[p]));minDegreeMax=Math.max(minDegreeMax,min);hist[min]=(hist[min]||0)+1;
    if(min>=3&&edges>=24){survivors++;if(survivorExamples.length<2)survivorExamples.push({lines,s,degree:free.map(p=>[p,degree[p]])});}
    return;
   }
   for(const x of cand[g])scan(g+1,s.concat(x));
  }
  scan(0,[]);
 }
 return {spreads,tests,survivors,maxedges,minDegreeMax,hist,survivorExamples};
}
console.log(JSON.stringify(replay(),null,2));
