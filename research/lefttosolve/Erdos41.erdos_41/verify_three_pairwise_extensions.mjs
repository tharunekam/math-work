const patterns=[{"v":[1,-3,1],"neg":0,"pos":1},{"v":[2,-3,1],"neg":0,"pos":0},{"v":[-1,-2,1],"neg":0,"pos":2},{"v":[1,-2,1],"neg":1,"pos":1},{"v":[2,-2,1],"neg":1,"pos":0},{"v":[-2,-1,1],"neg":0,"pos":2},{"v":[-1,-1,1],"neg":1,"pos":2},{"v":[1,-1,1],"neg":2,"pos":1},{"v":[-3,1,1],"neg":0,"pos":1},{"v":[-2,1,1],"neg":1,"pos":1},{"v":[-1,1,1],"neg":2,"pos":1},{"v":[1,-3,2],"neg":0,"pos":0},{"v":[-1,-2,2],"neg":0,"pos":1},{"v":[-2,-1,2],"neg":0,"pos":1},{"v":[-1,-1,2],"neg":1,"pos":1}];
function add(a,b){const z=new Set();for(const x of a)for(const y of b)z.add(x+y);return z;}
function sub(a,b){const z=new Set();for(const x of a)for(const y of b)z.add(x-y);return z;}
function unique(A){const seen=new Set();for(let i=0;i<A.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
  const z=A[i]+A[j]+A[k];if(seen.has(z))return false;seen.add(z);
}return true;}
let prefixes=0,tests=0,conflicts=0;
const counts=patterns.map(()=>0),only=patterns.map(()=>0),witness=patterns.map(()=>null);
function visit(A){
  if(A.length){
    prefixes++;
    const sums=[new Set([0]),new Set(A)];sums.push(add(sums[1],sums[1]),add(sums[1],add(sums[1],sums[1])));
    const sets=patterns.map(p=>sub(sums[p.neg],sums[p.pos]));
    const oldMax=A.at(-1),sing=[];
    for(let x=oldMax+1;x<=42;x++)if(unique([...A,x]))sing.push(x);
    const ok=sing.map((a,i)=>sing.map((b,j)=>i>=j||unique([...A,a,b])));
    for(let i=0;i<sing.length;i++)for(let j=i+1;j<sing.length;j++){if(!ok[i][j])continue;
      for(let k=j+1;k<sing.length;k++){if(!ok[i][k]||!ok[j][k])continue;
        const point=[sing[i],sing[j],sing[k]],hits=[];
        for(let u=0;u<patterns.length;u++){
          const c=patterns[u].v,z=c[0]*point[0]+c[1]*point[1]+c[2]*point[2];
          if(sets[u].has(z)){hits.push(u);counts[u]++;}
        }
        tests++;const bad=!unique([...A,...point]);if(bad)conflicts++;
        if(bad!==(hits.length>0))throw Error(JSON.stringify({A,point,hits,bad}));
        if(hits.length===1){only[hits[0]]++;witness[hits[0]]??={A:[...A],point};}
      }
    }
  }
  for(let x=(A.at(-1)??-1)+1;x<=13;x++)if(unique([...A,x]))visit([...A,x]);
}
visit([]);
console.log(JSON.stringify({prefixes,tests,conflicts,counts,only,witness},null,2));
