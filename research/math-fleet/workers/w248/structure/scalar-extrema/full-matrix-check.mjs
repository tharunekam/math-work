import { readFileSync } from "node:fs";

function fullScalarExperiment(n, archived) {
  function order(n) {
    let count=n*n*n, remaining=n;
    for(let p=2;p<=remaining;p++) if(remaining%p===0) {
      count=count/(p*p)*(p*p-1);
      while(remaining%p===0) remaining/=p;
    }
    return count;
  }
  const pack=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
  const adjacent=(x)=>{
    const d=x%n; x=(x-d)/n;
    const c=x%n; x=(x-c)/n;
    const b=x%n, a=(x-b)/n;
    return [pack(b,(n-a)%n,d,(n-c)%n),pack((n-b)%n,a,(n-d)%n,c),
            pack(a,(a+b)%n,c,(c+d)%n),pack(a,(n+b-a)%n,c,(n+d-c)%n)];
  };
  const dist=new Uint8Array(n**4).fill(255);
  const queue=new Uint32Array(order(n));
  const id=pack(1,0,0,1); queue[0]=id; dist[id]=0;
  let count=1; const histogram=[];
  for(let k=0;k<count;k++){
    const x=queue[k], h=dist[x]; histogram[h]=(histogram[h]||0)+1;
    for(const y of adjacent(x)) if(dist[y]===255) {
      if(count===queue.length || h>=254)throw Error("BFS overflow");
      dist[y]=h+1;queue[count++]=y;
    }
  }
  if(count!==queue.length || JSON.stringify(histogram)!==JSON.stringify(archived.layers))throw Error("full canonical comparison failed");
  const rows=[];
  for(let u=2;u<n-1;u++) if(u*u%n===1) {
    const z=pack(u,0,0,u), nz=pack(n-u,0,0,n-u);
    const depth=dist[z], down=adjacent(z).map(y=>dist[y]);
    const qdepth=Math.min(depth,dist[nz]);
    const negNeighbors=adjacent(nz), qdown=adjacent(z).map((y,i)=>Math.min(dist[y],dist[negNeighbors[i]]));
    if(depth!==dist[nz]||down.some(v=>v!==depth-1)||qdown.some(v=>v!==qdepth-1))throw Error("scalar comparison failed");
    rows.push({u,full_distance:depth,projective_distance:qdepth,full_neighbour_distances:down,projective_neighbour_distances:qdown});
  }
  return {n,group_order:count,full_histogram:histogram,mixed_involutions:rows};
}

const table = readFileSync(process.argv[2], "utf8").trim().split("\n").map(line=>JSON.parse(line));
const moduli = [8,12,15,21,24,30,33,40,42,57,66,78,84];
const results = moduli.map(n=>fullScalarExperiment(n,table.find(row=>row.n===n)));
process.stdout.write(JSON.stringify(results,null,2)+"\n");
