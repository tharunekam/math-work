export function cornersPossible(roots){const mask=roots.map(s=>s.reduce((a,c)=>a|1n<<BigInt(Math.floor(c/2)),0n));
 const wide=roots.map(s=>s.reduce((a,c)=>a|(c%2?1n<<BigInt(Math.floor(c/2)):0n),0n));const frames=[];
 const adjacent=(i,j)=>{const c=mask[i]&mask[j];return c!==0n&&(c&(c-1n))===0n&&(c&(wide[i]^wide[j]))!==0n;};
 for(let a=0;a<roots.length;a++)for(let b=a+1;b<roots.length;b++)if(!(mask[a]&mask[b]))for(let c=0;c<roots.length;c++)if(adjacent(a,c)&&adjacent(b,c))
 for(let d=c+1;d<roots.length;d++)if(!(mask[c]&mask[d])&&adjacent(a,d)&&adjacent(b,d))frames.push([a,b,c,d]);return frames;}
